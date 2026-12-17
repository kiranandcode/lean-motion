import Lean
import Motion.Anim

/-!
# Proofs as the spine of a scene

`explain "id" tac` runs `tac` and records a `ProofStep`: the tactic's source and the goals
before and after it, as text and as closed terms. A scene reads them with

- `proof_steps% thm`: every step, in proof order;
- `step% thm "id"`: one step, and a build error if the proof has no such step;
- `picture% thm "id" (x := v) ...`: the step's goal with values put in for its variables, both
  sides evaluated (`after` for the goal the tactic leaves). Each side comes with the values of its
  top-level `++` or `+` pieces (as bracketed), so a picture drawn from them shows what the
  goal says.

`«export» scene (covers := proof_steps% thm)` refuses a scene that has no beat for a step.
-/

namespace Motion
open Lean Elab Tactic Meta

structure ProofStep where
  id : String
  tactic : String
  /-- Goal targets before and after the tactic, pretty-printed. -/
  before : List String
  after : List String
  /-- Hypotheses of the main goal before the tactic, as `name : type`. -/
  hyps : List String
  /-- The source lines (1-based, inclusive) of the `explain` and its tactic. -/
  line : Nat := 0
  endLine : Nat := 0
  deriving Inhabited, Repr

instance : ToExpr ProofStep where
  toExpr s := mkAppN (mkConst ``ProofStep.mk)
    #[toExpr s.id, toExpr s.tactic, toExpr s.before, toExpr s.after, toExpr s.hyps,
      toExpr s.line, toExpr s.endLine]
  toTypeExpr := mkConst ``ProofStep

/-- A recorded step with its goals as closed terms: `∀ (variables and hypotheses), target`. -/
structure StepRec where
  step : ProofStep
  before : Option Expr
  after : Option Expr
  /-- The text of the file the proof is in (kept with a theorem's first step only). -/
  source : String := ""
  deriving Inhabited

private def addStep (m : NameMap (Array StepRec)) (e : Name × StepRec) : NameMap (Array StepRec) :=
  m.insert e.1 ((m.getD e.1 #[]).push e.2)

/-- Steps per theorem, saved in the `.olean`, so a scene can import the module a proof lives in.
`sync`: steps are recorded while proofs elaborate in parallel. -/
initialize stepsExt : SimplePersistentEnvExtension (Name × StepRec) (NameMap (Array StepRec)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addStep
    addImportedFn := fun mods => mods.foldl (init := {}) fun m es => es.foldl addStep m
    asyncMode := .sync }

private def pp (e : Expr) : MetaM String := do
  return toString ((← ppExpr (← instantiateMVars e)).pretty 200)

private def targets : TacticM (List String) := do
  (← getGoals).mapM fun g => g.withContext do pp (← g.getType)

private def hyps : TacticM (List String) := do
  let some g := (← getGoals).head? | return []
  g.withContext do
    (← getLCtx).foldlM (init := []) fun acc d => do
      if d.isImplementationDetail then return acc
      return acc ++ [s!"{d.userName} : {← pp d.type}"]

/-- The main goal as a closed term, its hypotheses bound in front. -/
private def closedGoal : TacticM (Option Expr) := do
  let some g := (← getGoals).head? | return none
  g.withContext do
    let fvars := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.toExpr
    let e ← instantiateMVars (← mkForallFVars fvars (← instantiateMVars (← g.getType)))
    return if e.hasMVar then none else some e

syntax (name := explainTac) "explain " str ppSpace tacticSeq : tactic

@[tactic explainTac] def evalExplain : Tactic := fun stx => do
  let id := stx[1].isStrLit?.getD ""
  let body := stx[2]
  let before ← targets
  let hs ← hyps
  let beforeE ← closedGoal
  evalTactic body
  let after ← targets
  let afterE ← closedGoal
  let tactic := ((body.reprint.getD "").trimAscii).toString
  let decl := (← Term.getDeclName?).getD .anonymous
  let fm ← getFileMap
  let line := stx.getPos?.map (fm.toPosition · |>.line) |>.getD 0
  let endLine := stx.getTailPos?.map (fm.toPosition · |>.line) |>.getD line
  let step := { id, tactic, before, after, hyps := hs, line, endLine }
  let first := !((stepsExt.getState (← getEnv)).contains decl)
  modifyEnv (stepsExt.addEntry · (decl,
    { step, before := beforeE, after := afterE, source := if first then fm.source else "" }))

syntax (name := proofStepsStx) "proof_steps% " ident : term

@[term_elab proofStepsStx] def elabProofSteps : Term.TermElab := fun stx _ => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let steps := (stepsExt.getState (← getEnv)).getD n #[]
  if steps.isEmpty then throwError "{n} has no `explain` steps"
  return toExpr (steps.map (·.step)).toList

private def findStep (thm : Syntax) (id : String) : TermElabM StepRec := do
  let n ← realizeGlobalConstNoOverloadWithInfo thm
  let recs := (stepsExt.getState (← getEnv)).getD n #[]
  let some r := recs.find? (·.step.id == id)
    | throwError "{n} has no step \"{id}\"; its `explain` steps are {recs.map (·.step.id) |>.toList}"
  -- The goals mention the theorem's universe parameters; make them unknowns, so a variable
  -- `α : Type u` can be given `Nat`.
  let ps := (← getConstInfo n).levelParams
  let us ← ps.mapM fun _ => mkFreshLevelMVar
  let inst := Option.map (·.instantiateLevelParams ps us)
  return { r with before := inst r.before, after := inst r.after }

/-- A theorem's source, for showing the proof beside a scene. -/
structure ProofSource where
  text : String
  /-- The file line `text` starts at (1-based); `ProofStep.line`s are file lines. -/
  firstLine : Nat
  deriving Inhabited

syntax (name := proofSourceStx) "proof_source% " ident : term

@[term_elab proofSourceStx] def elabProofSource : Term.TermElab := fun stx _ => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some r := ((stepsExt.getState (← getEnv)).getD n #[])[0]? | throwError "{n} has no `explain` steps"
  let some rs ← findDeclarationRanges? n | throwError "no source position for {n}"
  let lines := (r.source.splitOn "\n").toArray
  let text := "\n".intercalate (lines.extract (rs.range.pos.line - 1) rs.range.endPos.line).toList
  return mkAppN (mkConst ``ProofSource.mk) #[toExpr text, toExpr rs.range.pos.line]

syntax (name := stepStx) "step% " ident str : term

@[term_elab stepStx] def elabStep : Term.TermElab := fun stx _ => do
  return toExpr (← findStep stx[1] (stx[2].isStrLit?.getD "")).step

/-- One side of an equation, evaluated: its value and the values of its top-level pieces. -/
structure Side (α : Type) where
  value : α
  parts : List α
  deriving Repr

/-- The operands of a chain of the same `++` or `+` as written: `a + b + c` is `(a + b) + c`, three
pieces, while `a + (b + c)` keeps its brackets and is two. -/
private partial def pieces (op : Name) (e : Expr) : Array Expr :=
  if e.isAppOfArity op 6 then pieces op (e.getArg! 4) |>.push (e.getArg! 5) else #[e]

private def sideOf (e : Expr) : MetaM Expr := do
  let ps := [``HAppend.hAppend, ``HAdd.hAdd].findSome? fun op =>
    if e.isAppOfArity op 6 then some (pieces op e) else none
  let ty ← inferType e
  mkAppM ``Side.mk #[e, ← mkListLit ty (ps.getD #[e]).toList]

/-- Check that what a beat draws for one side of a goal has the side's pieces, e.g. the cell
counts of each group against `picture%`'s numbers. A mismatch fails the scene's build. -/
def pictureIs [BEq α] [ToString α] (what : String) (side : Side α) (drawn : List α) : SceneM Unit :=
  check (side.parts == drawn) s!"{what}: the goal's pieces are {side.parts}, the picture draws {drawn}"

syntax pictureArg := "(" ident " := " term ")"
syntax (name := pictureStx) "picture% " ident str (&" after")? (ppSpace pictureArg)* : term

@[term_elab pictureStx] def elabPicture : Term.TermElab := fun stx _ => do
  let id := stx[2].isStrLit?.getD ""
  let r ← findStep stx[1] id
  let useAfter := !stx[3].isNone
  let some goal := if useAfter then r.after else r.before
    | throwError "step \"{id}\" has no goal {if useAfter then "after" else "before"} it"
  let args := stx[4].getArgs.map fun a => (a[1].getId, a[3])
  let mut e := goal
  let mut names := #[]
  while e.isForall do
    let .forallE bn ty body _ := e | break
    names := names.push bn
    let v ← match args.find? (·.1 == bn) with
      | some (_, s) => Term.withSynthesize (postpone := .no) (Term.elabTermEnsuringType s ty)
      | none => mkFreshExprMVar ty
    e := body.instantiate1 v
  for (a, s) in args do
    unless names.contains a do
      throwErrorAt s "step \"{id}\"'s goal has no variable {a}; it has {names.toList}"
  Term.synthesizeSyntheticMVarsNoPostponing
  e ← instantiateMVars e
  let some (_, l, rhs) := e.eq? | throwError "picture% needs an equation; step \"{id}\"'s goal is{indentExpr e}"
  if l.hasExprMVar || rhs.hasExprMVar then
    throwError "give a value for every variable the goal's sides use:{indentExpr e}"
  mkAppM ``Prod.mk #[← sideOf l, ← sideOf rhs]

/-- A beat for one proof step: same id, carrying the tactic it explains. -/
def explainBeat (s : ProofStep) (body : SceneM α) : SceneM α :=
  beat s.id body (tactic := some s.tactic)

end Motion
