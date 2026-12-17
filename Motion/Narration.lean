import Lean
import Motion.Core

/-!
# The recorded voice-over, at elaboration

`narration% "scene"` reads a transcript of the voice-over recorded for a scene
(`<MOTION_NARRATION or takes>/<scene>/narration.json`) and gives each beat its words, with times from
where the beat's narration starts, and how long it lasts. An animation written against it
(`play … (till := w)`, `spread`, `speech`, in `Motion/Anim.lean`) re-fits itself when the scene is
built again. With no transcript it is empty, and those fall back to the durations given.

```
{"beats": [{"id": "intro", "speech": 2.4, "hash": "any id for this recording",
            "words": [{"w": "Take", "t0": 0.1, "t1": 0.3}, …], "holds": []}]}
```
-/

namespace Motion
open Lean Elab Term

/-- A float as a literal of whole milliseconds. -/
private def floatE (x : Float) : Expr :=
  mkApp3 (mkConst ``Float.ofScientific) (mkNatLit (max 0 (x * 1000).round).toUInt64.toNat) (toExpr true) (mkNatLit 3)

instance : ToExpr Said where
  toExpr s := mkApp3 (mkConst ``Said.mk) (toExpr s.w) (floatE s.t0) (floatE s.t1)
  toTypeExpr := mkConst ``Said

instance : ToExpr BeatNarration where
  toExpr b := mkApp5 (mkConst ``BeatNarration.mk) (toExpr b.id) (floatE b.speech) (toExpr b.hash) (toExpr b.words)
    (mkApp2 (mkConst ``List.toArray [levelZero]) (mkConst ``Float) (b.holds.foldr (init := mkApp (mkConst ``List.nil [levelZero]) (mkConst ``Float))
      fun h acc => mkApp3 (mkConst ``List.cons [levelZero]) (mkConst ``Float) (floatE h) acc))
  toTypeExpr := mkConst ``BeatNarration

private def num (j : Json) (k : String) : Float :=
  match j.getObjValD k with
  | .num n => n.toFloat
  | _ => 0

private def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- The recorded narration of `scene`; empty when there is none. -/
def readNarration (scene : String) : IO (Array BeatNarration) := do
  let dir := (← IO.getEnv "MOTION_NARRATION").getD "takes"
  let file : System.FilePath := s!"{dir}/{scene}/narration.json"
  unless ← file.pathExists do return #[]
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let bs ← IO.ofExcept (j.getObjValAs? (Array Json) "beats")
  return bs.map fun b =>
    { id := str b "id", speech := num b "speech", hash := str b "hash",
      words := ((b.getObjValAs? (Array Json) "words").toOption.getD #[]).map fun w =>
        { w := str w "w", t0 := num w "t0", t1 := num w "t1" },
      holds := ((b.getObjValAs? (Array Json) "holds").toOption.getD #[]).map fun h =>
        match h with | .num n => n.toFloat | _ => 0 }

syntax (name := narrationTerm) "narration% " str : term

@[term_elab narrationTerm] def elabNarration : TermElab := fun stx _ => do
  let scene := stx[1].isStrLit?.getD ""
  let n ← try readNarration scene catch e => throwError m!"narration% \"{scene}\": {e.toMessageData}"
  return toExpr n

end Motion
