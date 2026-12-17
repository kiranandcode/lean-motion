import Motion
open Motion

/-! Why reversing a concatenation swaps the halves. The proof is the spine: each `explain`ed
tactic is a beat, and the goal it leaves is the line of code on screen. Under it, both sides of
that goal as cells, for x = 1, xs = [2, 3], ys = [4, 5] (the lists of the intro): `picture%` has
Lean evaluate each side and each of its `++` pieces, and the rows are drawn from those values. -/

namespace RevAppend

def rev : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

theorem rev_append (xs ys : List α) : rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => explain "base" simp [rev]
  | cons x xs ih =>
    explain "unfold" simp only [List.cons_append, rev]
    explain "ih" rw [ih]
    explain "assoc" rw [List.append_assoc]

def teal := "#bde4e8"
def orange := "#ffead1"
def tealInk := "#0097a7"
def orangeInk := "#e69138"
def ink := [("xs", tealInk), ("ys", orangeInk), ("x", tealInk)]

def cellW := 0.9
def gap := 0.12

/-- Cells for `labels`, left to right from `left`, keyed by label. -/
def cells (labels : List String) (fill : String) (left y : Float) : SceneM (Array Mobj) :=
  labels.toArray.mapIdxM fun i l =>
    labelled l cellW cellW (left + i.toFloat * (cellW + gap) + cellW / 2) y fill

/-- Where cell `i` of a row starting at `left` goes. -/
def slot (left : Float) (i : Nat) : Float := left + i.toFloat * (cellW + gap) + cellW / 2

def cw := 0.62
def pieceGap := 0.75

/-- One side of a goal: a box of cells per `++` piece, with `++` between, centred on `cx`. Keys
are the values, so a transform to the next goal moves each cell to its new place. -/
def sideRow (side : Side (List Nat)) (cx y : Float) (pre : String) : SceneM Mobj := do
  let width (p : List Nat) : Float := if p.isEmpty then 0.6 else p.length.toFloat * cw
  let w := side.parts.foldl (fun a p => a + width p) 0 + (side.parts.length.toFloat - 1) * pieceGap
  let mut x := cx - w / 2
  let mut ms := #[]
  let mut i := 0
  for piece in side.parts do
    if i > 0 then
      ms := ms.push ((← text "++" (x - pieceGap / 2) y 0.34 "#595959" .mono).keyed s!"{pre}{i}")
    let pw := width piece
    if piece.isEmpty then
      ms := ms.push ((← text "[]" (x + pw / 2) y 0.4 "#595959" .mono).keyed s!"{pre}nil")
    else
      ms := ms.push (← curve (Path.rect ⟨x + pw / 2, y⟩ (pw + 0.14) (cw + 0.14) 0.1) "#9a9a9a" "none" 0.03
        (key := s!"{pre}box{piece.headD 0}"))
      for (v, j) in piece.zipIdx do
        ms := ms.push (← labelled (toString v) (cw - 0.08) (cw - 0.08) (x + (j.toFloat + 0.5) * cw) y
          (if v ≥ 4 then orange else teal) (key := s!"{pre}{v}") (size := 0.34))
    x := x + pw + pieceGap
    i := i + 1
  return Mobj.group ms

def rowY := -0.7

/-- Both sides of a goal, evaluated, as `left = right`. -/
def goalRows (pic : Side (List Nat) × Side (List Nat)) : SceneM Mobj := do
  let l ← sideRow pic.1 (-3.6) rowY "L"
  let e ← text "=" 0 rowY 0.5 "#595959" .mono
  let r ← sideRow pic.2 3.6 rowY "R"
  return Mobj.group #[l, e, r]

def scene : Timeline := Scene.run "rev-append" "Reversing a concatenation" do
  let row := -0.3
  let left := -2.5 * (cellW + gap)

  let goal ← beat "intro" do
    say "Take two lists, xs and ys."
    let title ← text "rev (xs ++ ys) = rev ys ++ rev xs" 0 3.2 0.5 "#000000" .mono
    let xs ← cells ["1", "2", "3"] teal (left - 1) row
    let ys ← cells ["4", "5"] orange (left + 3 * (cellW + gap) + 1) row
    let lx ← text "xs" (xs[1]!.x) (row + 0.9) 0.4 tealInk .mono
    let ly ← text "ys" ((ys[0]!.x + ys[1]!.x) / 2) (row + 0.9) 0.4 orangeInk .mono
    playLagged (xs.toList ++ ys.toList |>.map create) 0.6 0.12
    play [write lx, write ly] 0.6
    wait 0.4
    say "Glue them together."
    play ((xs.toList.map (shift · 1 0)) ++ (ys.toList.map (shift · (-1) 0)) ++
      [fadeOut lx, fadeOut ly]) 0.8 (cue := "glue")
    say "Reverse the result, and the orange block comes out in front."
    let all := xs ++ ys
    play (all.toList.mapIdx fun i c => moveTo c (slot left (all.size - 1 - i)) row) 1.4 (cue := "reverse")
    wait 0.3
    say "That is the claim: rev of xs ++ ys is rev ys ++ rev xs."
    let g ← code "rev (xs ++ ys) = rev ys ++ rev xs" 0 2.0 0.42 ink
    play [write g] 1.0 (cue := "claim")
    play [fadeOut title] 0.4
    play (all.toList.map fadeOut) 0.6
    return g

  -- The proof's own goals, as code that morphs from step to step.
  let mut shown := goal
  let tac ← text "induction xs with" 0 (-3.2) 0.36 "#595959" .mono
  beat "induction" do
    say "Lean proves it by induction on xs."
    play [write tac] 0.7

  let base := step% rev_append "base"
  shown ← explainBeat base do
    say "If xs is empty, both sides are just rev ys."
    let t ← text base.tactic 0 (-3.2) 0.36 "#595959" .mono
    let b ← code (base.before.headD "") 0 2.0 0.42 ink
    play [transform shown b, transform tac t] 0.9
    let rows ← goalRows (picture% rev_append "base" (ys := [4, 5]))
    playLagged (rows.parts.toList.map fun p => create ⟨#[p], 0, 0, 0, 0⟩) 0.5 0.03
    let done ← text "✓" 4.0 2.0 0.6 tealInk .sans
    play [write done] 0.4 (cue := "both")
    let claim ← code "rev (xs ++ ys) = rev ys ++ rev xs" 0 2.0 0.42 ink
    play [fadeOut t, fadeOut done, fadeOut rows, transform b claim] 0.7
    return claim

  let unfold := step% rev_append "unfold"
  let before := picture% rev_append "unfold" (x := 1) (xs := [2, 3]) (ys := [4, 5])
  let afterUnfold := picture% rev_append "unfold" after (x := 1) (xs := [2, 3]) (ys := [4, 5])
  let (shown', rows) ← explainBeat unfold do
    say "Otherwise xs is x followed by the rest. Unfolding rev peels x off the front and puts it at the back."
    let t ← text unfold.tactic 0 (-3.2) 0.36 "#595959" .mono
    let b ← code (unfold.before.headD "") 0 2.0 0.42 ink
    let r0 ← goalRows before
    play [transform shown b, write t] 0.9
    playLagged (r0.parts.toList.map fun p => create ⟨#[p], 0, 0, 0, 0⟩) 0.5 0.02
    let a ← code (unfold.after.headD "") 0 2.0 0.42 ink
    let r1 ← goalRows afterUnfold
    play [transform b a, transform r0 r1] 1.2 (cue := "back")
    play [fadeOut t] 0.3
    return (a, r1)
  shown := shown'

  let ih := step% rev_append "ih"
  let afterIh := picture% rev_append "ih" after (x := 1) (xs := [2, 3]) (ys := [4, 5])
  let (shown', rows) ← explainBeat ih do
    say "The rest, xs ++ ys, is shorter, so the induction hypothesis already reverses it."
    let t ← text ih.tactic 0 (-3.2) 0.36 "#595959" .mono
    let h ← code (ih.hyps.getLast?.getD "") 0 1.0 0.36 ink "#595959"
    play [write t, fadeIn h] 0.7
    play [indicate h] 0.8 (cue := "hypothesis")
    let a ← code (ih.after.headD "") 0 2.0 0.42 ink
    let r1 ← goalRows afterIh
    play [transform shown a, transform rows r1] 1.2
    play [fadeOut t, fadeOut h] 0.3
    return (a, r1)
  shown := shown'

  let assoc := step% rev_append "assoc"
  explainBeat assoc do
    say "What is left is only where the brackets go, and append is associative."
    let t ← text assoc.tactic 0 (-3.2) 0.36 "#595959" .mono
    play [write t] 0.6
    -- The left side regrouped as the right side is: the same cells, one box fewer.
    let l' ← sideRow afterIh.2 (-3.6) rowY "L"
    let rest := { rows with parts := rows.parts.filter (·.key.startsWith "L" |> not) }
    let left := { rows with parts := rows.parts.filter (·.key.startsWith "L") }
    play [transform left l'] 1.0 (cue := "associative")
    let done ← text "∎" 0 1.2 0.6 "#000000" .serif
    play [indicate shown "#0097a7" 1.05, indicate rest "#0097a7" 1.05, write done] 0.8

#eval «export» scene (covers := proof_steps% rev_append) (proof := proof_source% rev_append)

end RevAppend
