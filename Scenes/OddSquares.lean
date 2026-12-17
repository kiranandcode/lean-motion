import Motion
import Proofs.OddSquares
open Motion

/-! Why the odd numbers add up to squares, told with the picture rather than the goals. The
proof lives in `Proofs/OddSquares.lean`; its `explain`ed steps are the beats here, and each beat
shows what the step means for the square: the last odd number is an L around the corner, the
rest is the smaller square, and the L is a row of `n` and a column of `n + 1`. -/

namespace OddSquaresScene

def u := 0.62
def ink := "#595959"
def tealInk := "#0097a7"
def orange := "#ffd8a8"
def orangeInk := "#e69138"
/-- One colour per odd number; the last is the one the proof peels off. -/
def shades : Array String := #["#e3f3f5", "#bde4e8", "#93d0d7", orange]

/-- The bottom-left corner of the square. -/
def O : Pt := ⟨-5.4, -1.7⟩

/-- The centre of cell `(col, row)` of a grid whose corner is `o`. -/
def at_ (o : Pt) (c : Nat × Nat) : Pt :=
  ⟨o.x + (c.1.toFloat + 0.5) * u, o.y + (c.2.toFloat + 0.5) * u⟩

/-- Where the `i`th of the `2k + 1` cells of odd number `k` goes: along the top of the L, round
the corner, and down its right side. -/
def gnomonCell (k i : Nat) : Nat × Nat := if i < k then (i, k) else (k, 2 * k - i)

def cell (fill : String) (p : Pt) : SceneM Mobj := rect (u - 0.07) (u - 0.07) p.x p.y fill ink 0.06

/-- The outline of odd number `k` as an L in a grid with corner `o`. -/
def lOutline (o : Pt) (k : Nat) : Path :=
  let k := k.toFloat
  let q (a b : Float) : Pt := ⟨o.x + a * u, o.y + b * u⟩
  Path.polyline [q 0 (k + 1), q (k + 1) (k + 1), q (k + 1) 0, q k 0, q k k, q 0 k] (closed := true)

/-- The tactic a beat explains, small at the bottom of the frame. -/
def tacticLine (s : ProofStep) : SceneM Mobj := do
  toEdge (← text s.tactic 0 0 0.28 "#8a8a8a" .mono) .down 0.3

def scene : Timeline := Scene.run "odd-squares" "Odd numbers make squares" do
  -- `cells[k]` are the cells of the `k`th odd number, `2k + 1` of them.
  let cells ← beat "claim" do
    say "Add up the odd numbers: one, three, five, seven."
    let mut cells : Array (Array Mobj) := #[]
    for k in [0:4] do
      cells := cells.push (← (Array.range (2 * k + 1)).mapM fun i => cell shades[k]! ⟨i.toFloat * u, 0⟩)
    let rows ← arrange (cells.map Mobj.group) .down 0.25 ⟨1.4, 0.3⟩ (aligned := .left)
    let labels ← (rows.zip #["1", "3", "5", "7"]).mapM fun (r, s) => do
      nextTo (← text s 0 0 0.45 ink) r .left 0.35
    for (cs, l) in cells.zip labels do
      playLagged (write l :: cs.toList.map create) 0.4 0.04
    wait 0.3
    say "Bend each one at its middle, and they nest into a square."
    let bend (k : Nat) : Anim := together <| (List.range (2 * k + 1)).map fun i =>
      let p := at_ O (gnomonCell k i)
      moveTo cells[k]![i]! p.x p.y (arc := -0.8)
    playLagged ((List.range 4).map bend ++ [together (labels.toList.map fadeOut)]) 1.3 0.25
    let sq ← groupNow cells.flatten
    let (bb, bl) ← braceLabel sq "4" .down
    let (lb, ll) ← braceLabel sq "4" .left
    let sum ← text "1 + 3 + 5 + 7 = 4 × 4" 2.6 0.6 0.5
    say "Four odd numbers make a four by four square."
    play [create bb, write bl, create lb, write ll] 0.8
    play [write sum] 0.9
    wait 0.4
    say "And it is always so: the first n odd numbers make an n by n square."
    let claim ← text "1 + 3 + ⋯ + (2n − 1) = n × n" 2.6 (-0.4) 0.5
    play [write claim] 1.0
    wait 0.5
    play [fadeOut sum, moveTo claim 2.6 3.2, fadeOut bb, fadeOut bl, fadeOut lb, fadeOut ll] 0.8
    return cells

  let sq ← groupNow cells.flatten
  let last := cells[3]!
  let inner := (cells.extract 0 3).flatten
  -- The pictures show the step from n = 3 to 4. Lean evaluates each step's goal at n = 3, and the
  -- cell counts drawn for each piece must match, or the scene does not build.
  let (peelL, peelR) := picture% OddSquares.oddSum_eq "peel" after (n := 3)
  pictureIs "peel: the smaller square and the L" peelL [inner.size, last.size]
  pictureIs "peel: the whole square" peelR [cells.flatten.size]
  let (_, splitR) := picture% OddSquares.oddSum_eq "split" after (n := 3)
  pictureIs "split: square, top row, side column" splitR
    [inner.size, (last.extract 0 3).size, (last.extract 3 7).size]

  let base := step% OddSquares.oddSum_eq "base"
  let tac ← explainBeat base do
    say "Lean proves it by induction on n. With no odd numbers there is nothing, and nothing is a zero by zero square."
    let t ← tacticLine base
    let c : Pt := ⟨2.6, 0.4⟩
    let box ← curve (Path.rect c (3 * u) (3 * u) 0.06) ink "none" 0.04 (key := "s")
    play [fade sq 0.15, write t, create box] 0.8
    let dot ← curve (Path.circle c 0.06) ink ink 0.04 (key := "s")
    play [transform box dot] 1.0
    let z ← nextTo (← text "0 = 0 × 0" 0 0 0.45) dot .down 0.35
    play [write z] 0.6
    wait 0.4
    play [fadeOut dot, fadeOut z, fade sq 1] 0.6
    return t

  -- The last odd number, pulled away from the square.
  let away : Pt := ⟨0.45, 0.45⟩
  let peel := step% OddSquares.oddSum_eq "peel"
  let (outline, lab, arr) ← explainBeat peel do
    say "Going from n to n + 1 adds one more odd number, 2n + 1. In the square it is the last L."
    let t ← tacticLine peel
    play [fadeOut tac, write t] 0.5
    let g ← groupNow last
    play [shift g away.x away.y] 0.8
    let outline ← curve (lOutline (O + away) 3) orangeInk "none" 0.05 (key := "outline")
    let lab ← text "2n + 1" 3.0 1.9 0.5 orangeInk
    let arr ← arrowBetween lab (← groupNow last) (angle := 0.9) (color := orangeInk)
    play [create outline] 0.8
    play [write lab, create arr] 0.8
    play [fadeOut t] 0.3
    return (outline, lab, arr)

  let ih := step% OddSquares.oddSum_eq "ih"
  let (nb, nl, nb', nl') ← explainBeat ih do
    say "What is left is the sum up to n, and by induction that is an n by n square."
    let t ← tacticLine ih
    let rest ← groupNow inner
    let sur ← surround rest 0.1 tealInk
    play [write t, create sur] 0.8
    play [indicate rest tealInk 1.04] 0.8
    let (b1, l1) ← braceLabel rest "n" .down (color := tealInk)
    let (b2, l2) ← braceLabel rest "n" .left (color := tealInk)
    play [fadeOut sur, create b1, write l1, create b2, write l2] 0.8
    play [fadeOut t] 0.3
    return (b1, l1, b2, l2)

  let split := step% OddSquares.oddSum_eq "split"
  let (tb, tl, cb, cl) ← explainBeat split do
    say "And the L is a row of n along the top and a column of n + 1 down the side."
    let t ← tacticLine split
    let arm ← groupNow (last.extract 0 3)
    let col ← groupNow (last.extract 3 7)
    let (tb, tl) ← braceLabel arm "n" .up (color := orangeInk)
    let (cb, cl) ← braceLabel col "n + 1" .right (color := orangeInk)
    play [write t, fadeOut arr, fadeOut lab] 0.5
    play [create tb, write tl] 0.7
    play [create cb, write cl] 0.7
    play [fadeOut t] 0.3
    return (tb, tl, cb, cl)

  let close := step% OddSquares.oddSum_eq "close"
  explainBeat close do
    say "Straighten the L out: n and then n + 1 more is 2n + 1, exactly the next odd number."
    let t ← tacticLine close
    -- The L as a row. The cells move straight, as the outline's corners do.
    let left : Pt := ⟨0.6, 0.3⟩
    let slots := (List.range 7).map fun i => at_ left (i, 0)
    let rowOutline ← curve (Path.rect ⟨left.x + 3.5 * u, left.y + u / 2⟩ (7 * u) u) orangeInk "none" 0.05
      (key := "outline")
    let armBox : Box := ⟨left.x, left.x + 3 * u, left.y, left.y + u⟩
    let colBox : Box := ⟨left.x + 3 * u, left.x + 7 * u, left.y, left.y + u⟩
    let tb' ← braceBox armBox .up (color := orangeInk)
    let cb' ← braceBox colBox .up (color := orangeInk)
    let tl' ← nextToBox (← text "n" 0 0 0.4 orangeInk) armBox .up 0.45
    let cl' ← nextToBox (← text "n + 1" 0 0 0.4 orangeInk) colBox .up 0.45
    let rowBox : Box := ⟨left.x, left.x + 7 * u, left.y, left.y + u⟩
    let sb ← braceBox rowBox .down (color := orangeInk)
    let sl ← nextToBox (← text "2n + 1" 0 0 0.5 orangeInk) rowBox .down 0.45
    play [write t] 0.4
    play ((last.toList.zip slots).map (fun (c, p) => moveTo c p.x p.y) ++
      [transform outline rowOutline, transform tb tb', transform tl tl',
       transform cb cb' (arc := 0.5), transform cl cl' (arc := 0.5)]) 1.6
    play [create sb, write sl] 0.8
    wait 0.6
    say "Put it back, and the n by n square has grown into an n + 1 by n + 1 square."
    let back := (List.range 7).map fun i => at_ O (gnomonCell 3 i)
    let lBack ← curve (lOutline O 3) orangeInk "none" 0.05 (key := "outline")
    let wholeBox : Box := ⟨O.x, O.x + 4 * u, O.y, O.y + 4 * u⟩
    let nb2 ← braceBox wholeBox .down (color := tealInk)
    let nb2' ← braceBox wholeBox .left (color := tealInk)
    let nl2 ← nextToBox (← text "n + 1" 0 0 0.4 tealInk) wholeBox .down 0.45
    let nl2' ← nextToBox (← text "n + 1" 0 0 0.4 tealInk) wholeBox .left 0.45
    play ((last.toList.zip back).map (fun (c, p) => moveTo c p.x p.y) ++
      [transform rowOutline lBack, fadeOut tb', fadeOut tl', fadeOut cb', fadeOut cl', fadeOut sb,
       fadeOut sl, transform nb nb2, transform nb' nb2', transform nl nl2, transform nl' nl2']) 1.6
    play [fadeOut lBack] 0.5
    let done ← nextTo (← text "∎" 0 0 0.6) (← groupNow cells.flatten) .right 0.6 (aligned := .down)
    play [write done, fadeOut t] 0.6
    wait 0.8

#eval «export» scene (covers := proof_steps% OddSquares.oddSum_eq) (proof := proof_source% OddSquares.oddSum_eq)

end OddSquaresScene
