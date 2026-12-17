import Motion
open Motion

/-! From a swap in C to unital resource algebras. The program runs on a picture of memory
(variables with arrows to cells); separation logic reads its spec as cutting that memory into
disjoint pieces; the pieces are then made abstract, and each law a resource algebra needs gets
its own beat and picture before joining a checklist. Fractional permissions close it, ticking
the checklist off. -/

namespace ResourceAlgebraScene

def ink := "#595959"
def teal := "#bde4e8"
def tealInk := "#0097a7"
def orange := "#ffead1"
def orangeInk := "#e69138"
def lilac := "#e3dcf5"
def lilacInk := "#6a4fb3"
def bad := "#f2d0d0"
def badInk := "#980000"

/-- One line of C, lines padded to one width so they line up on the left when centred on `cx`. -/
def cline (s : String) (cx y : Float) (w := 28) : SceneM Mobj :=
  code (s.pushn ' ' (w - s.length)) cx y 0.38 [("x", tealInk), ("y", orangeInk), ("t", lilacInk)]

/-- A variable: a small box with its name beside it. -/
def var (name : String) (x y : Float) (inkc : String) : SceneM Mobj := do
  let b ← rect 0.5 0.5 x y "#f3f3f3" ink 0.06
  let n ← text name (x - 0.6) y 0.44 inkc .mono
  return Mobj.group #[b, n]

/-- A dashed horizontal line from `x0` to `x1`. -/
def dashed (x0 x1 y : Float) (color := "#7a7a7a") : SceneM Mobj := do
  let n := ((x1 - x0) / 0.24).floor.toUInt64.toNat
  let ds ← (List.range n).toArray.mapM fun i => rect 0.13 0.04 (x0 + 0.12 + i.toFloat * 0.24) y color "none" 0
  return Mobj.group ds

/-- A dashed vertical line from `y0` to `y1`. -/
def dashedV (y0 y1 x : Float) (color := "#7a7a7a") : SceneM Mobj := do
  let n := ((y1 - y0) / 0.24).floor.toUInt64.toNat
  let ds ← (List.range n).toArray.mapM fun i => rect 0.04 0.13 x (y0 + 0.12 + i.toFloat * 0.24) color "none" 0
  return Mobj.group ds

/-- A resource: a blob with a name. -/
def blob (name : String) (x y : Float) (fill inkc : String) (key : String := name) : SceneM Mobj := do
  let c ← circle 0.55 x y fill inkc
  let n ← text name x y 0.4 inkc .serif
  return (Mobj.group #[c, n]).keyed s!"{key}/"

def scene : Timeline := Scene.run "resource-algebra" "From swap to resource algebras" do
  -- the recorded voice-over: where it holds the picture, plays settle into rest poses
  useNarration (narration% "resource-algebra")
  -- memory: two cells side by side, the pointer variables above them, t below
  let cAx := 3.0
  let cBx := 5.2
  let cy := 0.2
  let vy := 1.9
  let tx := 4.1
  let ty := -2.0
  -- where everything sits once the memory moves to the middle
  let dx := -(cAx + cBx) / 2

  -- 1. The program.
  let ls ← beat "code" do
    say "Here is a little swap function in C. Let's try to reason about it."
    let ls ← [ "void swap(int *x, int *y) {", "  int t = *x;", "  *x = *y;", "  *y = t;", "}" ]
      |>.toArray.mapIdxM fun i s => cline s 0 (1.2 - i.toFloat * 0.6)
    playLagged (ls.toList.map write) 0.7 0.18
    wait 0.5
    play (ls.toList.map (shift · (-3.6) 0)) 0.9
    return ls

  -- 2. Memory at the start.
  let (cellA, valA, cellB, valB, varX, varY) ← beat "memory" do
    say "At the start, x points to some cell in memory holding a, and y points to some cell holding b."
    let varX ← var "x" cAx vy tealInk
    let cellA ← rect 1.0 0.8 cAx cy teal tealInk 0.1
    let valA ← text "a" cAx cy 0.5 "#000000" .serif
    let arX ← arrow cAx (vy - 0.3) cAx (cy + 0.45) tealInk
    play [create varX] 0.4 (after := "pointer")
    play [create arX, create cellA, write valA] 0.7 (after := "points") (till := "value")
    let varY ← var "y" cBx vy orangeInk
    let cellB ← rect 1.0 0.8 cBx cy orange orangeInk 0.1
    let valB ← text "b" cBx cy 0.5 "#000000" .serif
    let arY ← arrow cBx (vy - 0.3) cBx (cy + 0.45) orangeInk
    play [create varY] 0.4 (after := "and")
    play [create arY, create cellB, write valB] 0.5
    return (cellA, valA, cellB, valB, Mobj.group #[varX, arX], Mobj.group #[varY, arY])

  -- 3. Running it.
  let (valA', valB', varT, title) ← beat "run" do
    say "We load the value at x into t,"
    let varT ← var "t" tx ty lilacInk
    play [indicate ls[1]! lilacInk 1.04, create varT] 0.6 (after := "store")
    let a1 ← text "a" cAx cy 0.5 "#000000" .serif
    play [fadeIn a1, moveTo a1 tx ty (arc := 0.5)] 0.9 (after := "value") (till := "temporary")
    say "then store b into x,"
    let b1 ← text "b" cBx cy 0.5 "#000000" .serif
    play [indicate ls[2]! tealInk 1.04, fadeIn b1, moveTo b1 cAx cy (arc := 1.0), fadeOut valA] 0.9
      (after := "swap") (till := "x")
    say "then store the value in t into y."
    let a2 ← text "a" tx ty 0.5 "#000000" .serif
    play [indicate ls[3]! orangeInk 1.04, fadeIn a2, moveTo a2 cBx cy (arc := 0.5), fadeOut valB, fadeOut a1] 0.9
      (after := "move") (till := "y")
    -- "using a logic such as separation logic" is said while the run still shows
    let t ← text "separation logic" 0 3.2 0.55 "#000000" .serif
    play ((ls.toList.map fadeOut) ++ [write t, fadeOut varT]) 0.9 (after := "separation")
    return (b1, a2, varT, t)

  -- 4. Verifying it.
  let (a0, b0) ← beat "verify" do
    say "How can we verify this? Separation logic."
    play [fadeOut varT] 0.2
    -- back to the start state
    let a0 ← text "a" cAx cy 0.5 "#000000" .serif
    let b0 ← text "b" cBx cy 0.5 "#000000" .serif
    play [transform valA' a0, transform valB' b0] 0.6
    let all := Mobj.group #[varX, varY, cellA, cellB, a0, b0]
    play [shift all dx 0] 0.9
    return (a0, b0)

  -- 5. The spec, each assertion under its cell.
  let fY := -2.0
  let fx ← text "x ↦ a" (-1.4) fY 0.55 tealInk .serif
  let fs ← text "∗" 0 fY 0.55 "#000000" .serif
  let fy ← text "y ↦ b" 1.4 fY 0.55 orangeInk .serif
  beat "spec" do
    say "Its specification starts from x points to a, star, y points to b."
    play [fadeOut title] 0.3
    play [write fx] 0.6 (till := "a")
    play [write fs] 0.6 (after := "separating") (till := "conjunct")
    play [write fy] 0.6 (after := "y") (till := "b")

  -- The memory now: cells at ±1.1, the grey box around both.
  let memW := 4.0
  let memH := 1.6
  let halfBot := cy - (memH - 0.25) / 2

  -- 6. What it means: partition the memory.
  let (grey, dash, sA, sB, oA, oB, lnA, lnB) ← beat "meaning" do
    say "What does this mean? Take the memory as a whole,"
    let grey ← rect memW memH 0 cy "none" "#9e9e9e" 0.14
    play [create grey] 0.8 (after := "split") (till := "into")
    say "split it into disjoint parts,"
    let dash ← dashedV (cy - memH / 2) (cy + memH / 2) 0
    play [create dash] 0.6 (after := "two") (till := "subsections")
    let sA ← rect (memW / 2 - 0.25) (memH - 0.25) (-memW / 4) cy "none" tealInk 0.1
    let sB ← rect (memW / 2 - 0.25) (memH - 0.25) (memW / 4) cy "none" orangeInk 0.1
    play [create sA, create sB] 0.6 (after := "subsections") (till := "such")
    say "and find a part where the first assertion holds, and a part where the second does."
    let oA ← surround fx 0.14 tealInk 0.3
    let lnA ← arrow fx.x (fY + 0.5) (-memW / 4) halfBot tealInk
    play [create oA, create lnA] 0.7 (after := "satisfy") (till := "a")
    let oB ← surround fy 0.14 orangeInk 0.3
    let lnB ← arrow fy.x (fY + 0.5) (memW / 4) halfBot orangeInk
    play [create oB, create lnB] 0.7 (after := "other") (till := "b")
    return (grey, dash, sA, sB, oA, oB, lnA, lnB)

  -- 7. Aliasing: no way to partition. (The beat leaves fresh copies of y's assertion on screen.)
  let (fy, oB, lnB) ← beat "aliasing" do
    say "Why is this useful? It rejects aliasing. For x points to a, star, x points to a, both assertions need the same cell,"
    let fx2 ← text "x ↦ a" fy.x fY 0.55 tealInk .serif
    let oB2 ← surround fx2 0.14 tealInk 0.3
    let lnB2 ← arrow fy.x (fY + 0.5) (-memW / 4 + 0.4) halfBot tealInk
    play [transform fy fx2, transform oB oB2, transform lnB lnB2, fadeOut sA, fadeOut sB] 0.9
      (after := "two") (till := "memory")
    say "and there is no way to partition the memory to give each its own."
    play [shift dash (-memW / 2 + 0.08) 0] 0.7 (after := "then")
    let no1 ← text "✗" (-memW / 2) (cy + memH / 2 + 0.35) 0.5 badInk .sans
    play [write no1] 0.3
    play [shift dash (memW - 0.16) 0, fadeOut no1] 0.9 (after := "would") (till := "hold")
    let no2 ← text "✗" (memW / 2) (cy + memH / 2 + 0.35) 0.5 badInk .sans
    play [write no2] 0.3
    let no ← text "✗ no way to partition" 0 (-3.1) 0.42 badInk .serif
    play [write no, recolor lnB2 badInk "stroke", recolor oB2 badInk "stroke"] 0.6 (after := "assertion") (till := "invalid")
    let fy2 ← text "y ↦ b" fy.x fY 0.55 orangeInk .serif
    let oB3 ← surround fy2 0.14 orangeInk 0.3
    let lnB3 ← arrow fy.x (fY + 0.5) (memW / 4) halfBot orangeInk
    play [transform fx2 fy2, transform oB2 oB3, transform lnB2 lnB3, shift dash (-memW / 2 + 0.08) 0,
      fadeOut no2, fadeOut no, fadeIn sA, fadeIn sB] 0.9 (after := "We") (till := "this")
    return (fy2, oB3, lnB3)

  -- 8. Generalise: heaplets become resources.
  let rY := 0.3
  let p1 : Pt := ⟨-1.2, rY⟩
  let p2 : Pt := ⟨1.2, rY⟩
  let hY := -1.6
  let r1 ← single (.circle 0.6) p1.x p1.y [("fill", .color teal), ("stroke", .color tealInk)] "rect"
  let r2 ← single (.circle 0.6) p2.x p2.y [("fill", .color orange), ("stroke", .color orangeInk)] "rect"
  let n1 ← text "r₁" p1.x p1.y 0.42 tealInk .serif
  let n2 ← text "r₂" p2.x p2.y 0.42 orangeInk .serif
  let pl ← text "⊕" 0 rY 0.5 ink .serif
  let region ← rect 6.9 2.0 1.2 rY "none" "#9e9e9e" 0.4
  let rl ← text "R" (-1.9) (rY + 0.75) 0.42 "#7a7a7a" .serif
  beat "generalise" do
    say "Now let's generalise. Wrap each heaplet up,"
    play [fadeOut varX, fadeOut varY, fadeOut lnA, fadeOut lnB, fadeOut oA, fadeOut oB, fadeOut dash] 0.6
    play [recolor sA teal, recolor sB orange, fadeOut cellA, fadeOut cellB] 0.7 (after := "resource") (till := "algebra")
    say "and forget it is a piece of heap: it is just some resource, r, from a set R."
    play [transform sA r1, transform sB r2, transform a0 n1, transform b0 n2, transform grey region,
      write rl] 1.4 (after := "abstract") (till := "facts")
    say "The heap assertions come along underneath, and star becomes a way to combine resources, ⊕."
    let star2 ← text "∗" 0 fY 0.55 "#000000" .serif
    play [moveTo fx p1.x hY, moveTo fs 0 hY, moveTo fy p2.x hY, fadeIn star2, moveTo star2 0 rY] 1.0
      (after := "values") (till := "set")
    play [transform star2 pl] 0.5 (till := "R")
    say "We also need an empty resource, ε, like the empty heap."

  -- The laws, one at a time; each then joins a list on the left.
  let listX := -4.6
  let listY (i : Nat) : Float := 3.3 - i.toFloat * 0.5
  let file (law : Mobj) (i : Nat) : SceneM Unit := do
    play [moveTo law listX (listY i), scaleTo law 0.6] 0.7
  let c1 := Mobj.group #[r1, n1]
  let c2 := Mobj.group #[r2, n2]

  -- 9. Commutativity: both rows swap.
  let lawC ← beat "comm" do
    say "First, combining shouldn't care about order: commutativity."
    let law ← text "r₁ ⊕ r₂ = r₂ ⊕ r₁" 0.8 2.9 0.5 "#000000" .serif
    play [write law] 0.7 (after := "first") (till := "It")
    play [moveTo c1 p2.x p2.y (arc := 1.6), moveTo c2 p1.x p1.y (arc := 1.6),
      moveTo fx p2.x hY (arc := -1.6), moveTo fy p1.x hY (arc := -1.6)] 1.2 (after := "matter") (till := "heaplets")
    play [moveTo c1 p1.x p1.y (arc := -1.6), moveTo c2 p2.x p2.y (arc := -1.6),
      moveTo fx p1.x hY (arc := 1.6), moveTo fy p2.x hY (arc := 1.6)] 0.9
    file law 0
    return law

  -- 10. Associativity: the grouping moves in both rows.
  let p3 : Pt := ⟨3.6, rY⟩
  let c3 := Mobj.group #[← circle 0.6 p3.x p3.y lilac lilacInk, ← text "r₃" p3.x p3.y 0.42 lilacInk .serif]
  let pl2 ← text "⊕" 2.4 rY 0.5 ink .serif
  let fs2 ← text "∗" 2.4 hY 0.55 "#000000" .serif
  let fz ← text "z ↦ c" p3.x hY 0.55 lilacInk .serif
  let lawA ← beat "assoc" do
    say "Second, associativity: it doesn't matter how we group them."
    let law ← text "(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)" 0.8 2.9 0.5 "#000000" .serif
    play [write law, create c3, write pl2, write fs2, write fz] 0.8 (after := "second") (till := "It")
    let g1 ← surround (← groupNow #[c1, c2]) 0.15 ink 0.5
    let h1 ← surround (← groupNow #[fx, fy]) 0.15 ink 0.3
    play [create g1, create h1] 0.6 (after := "matter") (till := "group")
    let g2 ← surround (← groupNow #[c2, c3]) 0.15 ink 0.5
    let h2 ← surround (← groupNow #[fy, fz]) 0.15 ink 0.3
    play [transform g1 g2, transform h1 h2] 1.0 (till := "validity")
    play [fadeOut g2, fadeOut h2, fadeOut c3, fadeOut pl2, fadeOut fs2, fadeOut fz] 0.5
    file law 1
    return law

  -- 11. Validity, and how it passes to the parts.
  let lawV ← beat "valid" do
    say "Third, validity. Some combinations make sense and some don't, and if a combination is valid, so are its parts."
    let law ← text "✓(r₁ ⊕ r₂) ⇒ ✓r₁" 0.8 2.9 0.5 "#000000" .serif
    play [write law] 0.7 (till := "heaplets")
    let v12 ← text "✓" 0 (rY + 1.0) 0.6 tealInk .sans
    let w12 ← text "✓" 0 (hY + 0.6) 0.5 tealInk .sans
    play [write v12, write w12] 0.5 (after := "satisfy") (till := "heap")
    play [shift c1 (-0.5) 0, shift c2 0.5 0, shift fx (-0.5) 0, shift fy 0.5 0,
      moveTo v12 (p1.x - 0.5) (rY + 1.0), moveTo w12 (p1.x - 0.5) (hY + 0.6)] 0.7 (after := "each") (till := "valid")
    play [shift c1 0.5 0, shift c2 (-0.5) 0, shift fx 0.5 0, shift fy (-0.5) 0, fadeOut v12, fadeOut w12] 0.6
    file law 2
    return law

  -- 12. The unit.
  let lawU ← beat "unit" do
    say "And it should be unital: the empty resource changes nothing, like emp in separation logic."
    let law ← text "ε ⊕ r = r" 0.8 2.9 0.5 "#000000" .serif
    let e := Mobj.group #[← circle 0.6 (-3.4) rY "none" "#ababab", ← text "ε" (-3.4) rY 0.42 "#ababab" .serif]
    let em ← text "emp" (-3.4) hY 0.5 "#7a7a7a" .serif
    play [write law, create e, write em] 0.7 (after := "unit") (till := "where")
    play [moveTo e p1.x p1.y, moveTo em p1.x hY] 0.8 (after := "merge") (till := "empty")
    play [fadeOut e, fadeOut em, indicate c1 tealInk 1.08, indicate fx tealInk 1.08] 0.6
    file law 3
    return law

  -- 13. The rules belong together: a unital resource algebra, with instances.
  let laws := Mobj.group #[lawC, lawA, lawV, lawU]
  let (root, kids) ← beat "instances" do
    say "Together these rules make a unital resource algebra."
    play [fadeOut c1, fadeOut c2, fadeOut pl, fadeOut region, fadeOut rl, fadeOut fx, fadeOut fs, fadeOut fy] 0.6
      (after := "Putting")
    play [moveTo laws 0 2.0] 0.8 (till := "unital")
    let rt ← text "unital resource algebra" 0 3.4 0.46 "#000000" .serif
    let rb ← surround (← groupNow #[lawC, lawA, lawV, lawU]) 0.25 ink 0.15
    play [write rt, create rb] 0.7 (till := "algebra")
    let bb ← rb.box
    say "Exact separation logic is one instance of it: heaps, with disjoint union, and the empty heap."
    let ex ← text "exact separation logic" (-3.8) (-1.4) 0.42 tealInk .serif
    let exs ← text "heaps,  ⊕ = ⊎,  ε = ∅" (-3.8) (-2.0) 0.36 ink .serif
    let l1 ← arrow (-0.8) bb.b (-3.2) (-1.0) "#ababab"
    play [create l1, write ex, write exs] 0.8 (after := "instantiate") (till := "logic")
    say "Fractional permissions are another."
    let fr ← text "fractional permissions" 3.8 (-1.4) 0.42 orangeInk .serif
    let frs ← text "fractions,  ⊕ = +,  ε = 0" 3.8 (-2.0) 0.36 ink .serif
    let l2 ← arrow 0.8 bb.b 3.2 (-1.0) "#ababab"
    play [create l2, write fr, write frs] 0.8 (after := "fractional") (till := "logic")
    return (Mobj.group #[laws, rt, rb, l1, l2], (Mobj.group #[ex, exs], fr, frs))
  let (exNode, fr, frs) := kids

  -- 14. Focus on fractional permissions.
  beat "fractions" do
    say "Let's look at fractional permissions."
    play [fadeOut root, fadeOut exNode, fadeOut frs, moveTo fr 0 3.3] 0.8
    let cell ← rect 1.2 0.9 0 0.6 teal tealInk 0.1
    let one ← text "x ↦¹ a" 0 (-0.4) 0.42 tealInk .serif
    play [create cell, write one] 0.6 (till := "fraction")
    let h1 ← rect 0.6 0.9 (-0.3) 0.6 teal tealInk 0.06
    let h2 ← rect 0.6 0.9 0.3 0.6 teal tealInk 0.06
    play [fadeIn h1, fadeIn h2, fadeOut cell, fadeOut one] 0.4 (after := "partition")
    let q1 ← text "x ↦½ a" (-1.6) (-0.4) 0.4 tealInk .serif
    let q2 ← text "x ↦½ a" 1.6 (-0.4) 0.4 tealInk .serif
    play [shift h1 (-1.3) 0, shift h2 1.3 0, write q1, write q2] 0.9 (after := "split") (till := "appropriately")
    say "A cell can be split into halves. Each half lets you read it; only the whole lets you write. Two halves combine back into the whole."
    let law ← text "x ↦½ a ⊕ x ↦½ a = x ↦¹ a" 0 2.2 0.46 "#000000" .serif
    play [write law] 0.8
    play [shift h1 1.3 0, shift h2 (-1.3) 0, fadeOut q1, fadeOut q2] 0.8
    let v ← text "valid:  q ≤ 1" 0 (-1.4) 0.44 tealInk .serif
    play [write v] 0.8 (after := "Validity") (till := "1")
    play [fadeOut law, fadeOut h1, fadeOut h2, fadeOut v] 0.4

  -- 15. Check the rules for fractions.
  beat "check" do
    say "And fractions satisfy every rule: combining is adding, valid means at most one, and the empty resource is zero."
    let inst ← text "⊕ = +,   ✓q ⇔ q ≤ 1,   ε = 0" 0 2.4 0.4 "#000000" .serif
    play [write inst] 0.8 (till := "zero")
    let rules := #["p + q = q + p", "(p + q) + r = p + (q + r)", "p + q ≤ 1 ⇒ p ≤ 1", "0 + q = q"]
    let mut steps : List (List Anim) := []
    for i in [0:4] do
      let r ← text rules[i]! 0 (1.4 - i.toFloat * 0.6) 0.4 ink .serif
      let tick ← text "✓" (r.hw + 0.5) (1.4 - i.toFloat * 0.6) 0.42 tealInk .sans
      steps := steps ++ [[write r, write tick]]
    waitFor "similarly"
    spread steps 0.6 (till := "resources")
    say "So fractions form a unital resource algebra too, and separation logic over them works just as it did for heaps."
    wait 1.0

#eval «export» scene

end ResourceAlgebraScene
