import Motion.Anim

/-!
# Layout: placing things relative to each other

manim's positioning, in scene units: `nextTo`, `alignTo`, `arrange`, `toEdge`, and things drawn
around other things (`surround`, `brace`, `arrowBetween`). Each reads where its mobjects are
now, so layout can follow earlier animation. The plain forms move a mobject at once (use them
before it appears); the `Anim` forms (`moveNextTo`, `rearrange`) animate the same move.

Sizes are bounding boxes at scale 1: exact for shapes and Roboto Mono, estimated for
proportional text.
-/

namespace Motion
open Scene

/-- A direction: `Dir.right`, `Dir.up`, ... or a corner such as `Dir.ul`. -/
structure Dir where
  x : Float
  y : Float
  deriving Inhabited, BEq

namespace Dir
def none : Dir := ⟨0, 0⟩
def left : Dir := ⟨-1, 0⟩
def right : Dir := ⟨1, 0⟩
def up : Dir := ⟨0, 1⟩
def down : Dir := ⟨0, -1⟩
def ul : Dir := ⟨-1, 1⟩
def ur : Dir := ⟨1, 1⟩
def dl : Dir := ⟨-1, -1⟩
def dr : Dir := ⟨1, -1⟩
instance : Neg Dir := ⟨fun d => ⟨-d.x, -d.y⟩⟩
instance : Add Dir := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
def pt (d : Dir) : Pt := ⟨d.x, d.y⟩
end Dir

/-- A bounding box. -/
structure Box where
  l : Float
  r : Float
  b : Float
  t : Float
  deriving Inhabited

namespace Box
def cx (x : Box) : Float := (x.l + x.r) / 2
def cy (x : Box) : Float := (x.b + x.t) / 2
def hw (x : Box) : Float := (x.r - x.l) / 2
def hh (x : Box) : Float := (x.t - x.b) / 2
def centre (x : Box) : Pt := ⟨x.cx, x.cy⟩
/-- The point of the box in direction `d`: an edge's middle, a corner, or the centre. -/
def edge (x : Box) (d : Dir) : Pt := ⟨x.cx + d.x * x.hw, x.cy + d.y * x.hh⟩
def grow (x : Box) (by_ : Float) : Box := ⟨x.l - by_, x.r + by_, x.b - by_, x.t + by_⟩
def union (x y : Box) : Box := ⟨min x.l y.l, max x.r y.r, min x.b y.b, max x.t y.t⟩
/-- Where a ray from the centre in direction `v` leaves the box. -/
def exit (x : Box) (v : Pt) : Pt :=
  let sx := if v.x.abs < 1e-9 then 1e9 else x.hw / v.x.abs
  let sy := if v.y.abs < 1e-9 then 1e9 else x.hh / v.y.abs
  x.centre + (min sx sy) * v
end Box

def frameBox : Box := ⟨-frameW / 2, frameW / 2, -frameH / 2, frameH / 2⟩

/-- Where `m` is now. -/
def Mobj.box (m : Mobj) : SceneM Box := do
  let (x, y) ← m.pos
  return ⟨x - m.hw, x + m.hw, y - m.hh, y + m.hh⟩

/-- The handle with its anchor where `m` is now. Handles keep the anchor they were made with,
so group mobjects that have moved with this. -/
def Mobj.now (m : Mobj) : SceneM Mobj := do
  let (x, y) ← m.pos
  return { m with x, y }

/-- `Mobj.group` of where things are now. -/
def groupNow (ms : Array Mobj) : SceneM Mobj := return Mobj.group (← ms.mapM (·.now))

def boxOf (ms : Array Mobj) : SceneM Box := do
  let some m := ms[0]? | return ⟨0, 0, 0, 0⟩
  ms.foldlM (init := ← m.box) fun acc m => return acc.union (← m.box)

/-- Move `m`'s anchor to `(x, y)` at once. -/
def place (m : Mobj) (x y : Float) : SceneM Mobj := do
  let (ax, ay) ← m.pos
  for p in m.parts do
    let .num px ← getProp p.id "x" | pure ()
    let .num py ← getProp p.id "y" | pure ()
    put p.id "x" (.num (px - ax + x))
    put p.id "y" (.num (py - ay + y))
  return { m with x, y }

/-- Where `m`'s anchor goes to sit beside `target` in direction `d`, `buff` away. `aligned`
lines up an edge as well: `nextTo m t .right (aligned := .up)` puts `m` right of `t` with their
tops level. -/
def anchorNextTo (m : Mobj) (target : Box) (d : Dir) (buff := 0.25) (aligned := Dir.none) : Pt :=
  let p := target.edge (d + aligned) + buff * d.pt
  ⟨p.x - (aligned.x - d.x) * m.hw, p.y - (aligned.y - d.y) * m.hh⟩

def nextToBox (m : Mobj) (target : Box) (d : Dir) (buff := 0.25) (aligned := Dir.none) :
    SceneM Mobj := do
  let p := anchorNextTo m target d buff aligned
  place m p.x p.y

/-- manim's `next_to`: put `m` beside `target`, at once. -/
def nextTo (m target : Mobj) (d : Dir) (buff := 0.25) (aligned := Dir.none) : SceneM Mobj := do
  nextToBox m (← target.box) d buff aligned

/-- Animate `m` to beside `target` (where `target` is when this plays). -/
def moveNextTo (m target : Mobj) (d : Dir) (buff := 0.25) (aligned := Dir.none) (arc := 0.0) :
    Anim := ⟨fun t0 dur e => do
  let p := anchorNextTo m (← target.box) d buff aligned
  (moveTo m p.x p.y arc).run t0 dur e⟩

/-- Line `m` up with `target` along one side: `alignTo m t .left` makes their left edges level
and leaves `m`'s other coordinate alone. -/
def alignTo (m target : Mobj) (d : Dir) : SceneM Mobj := do
  let b ← m.box
  let t ← target.box
  let (x, y) ← m.pos
  let dx := if d.x == 0 then 0 else (t.edge d).x - (b.edge d).x
  let dy := if d.y == 0 then 0 else (t.edge d).y - (b.edge d).y
  place m (x + dx) (y + dy)

/-- Against the edge (or corner) of the frame, `buff` in from it. -/
def toEdge (m : Mobj) (d : Dir) (buff := 0.5) : SceneM Mobj := do
  let (x, y) ← m.pos
  let p := frameBox.edge d
  let x' := if d.x == 0 then x else p.x - d.x * (buff + m.hw)
  let y' := if d.y == 0 then y else p.y - d.y * (buff + m.hh)
  place m x' y'

/-- Anchors for `ms` laid out one after another in direction `d`, `buff` apart, centred on `at_`.
`aligned` lines their edges up (e.g. `.down` for a row standing on one baseline). -/
def arrangedAnchors (ms : Array Mobj) (d := Dir.right) (buff := 0.25) (at_ : Pt := ⟨0, 0⟩)
    (aligned := Dir.none) : Array Pt := Id.run do
  let some m0 := ms[0]? | return #[]
  -- Lay out from the origin, then shift the whole run to be centred on `at_`.
  let mut out : Array Pt := #[⟨0, 0⟩]
  let mut prev : Box := ⟨-m0.hw, m0.hw, -m0.hh, m0.hh⟩
  let mut all := prev
  for m in ms.extract 1 ms.size do
    let p := anchorNextTo m prev d buff aligned
    out := out.push p
    prev := ⟨p.x - m.hw, p.x + m.hw, p.y - m.hh, p.y + m.hh⟩
    all := all.union prev
  let off := at_ - all.centre
  return out.map (· + off)

/-- manim's `arrange`, at once. Returns the moved mobjects. -/
def arrange (ms : Array Mobj) (d := Dir.right) (buff := 0.25) (at_ : Pt := ⟨0, 0⟩)
    (aligned := Dir.none) : SceneM (Array Mobj) :=
  (ms.zip (arrangedAnchors ms d buff at_ aligned)).mapM fun (m, p) => place m p.x p.y

/-- Animate `ms` into an arrangement. -/
def rearrange (ms : Array Mobj) (d := Dir.right) (buff := 0.25) (at_ : Pt := ⟨0, 0⟩)
    (aligned := Dir.none) (arc := 0.0) : List Anim :=
  (ms.zip (arrangedAnchors ms d buff at_ aligned)).toList.map fun (m, p) => moveTo m p.x p.y arc

/-- Lay `ms` out in rows of `cols`, left to right and top to bottom, centred on `at_`. -/
def arrangeGrid (ms : Array Mobj) (cols : Nat) (buff := 0.25) (at_ : Pt := ⟨0, 0⟩) :
    SceneM (Array Mobj) := do
  let w := ms.foldl (fun a m => max a (2 * m.hw)) 0
  let h := ms.foldl (fun a m => max a (2 * m.hh)) 0
  let rows := (ms.size + cols - 1) / cols
  let gw := cols.toFloat * w + (cols.toFloat - 1) * buff
  let gh := rows.toFloat * h + (rows.toFloat - 1) * buff
  ms.mapIdxM fun i m =>
    place m (at_.x - gw / 2 + w / 2 + (i % cols).toFloat * (w + buff))
      (at_.y + gh / 2 - h / 2 - (i / cols).toFloat * (h + buff))

/-! ## Curves -/

/-- A curve from a path in scene coordinates. Its key is `key`, so two curves with the same key
morph into each other under `transform`. -/
def curve (p : Path) (stroke := "#000000") (fill := "none") (width := 0.04) (arrow := false)
    (key := "curve") : SceneM Mobj := do
  let c := p.centre
  let (lo, hi) := p.bounds
  let id ← mkObj (.curve p.closed arrow)
    [("x", .num c.x), ("y", .num c.y), ("opacity", .num 0), ("pts", .pts (p.flat c)),
     ("fill", .color fill), ("stroke", .color stroke), ("strokeWidth", .num width)] "c"
  return { parts := #[{ id, key, dx := 0, dy := 0 }], x := c.x, y := c.y,
           hw := (hi.x - lo.x) / 2, hh := (hi.y - lo.y) / 2 }

/-- An arrow from `a` to `b`, straight or bent through `angle` (see `Path.arcBetween`). -/
def curvedArrow (a b : Pt) (angle := 0.0) (color := "#595959") (width := 0.04)
    (key := "arrow") : SceneM Mobj :=
  curve (Path.arcBetween a b angle) color "none" width true key

/-- An arrow from `a`'s box to `b`'s box, `buff` clear of both, bent through `angle`. -/
def arrowBetween (a b : Mobj) (angle := 0.0) (buff := 0.12) (color := "#595959")
    (width := 0.04) (key := "arrow") : SceneM Mobj := do
  let ba ← a.box
  let bb ← b.box
  let chord := (bb.centre - ba.centre).unit
  -- An arc turning through `angle` leaves at `angle/2` to the chord and arrives at `-angle/2`.
  let out := chord.rotate (-angle / 2)
  let into := chord.rotate (angle / 2)
  let s := ba.exit out + buff * out
  let e := bb.exit (-into) - buff * into
  curvedArrow s e angle color width key

/-- A rectangle around `m`, `buff` clear of it. Keyed `surround`, so it can morph to surround
something else. -/
def surround (m : Mobj) (buff := 0.15) (color := "#e69138") (radius := 0.08) (width := 0.05)
    (fill := "none") : SceneM Mobj := do
  let b := (← m.box).grow buff
  curve (Path.rect b.centre (2 * b.hw) (2 * b.hh) radius) color fill width (key := "surround")

/-- A curly brace along one side of `m`, pointing away from it in direction `d`
(`.down`, `.up`, `.left` or `.right`). Keyed `brace`, so a brace morphs into another. -/
def braceBox (b : Box) (d := Dir.down) (buff := 0.1) (depth := 0.22) (color := "#595959")
    (width := 0.035) : SceneM Mobj := do
  -- The brace runs so that its point is on its right (see `Path.brace`).
  let run : Pt := d.pt.perp
  let half := if d.x == 0 then b.hw else b.hh
  let base := b.edge d + buff * d.pt
  curve (Path.brace (base - half * run) (base + half * run) depth) color "none" width
    (key := "brace")

def brace (m : Mobj) (d := Dir.down) (buff := 0.1) (depth := 0.22) (color := "#595959")
    (width := 0.035) : SceneM Mobj := do
  braceBox (← m.box) d buff depth color width

/-- A brace with a label beyond its point. -/
def braceLabel (m : Mobj) (label : String) (d := Dir.down) (size := 0.4) (color := "#595959")
    (font := Font.serif) (buff := 0.1) : SceneM (Mobj × Mobj) := do
  let br ← brace m d buff (color := color)
  let t ← text label 0 0 size color font
  let t ← nextTo t br d 0.12
  return (br, t)

end Motion
