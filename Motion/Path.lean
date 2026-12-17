import Motion.Core

/-!
# Paths: cubic Béziers that can morph

A `Path` is a chain of cubic Bézier segments in scene units. A closed path repeats its start as
its last point, so open and closed paths are the same kind of thing and any two can be aligned:
`Path.align` splits segments until both paths have as many, and from then on morphing is
interpolating the points one by one, which is all the player does.
-/

namespace Motion

structure Pt where
  x : Float
  y : Float
  deriving Inhabited, BEq, Repr

namespace Pt
instance : Add Pt := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Sub Pt := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩
instance : Neg Pt := ⟨fun a => ⟨-a.x, -a.y⟩⟩
instance : HMul Float Pt Pt := ⟨fun k a => ⟨k * a.x, k * a.y⟩⟩
def lerp (a b : Pt) (u : Float) : Pt := ⟨a.x + (b.x - a.x) * u, a.y + (b.y - a.y) * u⟩
def norm (a : Pt) : Float := Float.sqrt (a.x * a.x + a.y * a.y)
def dist (a b : Pt) : Float := (a - b).norm
def angle (a : Pt) : Float := Float.atan2 a.y a.x
def rotate (a : Pt) (θ : Float) : Pt :=
  ⟨a.x * Float.cos θ - a.y * Float.sin θ, a.x * Float.sin θ + a.y * Float.cos θ⟩
def unit (a : Pt) : Pt := let n := a.norm; if n < 1e-9 then ⟨1, 0⟩ else (1 / n) * a
/-- `a` turned a quarter anticlockwise. -/
def perp (a : Pt) : Pt := ⟨-a.y, a.x⟩
def polar (r θ : Float) : Pt := ⟨r * Float.cos θ, r * Float.sin θ⟩
end Pt

def pi : Float := 3.141592653589793
def tau : Float := 2 * pi

/-- One cubic segment, continuing from where the previous one ended. -/
structure Seg where
  c1 : Pt
  c2 : Pt
  p : Pt
  deriving Inhabited

structure Path where
  start : Pt
  segs : Array Seg := #[]
  /-- Drawn joined up at the start (the closing segment is in `segs` either way). -/
  closed : Bool := false
  deriving Inhabited

namespace Path

def last (p : Path) : Pt := (p.segs.back?.map (·.p)).getD p.start

def curveTo (p : Path) (c1 c2 q : Pt) : Path := { p with segs := p.segs.push ⟨c1, c2, q⟩ }

def lineTo (p : Path) (q : Pt) : Path :=
  let a := p.last
  p.curveTo (a.lerp q (1 / 3)) (a.lerp q (2 / 3)) q

def polyline (ps : List Pt) (closed := false) : Path := Id.run do
  let some a := ps.head? | return { start := ⟨0, 0⟩ }
  let mut p : Path := { start := a, closed }
  for q in ps.tail do p := p.lineTo q
  if closed then p := p.lineTo a
  return p

def line (a b : Pt) : Path := polyline [a, b]

/-- Continue with an arc of `θ` radians (anticlockwise when positive) around `c`, from where the
path is now, in segments of at most a quarter turn. -/
def arcAround (p : Path) (c : Pt) (θ : Float) : Path := Id.run do
  let a := p.last
  let r := a.dist c
  let a0 := (a - c).angle
  let n := max (θ.abs / (pi / 2)).ceil 1
  let dθ := θ / n
  let h := 4 / 3 * Float.tan (dθ / 4) * r
  let mut out := p
  for i in [0:n.toUInt64.toNat] do
    let t0 := a0 + i.toFloat * dθ
    let t1 := t0 + dθ
    let s := c + Pt.polar r t0
    let e := c + Pt.polar r t1
    out := out.curveTo (s + h * Pt.polar 1 (t0 + pi / 2)) (e - h * Pt.polar 1 (t1 + pi / 2)) e
  return out

def arc (c : Pt) (r a0 θ : Float) : Path := ({ start := c + Pt.polar r a0 } : Path).arcAround c θ

def circle (c : Pt) (r : Float) : Path := { arc c r 0 tau with closed := true }

/-- A rectangle centred at `c`, corners rounded by `radius`, starting at the top left. -/
def rect (c : Pt) (w h : Float) (radius := 0.0) : Path := Id.run do
  let (hw, hh) := (w / 2, h / 2)
  let r := min radius (min hw hh)
  if r ≤ 0 then
    return polyline [⟨c.x - hw, c.y + hh⟩, ⟨c.x + hw, c.y + hh⟩, ⟨c.x + hw, c.y - hh⟩,
      ⟨c.x - hw, c.y - hh⟩] (closed := true)
  let p : Path := { start := ⟨c.x - hw + r, c.y + hh⟩, closed := true }
  return p.lineTo ⟨c.x + hw - r, c.y + hh⟩ |>.arcAround ⟨c.x + hw - r, c.y + hh - r⟩ (-pi / 2)
    |>.lineTo ⟨c.x + hw, c.y - hh + r⟩ |>.arcAround ⟨c.x + hw - r, c.y - hh + r⟩ (-pi / 2)
    |>.lineTo ⟨c.x - hw + r, c.y - hh⟩ |>.arcAround ⟨c.x - hw + r, c.y - hh + r⟩ (-pi / 2)
    |>.lineTo ⟨c.x - hw, c.y + hh - r⟩ |>.arcAround ⟨c.x - hw + r, c.y + hh - r⟩ (-pi / 2)

def map (p : Path) (f : Pt → Pt) : Path :=
  { p with start := f p.start, segs := p.segs.map fun s => ⟨f s.c1, f s.c2, f s.p⟩ }

/-- The centre of the arc from `a` to `b` turning through `θ` (anticlockwise when positive). -/
def arcCentre (a b : Pt) (θ : Float) : Pt :=
  let m := a.lerp b 0.5
  let half := a.dist b / 2
  m + (half / Float.tan (θ / 2)) * (b - a).unit.perp

/-- manim's `ArcBetweenPoints`: from `a` to `b` along a circle, turning through `θ`; a positive
angle bulges to the right of the way from `a` to `b`. A straight line when `θ` is 0. -/
def arcBetween (a b : Pt) (θ : Float := 0) : Path :=
  if θ.abs < 1e-4 then line a b
  else ({ start := a } : Path).arcAround (arcCentre a b θ) θ

/-- A curly brace from `a` to `b`, its point `depth` out to the right of the way from `a` to `b`
(so left to right, it points down). Always six segments, so braces morph into each other. -/
def brace (a b : Pt) (depth := 0.22) : Path := Id.run do
  let L := a.dist b
  let d := depth
  let q := min d (L / 4)
  let m := L / 2
  -- In local coordinates: along x from 0 to L, pointing down.
  let loc : Path := { start := ⟨0, 0⟩, segs := #[
    ⟨⟨0, -d * 0.45⟩, ⟨q * 0.3, -d / 2⟩, ⟨q, -d / 2⟩⟩,
    ⟨⟨q + (m - 2 * q) / 3, -d / 2⟩, ⟨q + 2 * (m - 2 * q) / 3, -d / 2⟩, ⟨m - q, -d / 2⟩⟩,
    ⟨⟨m - q * 0.4, -d / 2⟩, ⟨m, -d * 0.6⟩, ⟨m, -d⟩⟩,
    ⟨⟨m, -d * 0.6⟩, ⟨m + q * 0.4, -d / 2⟩, ⟨m + q, -d / 2⟩⟩,
    ⟨⟨m + q + (m - 2 * q) / 3, -d / 2⟩, ⟨m + q + 2 * (m - 2 * q) / 3, -d / 2⟩, ⟨L - q, -d / 2⟩⟩,
    ⟨⟨L - q * 0.3, -d / 2⟩, ⟨L, -d * 0.45⟩, ⟨L, 0⟩⟩] }
  let θ := (b - a).angle
  return loc.map fun p => a + p.rotate θ

def shift (p : Path) (d : Pt) : Path := p.map (· + d)

def append (p q : Path) : Path := { p with segs := p.segs ++ (q.shift (p.last - q.start)).segs }

def points (p : Path) : Array Pt :=
  p.segs.foldl (init := #[p.start]) fun acc s => acc.push s.c1 |>.push s.c2 |>.push s.p

/-- Bounds of the points (the curve lies inside its control points). -/
def bounds (p : Path) : Pt × Pt :=
  p.points.foldl (init := (p.start, p.start)) fun (lo, hi) q =>
    (⟨min lo.x q.x, min lo.y q.y⟩, ⟨max hi.x q.x, max hi.y q.y⟩)

def centre (p : Path) : Pt := let (lo, hi) := p.bounds; lo.lerp hi 0.5

/-- The points relative to `o`, flat: start, then c1 c2 p for each segment. -/
def flat (p : Path) (o : Pt) : Array Float :=
  p.points.foldl (init := #[]) fun acc q => acc.push (q.x - o.x) |>.push (q.y - o.y)

def ofFlat (xs : Array Float) (closed := false) : Path := Id.run do
  let pt (i : Nat) : Pt := ⟨xs[2 * i]!, xs[2 * i + 1]!⟩
  let n := (xs.size / 2 - 1) / 3
  let mut p : Path := { start := pt 0, closed }
  for i in [0:n] do p := p.curveTo (pt (3 * i + 1)) (pt (3 * i + 2)) (pt (3 * i + 3))
  return p

/-- A point at parameter `u` ∈ [0, 1], each segment taking an equal share. -/
def pointAt (p : Path) (u : Float) : Pt := Id.run do
  if p.segs.isEmpty then return p.start
  let n := p.segs.size.toFloat
  let v := max 0 (min 1 u) * n
  let i := min (v.floor.toUInt64.toNat) (p.segs.size - 1)
  let t := v - i.toFloat
  let a := if i == 0 then p.start else p.segs[i - 1]!.p
  let s := p.segs[i]!
  let mt := 1 - t
  return (mt * mt * mt) * a + (3 * mt * mt * t) * s.c1 + (3 * mt * t * t) * s.c2 + (t * t * t) * s.p

/-- Split the segment from `a` at `u` (de Casteljau). -/
def Seg.split (a : Pt) (s : Seg) (u : Float) : Seg × Seg :=
  let ab := a.lerp s.c1 u
  let bc := s.c1.lerp s.c2 u
  let cd := s.c2.lerp s.p u
  let abc := ab.lerp bc u
  let bcd := bc.lerp cd u
  let m := abc.lerp bcd u
  (⟨ab, abc, m⟩, ⟨bcd, cd, s.p⟩)

/-- Length of the control polygon: a cheap stand-in for arc length when sharing out splits. -/
private def Seg.size (a : Pt) (s : Seg) : Float := a.dist s.c1 + s.c1.dist s.c2 + s.c2.dist s.p

/-- The same curve in exactly `n` segments (`n` at least the current count): longer segments
are split into more pieces. -/
def subdivide (p : Path) (n : Nat) : Path := Id.run do
  if p.segs.isEmpty then
    return { p with segs := Array.replicate n ⟨p.start, p.start, p.start⟩ }
  if n ≤ p.segs.size then return p
  let starts := #[p.start] ++ p.segs.pop.map (·.p)
  let sizes := (starts.zip p.segs).map fun (a, s) => Seg.size a s + 1e-6
  let mut k := Array.replicate p.segs.size 1
  for _ in [0:n - p.segs.size] do
    let mut best := 0
    for i in [0:k.size] do
      if sizes[i]! / k[i]!.toFloat > sizes[best]! / k[best]!.toFloat then best := i
    k := k.modify best (· + 1)
  let mut segs := #[]
  for i in [0:p.segs.size] do
    let mut a := starts[i]!
    let mut s := p.segs[i]!
    for j in [0:k[i]! - 1] do
      let (l, r) := Seg.split a s (1 / (k[i]! - j).toFloat)
      segs := segs.push l
      a := l.p
      s := r
    segs := segs.push s
  return { p with segs }

/-- A closed path started from its `i`th point. -/
private def rotateStart (p : Path) (i : Nat) : Path :=
  if i == 0 || p.segs.isEmpty then p
  else { p with start := p.segs[i - 1]!.p, segs := p.segs.extract i p.segs.size ++ p.segs.extract 0 i }

/-- The same curve traced backwards. -/
def reverse (p : Path) : Path := Id.run do
  let starts := #[p.start] ++ p.segs.pop.map (·.p)
  let mut segs := #[]
  for i in [0:p.segs.size] do
    let j := p.segs.size - 1 - i
    let s := p.segs[j]!
    segs := segs.push ⟨s.c2, s.c1, starts[j]!⟩
  return { p with start := p.last, segs }

/-- Twice the signed area enclosed by the anchors: positive when the path runs anticlockwise. -/
def signedArea (p : Path) : Float := Id.run do
  let mut a := 0
  let mut prev := p.start
  for s in p.segs do
    a := a + prev.x * s.p.y - s.p.x * prev.y
    prev := s.p
  return a

/-- Both paths with the same number of segments. When both are closed, `q` starts from the
point (and in the direction) that makes the morph travel least, so a square turns into a circle
without twisting. -/
def align (p q : Path) : Path × Path := Id.run do
  let n := max p.segs.size q.segs.size
  let p' := p.subdivide n
  let q := if p.closed && q.closed && p.signedArea * q.signedArea < 0 then q.reverse else q
  let mut q' := q.subdivide n
  if p.closed && q.closed && n > 0 then
    let anchors (r : Path) := r.segs.map (·.p)
    let pa := anchors p'
    let cost (i : Nat) : Float := Id.run do
      let r := anchors (q'.rotateStart i)
      let mut c := 0
      for j in [0:n] do c := c + pa[j]!.dist r[j]!
      return c
    let mut best := 0
    let mut bestCost := cost 0
    for i in [1:n] do
      let c := cost i
      if c < bestCost then best := i; bestCost := c
    q' := q'.rotateStart best
  return (p', q')

end Path
end Motion
