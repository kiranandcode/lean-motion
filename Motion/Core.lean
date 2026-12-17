import Lean.Data.Json
import Std.Data.HashMap

/-!
# Motion: scenes, mobjects and the timeline

A scene is a `SceneM` program. Running it yields a `Timeline`: every object with its starting
properties, the beats (named stretches of time the narration can stretch), and keyframes in
beat-local time. The player only interpolates keyframes and draws; every layout and
animation decision is made here.

Units follow manim: the frame is 128/9 × 8 units, the origin is its centre, y points up.
-/

namespace Motion
open Lean (Json ToJson toJson)

def frameW : Float := 128 / 9
def frameH : Float := 8

/-- Rate functions, named so the player can evaluate them (`player/timeline.ts`). -/
inductive Ease
  | linear | smooth | rushInto | rushFrom | thereAndBack
  deriving Inhabited, BEq, Repr

def Ease.name : Ease → String
  | .linear => "linear" | .smooth => "smooth" | .rushInto => "rushInto"
  | .rushFrom => "rushFrom" | .thereAndBack => "thereAndBack"

/-- The rate function itself, as the player evaluates it (for motion Lean samples, such as along
an arc). -/
def Ease.eval : Ease → Float → Float
  | .linear, t => t
  | .smooth, t => smooth t
  | .rushInto, t => 2 * smooth (t / 2)
  | .rushFrom, t => 2 * smooth (t / 2 + 0.5) - 1
  | .thereAndBack, t => smooth (if t < 0.5 then 2 * t else 2 - 2 * t)
where
  smooth (t : Float) : Float :=
    let s (x : Float) := 1 / (1 + Float.exp (-x))
    let e := s (-5)
    max 0 (min 1 ((s (10 * (t - 0.5)) - e) / (1 - 2 * e)))

inductive Font | serif | sans | mono
  deriving Inhabited, BEq

def Font.name : Font → String
  | .serif => "serif" | .sans => "sans" | .mono => "mono"

/-- Advance width of one character as a fraction of the font size. Exact for Roboto Mono; an
estimate for the proportional fonts, used only for `nextTo`-style layout of whole labels. -/
def Font.advance : Font → Float
  | .mono => 0.6 | .serif => 0.55 | .sans => 0.52

/-- What an object is. Positions in `Props` place its centre. -/
inductive Shape
  | text (s : String) (size : Float) (font : Font) (weight : Nat := 400)
  | rect (w h : Float) (radius : Float := 0)
  | circle (r : Float)
  /-- A line from `a` to `b`, relative to the object's position. -/
  | line (ax ay bx by_ : Float) (arrow : Bool := false)
  /-- An SVG path in units, relative to the object's position, y up. -/
  | path (d : String)
  /-- Cubic Béziers whose points are the animatable property `pts` (see `Motion/Path.lean`), so
  `transform` can morph one curve into another. -/
  | curve (closed : Bool) (arrow : Bool := false)
  deriving Inhabited, BEq

def Shape.json : Shape → Json
  | .text s size font weight => Json.mkObj
      [("kind", "text"), ("text", s), ("size", toJson size), ("font", font.name), ("weight", weight)]
  | .rect w h r => Json.mkObj [("kind", "rect"), ("w", toJson w), ("h", toJson h), ("radius", toJson r)]
  | .circle r => Json.mkObj [("kind", "circle"), ("r", toJson r)]
  | .line ax ay bx by_ arrow => Json.mkObj
      [("kind", "line"), ("a", toJson #[ax, ay]), ("b", toJson #[bx, by_]), ("arrow", arrow)]
  | .path d => Json.mkObj [("kind", "path"), ("d", d)]
  | .curve closed arrow => Json.mkObj [("kind", "curve"), ("closed", closed), ("arrow", arrow)]

/-- Approximate half extents of a shape at scale 1. -/
def Shape.halfSize : Shape → Float × Float
  | .text s size font _ => (s.length.toFloat * size * font.advance / 2, size * 0.6)
  | .rect w h _ => (w / 2, h / 2)
  | .circle r => (r, r)
  | .line ax ay bx by_ _ => (max ax.abs bx.abs, max ay.abs by_.abs)
  | .path _ | .curve .. => (0.5, 0.5)

/-- A property value: a number, a colour, or a list of numbers (a curve's points, interpolated
element by element; Lean makes both ends the same length). -/
inductive Val | num (x : Float) | color (c : String) | pts (xs : Array Float)
  deriving Inhabited, BEq

def Val.json : Val → Json
  | .num x => toJson x
  | .color c => toJson c
  | .pts xs => toJson xs

instance : Coe Float Val := ⟨.num⟩

/-- The animatable properties. `draw` is how much of a stroke is drawn (create) or how many
characters of text are shown (write), from 0 to 1. -/
def defaultProps : List (String × Val) :=
  [("x", .num 0), ("y", .num 0), ("opacity", .num 1), ("scale", .num 1), ("rotation", .num 0),
   ("fill", .color "none"), ("stroke", .color "none"), ("strokeWidth", .num 0.04),
   ("draw", .num 1)]

abbrev Props := Std.HashMap String Val

structure Obj where
  id : String
  shape : Shape
  init : Props
  /-- Draw order; later objects are on top. -/
  z : Nat

/-- One keyframe: `prop` of `target` goes `from` → `to` over `[t0, t1]` of beat `beat`. -/
structure Key where
  target : String
  prop : String
  beat : Nat
  t0 : Float
  t1 : Float
  «from» : Val
  to : Val
  ease : Ease
  deriving Inhabited

/-- A word of the recorded voice-over: it starts `t0` and ends `t1` seconds after the beat's
narration starts. -/
structure Said where
  w : String
  t0 : Float
  t1 : Float
  deriving Inhabited

/-- What was said during one beat of the comped voice-over (`narration%`): its words and how long it
lasts. `hash` identifies this narration, so a player can tell when a beat fitted to it is out of
date. -/
structure BeatNarration where
  id : String
  speech : Float
  hash : String
  words : Array Said
  /-- Beat-local animation offsets where the recording held the picture while speaking; `play`
  makes each a rest pose (`restPose` in Motion/Anim.lean). -/
  holds : Array Float := #[]
  deriving Inhabited

/-- A beat: a stretch of animation the narration may extend with a hold after it. -/
structure Beat where
  id : String
  /-- What the speaker means to say here (the player shows it as a caption). -/
  script : Array String := #[]
  /-- The Lean tactic this beat explains, if any. -/
  tactic : Option String := none
  /-- Moments of the beat (beat-local times) to land on a spoken word or phrase of the
  voice-over (`cue`). -/
  cues : Array (Float × String) := #[]
  dur : Float := 0
  /-- The animation was authored to this narration (its hash and length): play the beat
  with its voice from the start, for as long as the longer of the two, instead of by the takes'
  recorded offsets. -/
  fit : Option (String × Float) := none

structure Timeline where
  id : String
  title : String
  background : String
  objs : Array Obj
  beats : Array Beat
  keys : Array Key
  /-- Checks the scene failed (`check`); `«export»` refuses to write a scene with any. -/
  errors : Array String := #[]

structure St where
  objs : Array Obj := #[]
  cur : Std.HashMap String Props := {}
  keys : Array Key := #[]
  beats : Array Beat := #[{ id := "start" }]
  /-- Time within the current beat. -/
  t : Float := 0
  fresh : Nat := 0
  errors : Array String := #[]
  /-- The scene's voice-over per beat (`useNarration`). -/
  narration : Array BeatNarration := #[]

abbrev SceneM := StateM St

/-- Fail the scene's build with `msg` unless `ok`. -/
def check (ok : Bool) (msg : String) : SceneM Unit :=
  unless ok do modify fun s => { s with errors := s.errors.push msg }

/-! ## Mobjects -/

/-- A part of a mobject: one drawn object, offset from the mobject's anchor, with a matching
key for transforms (two parts with the same key are "the same thing" across a transform). -/
structure Part where
  id : String
  key : String
  dx : Float
  dy : Float
  deriving Inhabited

/-- A handle on something on screen: one or more objects that move together. -/
structure Mobj where
  parts : Array Part
  /-- Anchor position (the centre of the bounding box when created). -/
  x : Float
  y : Float
  /-- Half extents of the bounding box. -/
  hw : Float
  hh : Float
  deriving Inhabited

def Mobj.left (m : Mobj) := m.x - m.hw
def Mobj.right (m : Mobj) := m.x + m.hw
def Mobj.top (m : Mobj) := m.y + m.hh
def Mobj.bottom (m : Mobj) := m.y - m.hh

def Mobj.at (m : Mobj) (x y : Float) : Mobj := { m with x, y }

/-- Combine mobjects into one; parts keep their positions. -/
def Mobj.group (ms : Array Mobj) : Mobj := Id.run do
  if ms.isEmpty then return default
  let l := ms.foldl (fun a m => min a m.left) (ms[0]!.left)
  let r := ms.foldl (fun a m => max a m.right) (ms[0]!.right)
  let b := ms.foldl (fun a m => min a m.bottom) (ms[0]!.bottom)
  let t := ms.foldl (fun a m => max a m.top) (ms[0]!.top)
  let cx := (l + r) / 2
  let cy := (b + t) / 2
  let parts := ms.foldl (init := #[]) fun acc m =>
    acc ++ m.parts.map fun p => { p with dx := p.dx + m.x - cx, dy := p.dy + m.y - cy }
  return { parts, x := cx, y := cy, hw := (r - l) / 2, hh := (t - b) / 2 }

/-- Rename every part's matching key with a prefix (to keep two copies apart). -/
def Mobj.keyed (m : Mobj) (pre : String) : Mobj :=
  { m with parts := m.parts.map fun p => { p with key := pre ++ p.key } }

namespace Scene

def freshId (base : String) : SceneM String := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s!"{base}{s.fresh}"

def curBeat : SceneM Nat := return (← get).beats.size - 1

def getProp (id prop : String) : SceneM Val := do
  let p := (← get).cur.getD id {}
  return p.getD prop (defaultProps.lookup prop |>.getD (.num 0))

def setProp (id prop : String) (v : Val) : SceneM Unit :=
  modify fun s => { s with cur := s.cur.insert id ((s.cur.getD id {}).insert prop v) }

def shapeOf (id : String) : SceneM Shape := do
  return ((← get).objs.find? (·.id == id)).map (·.shape) |>.getD (.circle 0)

/-- Animate one property from its current value to `v` over `[t0, t0+dur]` of this beat. -/
def animate (id prop : String) (v : Val) (t0 dur : Float) (ease : Ease := .smooth) : SceneM Unit := do
  let f ← getProp id prop
  let b ← curBeat
  let k : Key := ⟨id, prop, b, t0, t0 + dur, f, v, ease⟩
  modify fun s => { s with keys := s.keys.push k }
  setProp id prop v

/-- Set a property now, without animation. An object nothing has animated yet just starts with
the value, which keeps layout done before an object appears out of the keyframes. -/
def put (id prop : String) (v : Val) : SceneM Unit := do
  let s ← get
  if s.keys.any (·.target == id) then
    animate id prop v s.t 0 .linear
  else
    set { s with objs := s.objs.map fun (o : Obj) => if o.id == id then { o with init := o.init.insert prop v } else o }
    setProp id prop v

/-- Make an object with these starting properties (the rest are `defaultProps`). -/
def mkObj (shape : Shape) (props : List (String × Val)) (base := "o") : SceneM String := do
  let id ← freshId base
  let mut p : Props := {}
  for (k, v) in defaultProps ++ props do p := p.insert k v
  let s ← get
  set { s with objs := s.objs.push { id, shape, init := p, z := s.objs.size }, cur := s.cur.insert id p }
  return id

end Scene

/-! ## Making mobjects. Each is created hidden (opacity 0) and appears through an animation. -/

open Scene in
def single (shape : Shape) (x y : Float) (props : List (String × Val)) (key : String) : SceneM Mobj := do
  let id ← mkObj shape ([("x", .num x), ("y", .num y), ("opacity", .num 0)] ++ props)
  let (hw, hh) := shape.halfSize
  return { parts := #[{ id, key, dx := 0, dy := 0 }], x, y, hw, hh }

def text (s : String) (x y : Float) (size : Float := 0.5) (color := "#000000")
    (font := Font.serif) (weight := 400) : SceneM Mobj :=
  single (.text s size font weight) x y [("fill", .color color)] s

def rect (w h x y : Float) (fill := "none") (stroke := "#000000") (radius := 0.0) : SceneM Mobj :=
  single (.rect w h radius) x y [("fill", .color fill), ("stroke", .color stroke)] "rect"

def circle (r x y : Float) (fill := "none") (stroke := "#000000") : SceneM Mobj :=
  single (.circle r) x y [("fill", .color fill), ("stroke", .color stroke)] "circle"

def arrow (ax ay bx by_ : Float) (color := "#595959") (width := 0.04) : SceneM Mobj := do
  let cx := (ax + bx) / 2
  let cy := (ay + by_) / 2
  single (.line (ax - cx) (ay - cy) (bx - cx) (by_ - cy) true) cx cy
    [("stroke", .color color), ("strokeWidth", .num width)] "arrow"

/-- A box with a centred label; its parts are keyed `key/box` and `key/label`. -/
def labelled (label : String) (w h x y : Float) (fill : String) (key : String := label)
    (size := 0.45) (font := Font.mono) : SceneM Mobj := do
  let b ← rect w h x y fill "#595959" 0.08
  let t ← text label x y size "#000000" font
  return { Mobj.group #[b.keyed s!"{key}/", t.keyed s!"{key}/"] with x, y }

end Motion
