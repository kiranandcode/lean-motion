import Motion.Core
import Motion.Path

/-!
# Animations

An `Anim` emits keyframes for a time window of the current beat. `play` runs several over the
same window and moves the clock on; `beat` starts a new beat. Positions are read from the
scene state, so `shift` and `moveTo` compose without the caller tracking where things are.
-/

namespace Motion
open Scene

structure Anim where
  run : (t0 dur : Float) → Ease → SceneM Unit

/-- The anchor of a mobject now (its creation anchor, moved by what has happened since). -/
def Mobj.pos (m : Mobj) : SceneM (Float × Float) := do
  let some p := m.parts[0]? | return (m.x, m.y)
  let .num x ← getProp p.id "x" | return (m.x, m.y)
  let .num y ← getProp p.id "y" | return (m.x, m.y)
  return (x - p.dx, y - p.dy)

private def each (m : Mobj) (f : Part → Float → Float → Ease → SceneM Unit) : Anim :=
  ⟨fun t0 dur e => m.parts.forM fun p => f p t0 dur e⟩

/-- Set a property now, with no animation. -/
def setNow (m : Mobj) (prop : String) (v : Val) : SceneM Unit := do
  let t := (← get).t
  m.parts.forM fun p => animate p.id prop v t 0 .linear

def fadeIn (m : Mobj) : Anim := each m fun p t0 d e => animate p.id "opacity" (.num 1) t0 d e
def fadeOut (m : Mobj) : Anim := each m fun p t0 d e => animate p.id "opacity" (.num 0) t0 d e

/-- Draw strokes (then fill) or write text out, character by character. -/
def create (m : Mobj) : Anim := each m fun p t0 d e => do
  animate p.id "draw" (.num 0) t0 0 .linear
  animate p.id "opacity" (.num 1) t0 0 .linear
  animate p.id "draw" (.num 1) t0 d e

def write := create

/-- Remove by un-drawing. -/
def uncreate (m : Mobj) : Anim := each m fun p t0 d e => do
  animate p.id "draw" (.num 0) t0 d e
  animate p.id "opacity" (.num 0) (t0 + d) 0 .linear

/-- Move one object to `to`: straight, or along an arc turning through `arc` radians (manim's
`path_arc`; positive bulges to the right of the way it goes). An arc is sampled here into short
linear keys, so the player still only interpolates. -/
def moveObj (id : String) (to : Pt) (t0 d : Float) (e : Ease) (arc := 0.0) : SceneM Unit := do
  let .num x ← getProp id "x" | pure ()
  let .num y ← getProp id "y" | pure ()
  let a : Pt := ⟨x, y⟩
  if arc.abs < 1e-4 || d ≤ 0 || a.dist to < 1e-6 then
    animate id "x" (.num to.x) t0 d e
    animate id "y" (.num to.y) t0 d e
    return
  let c := Path.arcCentre a to arc
  let n := 16
  for i in [0:n] do
    let p := if i + 1 == n then to else c + (a - c).rotate (arc * e.eval ((i + 1).toFloat / n.toFloat))
    let s := t0 + d * i.toFloat / n.toFloat
    animate id "x" (.num p.x) s (d / n.toFloat) .linear
    animate id "y" (.num p.y) s (d / n.toFloat) .linear

def shift (m : Mobj) (dx dy : Float) (arc := 0.0) : Anim := each m fun p t0 d e => do
  let .num x ← getProp p.id "x" | pure ()
  let .num y ← getProp p.id "y" | pure ()
  moveObj p.id ⟨x + dx, y + dy⟩ t0 d e arc

def moveTo (m : Mobj) (x y : Float) (arc := 0.0) : Anim := ⟨fun t0 d e => do
  let (ax, ay) ← m.pos
  (shift m (x - ax) (y - ay) arc).run t0 d e⟩

/-- Carry `m`'s anchor along `path` (in scene coordinates). -/
def moveAlong (m : Mobj) (path : Path) : Anim := ⟨fun t0 d e => do
  let (ax, ay) ← m.pos
  let n := max 8 (4 * path.segs.size)
  for i in [0:n] do
    let q := path.pointAt (e.eval ((i + 1).toFloat / n.toFloat))
    let s := t0 + d * i.toFloat / n.toFloat
    for p in m.parts do
      let .num x ← getProp p.id "x" | pure ()
      let .num y ← getProp p.id "y" | pure ()
      animate p.id "x" (.num (x - ax + q.x)) s (d / n.toFloat) .linear
      animate p.id "y" (.num (y - ay + q.y)) s (d / n.toFloat) .linear⟩

def recolor (m : Mobj) (c : String) (prop := "fill") : Anim :=
  each m fun p t0 d e => animate p.id prop (.color c) t0 d e

def fade (m : Mobj) (o : Float) : Anim :=
  each m fun p t0 d e => animate p.id "opacity" (.num o) t0 d e

def scaleTo (m : Mobj) (s : Float) : Anim :=
  each m fun p t0 d e => animate p.id "scale" (.num s) t0 d e

/-- Pulse: grow and come back, tinted for the duration. -/
def indicate (m : Mobj) (color := "#4285f4") (s := 1.2) : Anim := each m fun p t0 d _ => do
  let f ← getProp p.id "fill"
  animate p.id "scale" (.num s) t0 d .thereAndBack
  setProp p.id "scale" (.num 1)
  animate p.id "fill" (.color color) t0 (d / 2) .smooth
  animate p.id "fill" f (t0 + d / 2) (d / 2) .smooth

/-- A drawn shape as a path relative to its object, if it has one (text does not). -/
def pathOf (id : String) : SceneM (Option Path) := do
  match ← shapeOf id with
  | .curve closed _ =>
    let .pts xs ← getProp id "pts" | return none
    return some (Path.ofFlat xs closed)
  | .rect w h r => return some (Path.rect ⟨0, 0⟩ w h r)
  | .circle r => return some (Path.circle ⟨0, 0⟩ r)
  | .line ax ay bx by_ _ => return some (Path.line ⟨ax, ay⟩ ⟨bx, by_⟩)
  | _ => return none

private def styleProps : List String := ["fill", "stroke", "strokeWidth", "scale", "rotation"]

/-- Morph the shape of object `p` into that of `q` (both have paths). A curve morphs itself;
anything else hands over at `t0` to a curve drawn exactly like it. -/
private def morphObj (p q : String) (pp qp : Path) (t0 d : Float) (e : Ease) (arc : Float) :
    SceneM Unit := do
  let (pa, qa) := Path.align pp qp
  let arrow := match ← shapeOf q with
    | .curve _ a | .line _ _ _ _ a => a
    | _ => false
  let mover ← match ← shapeOf p with
    | .curve .. =>
      animate p "pts" (.pts (pa.flat ⟨0, 0⟩)) t0 0 .linear
      pure p
    | _ =>
      let mut props : List (String × Val) := [("pts", .pts (pa.flat ⟨0, 0⟩)), ("opacity", .num 0)]
      for k in ["x", "y", "draw"] ++ styleProps do props := props ++ [(k, ← getProp p k)]
      let id ← mkObj (.curve (pp.closed && qp.closed) arrow) props "m"
      animate id "opacity" (← getProp p "opacity") t0 0 .linear
      animate p "opacity" (.num 0) t0 0 .linear
      pure id
  animate mover "pts" (.pts (qa.flat ⟨0, 0⟩)) t0 d e
  let .num qx ← getProp q "x" | pure ()
  let .num qy ← getProp q "y" | pure ()
  moveObj mover ⟨qx, qy⟩ t0 d e arc
  for prop in styleProps do
    let v ← getProp q prop
    if (← getProp mover prop) != v then animate mover prop v t0 d e
  animate mover "opacity" (.num 0) (t0 + d) 0 .linear
  animate p "opacity" (.num 0) (t0 + d) 0 .linear

/-- Morph `a` into `b` (which must not be showing yet). Parts with the same key fly to their
new places (along an arc if `arc` is not 0) and take the new colour; when their shapes differ
and both are drawn shapes (curves, rectangles, circles, lines) the outline morphs too. The rest
of `a` fades out and the rest of `b` fades in. At the end `a` is hidden and `b` remains. -/
def transform (a b : Mobj) (arc := 0.0) : Anim := ⟨fun t0 d e => do
  -- `p` takes `q`'s place and style, then hands over to it.
  let follow (p q : String) : SceneM Unit := do
    let .num qx ← getProp q "x" | pure ()
    let .num qy ← getProp q "y" | pure ()
    moveObj p ⟨qx, qy⟩ t0 d e arc
    for prop in styleProps do
      let v ← getProp q prop
      if (← getProp p prop) != v then animate p prop v t0 d e
    animate p "opacity" (.num 0) (t0 + d) 0 .linear
  let mut used : Array Bool := a.parts.map fun _ => false
  let mut fresh : Array Part := #[]
  for q in b.parts do
    match (a.parts.zip used).findIdx? (fun (p, u) => !u && p.key == q.key) with
    | some i =>
      used := used.set! i true
      let p := a.parts[i]!
      let sp ← shapeOf p.id
      let sq ← shapeOf q.id
      let curve := (sp matches .curve ..) || (sq matches .curve ..)
      match ← pathOf p.id, ← pathOf q.id with
      | some pp, some qp =>
        if curve || sp != sq then morphObj p.id q.id pp qp t0 d e arc
        else follow p.id q.id
      | _, _ => follow p.id q.id
      animate q.id "opacity" (.num 1) (t0 + d) 0 .linear
    | none => fresh := fresh.push q
  for (p, u) in a.parts.zip used do
    unless u do animate p.id "opacity" (.num 0) t0 (d * 0.6) e
  for q in fresh do
    animate q.id "opacity" (.num 1) (t0 + d * 0.4) (d * 0.6) e⟩

/-- Key every part by its position, so `transform` pairs parts in order whatever they are. -/
def Mobj.indexed (m : Mobj) : Mobj :=
  { m with parts := m.parts.mapIdx fun i p => { p with key := s!"#{i}" } }

/-- manim's `Transform`: morph `a` into `b` part by part, in order. -/
def morph (a b : Mobj) (arc := 0.0) : Anim := transform a.indexed b.indexed arc

/-- Several anims as one (for `playLagged` over groups of moves). -/
def together (as : List Anim) : Anim := ⟨fun t0 d e => as.forM (·.run t0 d e)⟩

/-! ## Fitting to the voice-over

`useNarration (narration% "scene")` gives the scene its recorded voice-over, beat by beat. A beat
can then be authored to what was said and how long it took: `play … (till := "word")` runs until
the word is said, `play … (after := "word")` starts on it, `spread` shares the time out, and
`speech` is how long the beat's narration lasts. Using any of them marks the beat fitted
(`Beat.fit`), so it can be played with its voice from the beat's start for as long as the longer of
the two. Without a recording each falls back to its `dur`, and the beat is not fitted. -/

/-- How words are matched: lowercase, letters and digits only, without an ending -ing, -ed,
-es, -s or -e (keeping at least three letters). -/
def stem (w : String) : String := Id.run do
  let cs := w.toList.filter Char.isAlphanum |>.map Char.toLower
  for e in ["ing", "ed", "es", "s", "e"] do
    if cs.length ≥ e.length + 3 && cs.drop (cs.length - e.length) == e.toList then
      return String.ofList (cs.take (cs.length - e.length))
  return String.ofList cs

/-- The scene's voice-over: `useNarration (narration% "scene-id")`, before its beats. -/
def useNarration (n : Array BeatNarration) : SceneM Unit := modify fun s => { s with narration := n }

/-- What was said during the current beat, if the voice-over has it. -/
def heard : SceneM (Option BeatNarration) := do
  let s ← get
  let some b := s.beats.back? | return none
  return s.narration.find? (·.id == b.id)

/-- Mark the current beat as authored to its narration (the helpers below do it themselves).
Without a recorded narration it does nothing. -/
def fit : SceneM Unit := do
  let some n ← heard | return
  modify fun s => { s with beats := s.beats.modify (s.beats.size - 1) fun b => { b with fit := some (n.hash, n.speech) } }

/-- How long the current beat's narration lasts (0 without one). -/
def speech : SceneM Float := do
  let some n ← heard | return 0
  fit
  return n.speech

/-- When `word` (a word or a phrase, matched as cues are) is said in this beat, at or after
`after` (beat-local seconds). -/
def saidAt (word : String) (after : Float := 0) : SceneM (Option Float) := do
  let some n ← heard | return none
  let want := (word.splitOn " ").map stem |>.filter (· ≠ "")
  if want.isEmpty then return none
  let ws := n.words
  for i in [0:ws.size] do
    if ws[i]!.t0 + 0.05 < after || i + want.length > ws.size then continue
    if want.zipIdx.all fun (s, k) => stem ws[i + k]!.w == s then
      fit
      return some ws[i]!.t0
  return none

/-- Move the clock on to when `word` is said, if the narration says it later in this beat. -/
def waitFor (word : String) : SceneM Unit := do
  let t := (← get).t
  if let some w ← saidAt word t then
    if w > t then modify fun s => { s with t := w }

/-- How long from now until `till` is said, less `extra`; `dur` when it is not said later in the beat. -/
private def durTill (dur : Float) (till : String) (extra : Float := 0) : SceneM Float := do
  if till.isEmpty then return dur
  let t := (← get).t
  match ← saidAt till t with
  | some w => return if w - t - extra > 0.05 then w - t - extra else dur
  | none => return dur

/-- Land this moment on a spoken word: once the voice-over is recorded, the scene is retimed so
that the animation reaches this point of the beat as `word` (a word or a phrase, matched ignoring
case, punctuation and endings like -ing) is said, holding before it if the word comes late and
speeding up to it if it comes early. Pick a word the narration says once, near this beat. -/
def cue (word : String) : SceneM Unit := modify fun s =>
  { s with beats := s.beats.modify (s.beats.size - 1) fun b => { b with cues := b.cues.push (s.t, word) } }

/-- Partway from `a` to `b` (colours switch halfway). -/
private def Val.lerp : Val → Val → Float → Val
  | .num a, .num b, u => .num (a + (b - a) * u)
  | .pts a, .pts b, u =>
    if a.size == b.size then .pts (a.zipWith (fun x y => x + (y - x) * u) b) else if u < 0.5 then .pts a else .pts b
  | a, b, u => if u < 0.5 then a else b

/-- Make beat-local time `h` a rest pose for the keys emitted since `k0`, so a hold there shows a
settled picture: whatever is appearing (drawn, written, faded in) has appeared by `h`, whatever is
going stays until `h`, and whatever moves eases to a stop at `h` and off again. The export then
lists `h` as a rest point, where the schedule puts the hold. -/
def restPose (k0 : Nat) (h : Float) : SceneM Unit := modify fun s => Id.run do
  let b := s.beats.size - 1
  let mut keys := s.keys
  let mut extra := #[]
  for i in [k0:keys.size] do
    let k := keys[i]!
    if k.beat != b || !(k.t0 + 0.02 < h && h < k.t1 - 0.02) || k.ease == .thereAndBack then continue
    let grows := match k.from, k.to with
      | .num a, .num c => if c > a then some true else if c < a then some false else none
      | _, _ => none
    if (k.prop == "opacity" || k.prop == "draw") && grows.isSome then
      keys := keys.set! i (if grows == some true then { k with t1 := h } else { k with t0 := h })
    else
      let mid := Val.lerp k.from k.to (k.ease.eval ((h - k.t0) / (k.t1 - k.t0)))
      keys := keys.set! i { k with t1 := h, to := mid, ease := .smooth }
      extra := extra.push { k with t0 := h, «from» := mid, ease := .smooth }
  return { s with keys := keys ++ extra }

/-- The rest poses wanted inside `(t0, t1)`: where the recording held this beat, and when `rest`
is said. -/
private def restsIn (t0 t1 : Float) (rest : String) : SceneM (Array Float) := do
  let inside (h : Float) := t0 + 0.05 < h && h < t1 - 0.05
  let mut hs := (((← heard).map (·.holds)).getD #[]).filter inside
  unless rest.isEmpty do
    if let some w ← saidAt rest t0 then
      if inside w then hs := hs.push w
  return hs

/-- Run anims over one window, then move the clock past it. With `cue`, the window starts on that
spoken word (see `cue`). Fitted to the voice-over: `after` starts it when that word is said, and
`till` makes it last until that word is said (else `dur`). Where the recording held the picture
inside the window, and when `rest` is said, the motion settles into a rest pose (`restPose`). -/
def play (as : List Anim) (dur := 1.0) (ease := Ease.smooth) (cue : String := "") (till : String := "")
    (after : String := "") (rest : String := "") : SceneM Unit := do
  unless after.isEmpty do waitFor after
  unless cue.isEmpty do Motion.cue cue
  let t := (← get).t
  let dur ← durTill dur till
  let k0 := (← get).keys.size
  for a in as do a.run t dur ease
  for h in ← restsIn t (t + dur) rest do restPose k0 h
  modify fun s => { s with t := t + dur }

/-- Start each anim `lag` after the previous one; with `cue`, the first starts on that word. `after`
and `till` as for `play` (with `till`, the last one ends on the word). -/
def playLagged (as : List Anim) (dur := 1.0) (lag := 0.15) (ease := Ease.smooth) (cue : String := "")
    (till : String := "") (after : String := "") (rest : String := "") : SceneM Unit := do
  unless after.isEmpty do waitFor after
  unless cue.isEmpty do Motion.cue cue
  let t := (← get).t
  let dur ← durTill dur till ((as.length.toFloat - 1) * lag)
  let k0 := (← get).keys.size
  let mut i := 0.0
  for a in as do
    a.run (t + i * lag) dur ease
    i := i + 1
  for h in ← restsIn t (t + dur + (i - 1) * lag) rest do restPose k0 h
  modify fun s => { s with t := t + dur + (i - 1) * lag }

def wait (dur : Float := 1.0) : SceneM Unit := modify fun s => { s with t := s.t + dur }

/-- Play `steps` one after another, sharing the time from now until `till` is said (without it,
until the beat's narration ends) equally between them; `dur` each when there is no such time. -/
def spread (steps : List (List Anim)) (dur := 1.0) (till : String := "") (ease := Ease.smooth) : SceneM Unit := do
  if steps.isEmpty then return
  let t := (← get).t
  let n := steps.length.toFloat
  let stop ← if till.isEmpty then (do let sp ← speech; pure (if sp > 0 then some sp else none)) else saidAt till t
  let each := match stop with
    | some w => if w - t > 0.05 * n then (w - t) / n else dur
    | none => dur
  for st in steps do play st each ease

/-- What the speaker means to say during the current beat. -/
def say (line : String) : SceneM Unit := modify fun s =>
  { s with beats := s.beats.modify (s.beats.size - 1) fun b => { b with script := b.script.push line } }

private def closeBeat : SceneM Unit := modify fun s =>
  { s with beats := s.beats.modify (s.beats.size - 1) fun b => { b with dur := max b.dur s.t } }

/-- A named beat. Narration can hold the scene at the end of a beat; the player refers
to beats by `id`, so they survive edits to the scene. -/
def beat (id : String) (body : SceneM α) (tactic : Option String := none) : SceneM α := do
  closeBeat
  modify fun s => { s with beats := s.beats.push { id, tactic }, t := 0 }
  let r ← body
  closeBeat
  return r

/-! ## Lean code as a formula of matchable tokens -/

private def isWord (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || (c.val ≥ 0x370 && !"→←↔∀∃λ×∘∧∨¬≠≤≥∈∉⊆∪∩·⟨⟩".contains c)

private def isBracket (c : Char) : Bool := "()[]{}⟨⟩,".contains c

/-- Split Lean code into tokens with their column: words, brackets, and runs of other symbols. -/
def tokenize (s : String) : Array (String × Nat) := Id.run do
  let cs := s.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == ' ' then i := i + 1; continue
    let start := i
    if isWord c then
      while i < cs.size && isWord cs[i]! do i := i + 1
    else if isBracket c then i := i + 1
    else
      while i < cs.size && cs[i]! != ' ' && !isWord cs[i]! && !isBracket cs[i]! do i := i + 1
    out := out.push (String.ofList (cs.extract start i).toList, start)
  return out

/-- Lean code laid out in Roboto Mono, one object per token, centred at `(x, y)`. A token's
matching key is its text and occurrence (`xs#1` is the second `xs`), so transforming between two
lines of code moves the shared names. `colors` tints tokens by text. -/
def code (s : String) (x y : Float) (size := 0.45) (colors : List (String × String) := [])
    (base := "#000000") (pre := "") : SceneM Mobj := do
  let cw := size * Font.mono.advance
  let n := s.length.toFloat
  let left := x - n * cw / 2
  let mut seen : Std.HashMap String Nat := {}
  let mut parts := #[]
  for (tok, col) in tokenize s do
    let k := seen.getD tok 0
    seen := seen.insert tok (k + 1)
    let tx := left + (col.toFloat + tok.length.toFloat / 2) * cw
    let c := colors.lookup tok |>.getD base
    let m ← single (.text tok size .mono) tx y [("fill", .color c)] s!"{pre}{tok}#{k}"
    parts := parts.push { m.parts[0]! with dx := tx - x }
  return { parts, x, y, hw := n * cw / 2, hh := size * 0.6 }

/-! ## Running a scene -/

def Scene.run (id title : String) (body : SceneM Unit) (background := "#ffffff") : Timeline :=
  let ((), s) := (do body; closeBeat).run {}
  -- Drop the implicit opening beat when nothing happened in it.
  let empty := (s.beats[0]?.map (·.dur == 0)).getD false && s.keys.all (·.beat != 0)
  if empty then
    { id, title, background, objs := s.objs, beats := s.beats.extract 1,
      keys := s.keys.map fun k => { k with beat := k.beat - 1 }, errors := s.errors }
  else { id, title, background, objs := s.objs, beats := s.beats, keys := s.keys, errors := s.errors }

end Motion
