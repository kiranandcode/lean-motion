import Motion.Anim
import Motion.Proof

/-! # Timeline JSON (`razzle-motion/1`, read by `player/`) -/

namespace Motion
open Lean (Json toJson)

/-- Every default property, plus the shape's own (a curve's `pts`). -/
private def propsJson (p : Props) : Json :=
  Json.mkObj <| defaultProps.map (fun (k, d) => (k, (p.getD k d).json)) ++
    (p.toList.filter (fun (k, _) => (defaultProps.lookup k).isNone)).map fun (k, v) => (k, v.json)

/-- Rest points of beat `i`: moments when nothing is mid-move. Every end of a motion (so every
`play` boundary), the beat's start and its end qualify unless some other motion runs across them.
A hold the narration needs is placed at one of these, so the picture never freezes mid-move -/
def rests (tl : Timeline) (i : Nat) (dur : Float) : Array Float := Id.run do
  let spans := (tl.keys.filter (fun k => k.beat == i && k.t1 - k.t0 > 1e-6)).map (fun k => (k.t0, k.t1))
  let still (t : Float) := spans.all fun (a, b) => !(a < t - 1e-4 && b > t + 1e-4)
  let cands := (#[0.0, dur] ++ spans.map (·.2)).qsort (· < ·)
  let mut out : Array Float := #[]
  for t in cands do
    if t ≤ dur + 1e-6 && still t && (out.back?.map (fun r => decide (t - r > 1e-3))).getD true then out := out.push t
  return out

def Timeline.json (tl : Timeline) : Json := Json.mkObj [
  ("format", "razzle-motion/1"),
  ("id", tl.id), ("title", tl.title), ("background", tl.background),
  ("frame", Json.mkObj [("w", toJson frameW), ("h", toJson frameH)]),
  ("objects", Json.arr <| tl.objs.map fun o => Json.mkObj
    [("id", o.id), ("z", o.z), ("shape", o.shape.json), ("init", propsJson o.init)]),
  ("beats", Json.arr <| tl.beats.mapIdx fun i b => Json.mkObj <|
    [("id", b.id), ("dur", toJson b.dur), ("script", toJson b.script),
     ("rests", toJson (rests tl i b.dur))] ++
    (b.tactic.map fun t => [("tactic", toJson t)]).getD [] ++
    (b.fit.map fun (h, sp) => [("fit", Json.mkObj [("hash", toJson h), ("speech", toJson sp)])]).getD [] ++
    (if b.cues.isEmpty then [] else [("cues", Json.arr <| b.cues.map fun (t, w) =>
      Json.mkObj [("t", toJson t), ("word", toJson w)])])),
  ("keys", Json.arr <| tl.keys.map fun k => Json.mkObj
    [("target", k.target), ("prop", k.prop), ("beat", k.beat), ("t0", toJson k.t0),
     ("t1", toJson k.t1), ("from", k.from.json), ("to", k.to.json), ("ease", k.ease.name)])]

/-- Write `<MOTION_OUT or out>/<id>.json`. Scene files end with `#eval «export» scene`;
`covers` (a theorem's `proof_steps%`) makes it an error to leave a step without its beat, and
`proof` (`proof_source%`) adds the theorem's source for the player's proof panel. -/
def «export» (tl : Timeline) (covers : List ProofStep := []) (proof : Option ProofSource := none) :
    IO Unit := do
  unless tl.errors.isEmpty do
    throw <| IO.userError <| s!"{tl.id}: the pictures disagree with the proof:\n" ++
      "\n".intercalate (tl.errors.toList.map ("  " ++ ·))
  let missing := covers.filter fun st => !tl.beats.any (·.id == st.id)
  unless missing.isEmpty do
    throw <| IO.userError s!"{tl.id}: no beat for proof steps {missing.map (·.id)}; every `explain`ed step needs one (explainBeat)"
  let dir := (← IO.getEnv "MOTION_OUT").getD "out"
  IO.FS.createDirAll dir
  let file := s!"{dir}/{tl.id}.json"
  -- With `proof`, the theorem's source and where each step is in it, for the player's proof panel.
  let j := match proof, tl.json with
    | some p, .obj kvs => Json.obj (kvs.insert "proof" (Json.mkObj [
        ("source", p.text), ("firstLine", p.firstLine),
        ("steps", Json.arr (covers.toArray.map fun (st : ProofStep) => Json.mkObj
          [("id", st.id), ("tactic", st.tactic), ("line", st.line), ("endLine", st.endLine)]))]))
    | _, j => j
  IO.FS.writeFile file j.compress
  IO.println s!"motion: wrote {file} ({tl.beats.size} beats, {tl.objs.size} objects, {tl.keys.size} keys)"

end Motion
