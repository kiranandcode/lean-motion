# lean-motion

Explainer animations in the style of [manim](https://github.com/3b1b/manim), written in Lean 4.

![Reversing a concatenation](docs/rev-append.gif)

A scene is a Lean program. It can read the goals of a real proof, draw the values in them, and
refuse to build if the pictures disagree with the proof. Lean makes every layout and timing
decision and writes a timeline of keyframes; a small browser player draws it.

## Run it

You need [Lean](https://lean-lang.org/install/) (via elan) and Node 22.18 or later. There are no
packages to install.

```
node player/serve.ts            # builds the scenes, then serves http://localhost:5180
```

Save a scene and the player rebuilds and reloads it, keeping your place. Space plays and pauses;
the arrow keys step between beats.

To make a video you also need ffmpeg and Chrome. With the player running:

```
node player/render-video.ts rev-append rev.mp4
node player/render-video.ts rev-append rev.gif --fps 12 --width 800
node player/render-video.ts rev-append still.png --at 4.5
```

## Write a scene

Put this in `Scenes/Hello.lean`:

```lean
import Motion
open Motion

def hello : Timeline := Scene.run "hello" "Hello" do
  beat "intro" do
    say "A square becomes a circle."
    let s ← curve (Path.rect ⟨0, 0⟩ 2 2) "#0097a7"
    let c ← curve (Path.circle ⟨0, 0⟩ 1.2) "#e69138"
    let l ← text "a circle" 0 0 0.4
    let l ← nextTo l c Dir.down
    play [create s]
    play [transform s c, write l]
    wait 0.5

#eval «export» hello
```

Units are manim's: the frame is 128/9 × 8, with the origin at the centre and y pointing up.

- **Objects:** `text`, `code`, `rect`, `circle`, `arrow`, `curve`, `labelled`, grouped with
  `Mobj.group`. `code` lays Lean out one token at a time, so transforming one goal into the next
  moves the names they share.
- **Animations:** `create`, `write`, `fadeIn`, `fadeOut`, `shift`, `moveTo`, `moveAlong`,
  `transform`, `indicate`, `recolor`, `scaleTo`. Run them with `play`, `playLagged` and `wait`.
- **Layout:** `nextTo`, `alignTo`, `arrange`, `arrangeGrid`, `toEdge`, `surround`, `brace`,
  `braceLabel`, `arrowBetween`. `moveNextTo` and `rearrange` animate the same moves.
- **Beats:** `beat` names a stretch of the scene, and `say` gives its script, shown as captions.

## Tie a scene to a proof

Wrap a tactic in `explain` to name it:

```lean
theorem rev_append (xs ys : List α) : rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => explain "base" simp [rev]
  | cons x xs ih =>
    explain "unfold" simp only [List.cons_append, rev]
    explain "ih" rw [ih]
    explain "assoc" rw [List.append_assoc]
```

The scene can then use:

- `step% rev_append "ih"`: that step's tactic, hypotheses, and goals before and after. It is a
  build error if the proof has no such step.
- `picture% rev_append "ih" (x := 1) (xs := [2, 3]) (ys := [4, 5])`: both sides of the goal,
  evaluated at those values, split into their `++` or `+` pieces. Add `after` for the goal the
  tactic leaves.
- `pictureIs`: checks what you drew against those values, and fails the build if they differ.
- `#eval «export» scene (covers := proof_steps% rev_append)`: fails if a named step has no beat.

Pass `(proof := proof_source% rev_append)` as well to show the proof beside the scene, with the
current step lit.

## Fit a scene to a voice-over

`useNarration (narration% "scene")` reads a word-timed transcript, and `play … (till := "word")`
or `(after := "word")` times an animation to it. This repo does not record or transcribe audio, or
add it to the video; the file format is in `Motion/Narration.lean`.

## Examples

| Scene | |
|---|---|
| `Scenes/RevAppend.lean` | Why reversing a concatenation swaps the halves |
| `Scenes/OddSquares.lean` | Why the first n odd numbers add up to n², in pictures only |
| `Scenes/ResourceAlgebra.lean` | From `swap` in C to unital resource algebras |

## Licence

MIT. The fonts in `player/fonts` are under the SIL Open Font License, included beside them.
