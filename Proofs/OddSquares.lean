import Motion.Proof
open Motion

/-! The first `n` odd numbers add up to `n * n`. Lives apart from its scene
(`Scenes/OddSquares.lean`), which takes its steps with `proof_steps%`. -/

namespace OddSquares

/-- `1 + 3 + ⋯ + (2n - 1)`. -/
def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem oddSum_eq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => explain "base" rfl
  | succ n ih =>
    explain "peel" rw [oddSum]
    explain "ih" rw [ih]
    explain "split" rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    explain "close" omega

end OddSquares
