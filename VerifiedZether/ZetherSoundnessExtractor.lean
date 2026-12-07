import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

/-!
# Zether soundness extractor

Additive model of a Zether-style ciphertext and of a confidential transfer.

`enc G Y v r = (v + r * Y, r * G)`. With randomness `r = 0` the second
component vanishes, so a decoy (`v = 0`) is the pair `(0, 0)` and a nonzero
active amount is `(v, 0)`. A public observer can tell the slots apart.

A transfer that skips the range proof `0 ≤ v ≤ b_sender` can use a negative
amount. The sender's balance then increases and the receiver's balance
decreases. With the range hypotheses, both updated balances stay nonnegative.
Any integer delta vector that sums to zero leaves the ring's total supply
unchanged.
-/

namespace VerifiedZether.ZetherSoundnessExtractor

/-- Additive stand-in for an ElGamal ciphertext of amount `v` under key `Y`. -/
def enc (G Y v r : ℤ) : ℤ × ℤ :=
  (v + r * Y, r * G)

/-- Zero randomness publishes the plaintext in the first component.

A decoy slot (`v = 0`) encrypts to `(0, 0)`. An active slot with `v ≠ 0`
encrypts to `(v, 0)`, which differs from `(0, 0)`. -/
theorem zero_randomness_exposes_decoy_slot (Y : ℤ) {v : ℤ} (hv : v ≠ 0) :
    enc 1 Y 0 0 = (0, 0) ∧
      enc 1 Y v 0 = (v, 0) ∧
        (v, 0) ≠ ((0, 0) : ℤ × ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [enc]
  · simp [enc]
  · intro h
    exact hv (congrArg Prod.fst h)

/-- A negative amount, with no `0 ≤ v` proof, credits the sender and debits
the receiver. -/
theorem negative_transfer_steals_from_receiver (b_sender b_receiver : ℤ) :
    let v : ℤ := -50
    v < 0 ∧
      b_sender - v = b_sender + 50 ∧
        b_sender - v > b_sender ∧
          b_receiver + v = b_receiver - 50 ∧
            b_receiver + v < b_receiver := by
  simp only
  omega

/-- A range-checked transfer keeps both balances nonnegative. -/
theorem range_checked_transfer_preserves_nonneg_balances
    {b_s b_r v : ℤ}
    (hbs : 0 ≤ b_s) (hbr : 0 ≤ b_r) (hv : 0 ≤ v) (hcap : v ≤ b_s) :
    0 ≤ b_s - v ∧ 0 ≤ b_r + v := by
  have _ : 0 ≤ b_s := hbs
  omega

/-- A delta vector that sums to zero does not change the sum of balances. -/
theorem global_ring_supply_preserved {n : ℕ}
    (bal deltaVec : Fin n → ℤ)
    (h : Finset.univ.sum deltaVec = 0) :
    Finset.univ.sum (fun i => bal i + deltaVec i) = Finset.univ.sum bal := by
  rw [Finset.sum_add_distrib, h, add_zero]

end VerifiedZether.ZetherSoundnessExtractor
