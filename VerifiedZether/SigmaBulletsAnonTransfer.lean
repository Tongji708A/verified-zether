import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic

/-!
# Sigma-Bullets anonymous transfer balance vector

Zether anonymous transfers (Bünz, Agrawal, Zamani, Boneh) move an integer
amount `v` from account `pi` to account `rho` inside a ring of `n` accounts.
The cleartext balance change is the vector

`deltaVec i = (v if i = rho else 0) - (v if i = pi else 0)`.

The vector sums to zero, so the transfer conserves the total balance.
-/

namespace VerifiedZether.SigmaBulletsAnonTransfer

/-- Cleartext balance delta of an anonymous transfer of `v` from `pi` to `rho`. -/
def deltaVec (n : ℕ) (pi rho : Fin n) (v : ℤ) (i : Fin n) : ℤ :=
  (if i = rho then v else 0) - (if i = pi then v else 0)

/-- The transfer conserves the sum of balances over the account ring. -/
theorem deltaVec_sum_zero (n : ℕ) (pi rho : Fin n) (v : ℤ) :
    Finset.univ.sum (deltaVec n pi rho v) = 0 := by
  unfold deltaVec
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

/-- The sender is debited `v` when the transfer is not a self-transfer. -/
theorem deltaVec_at_sender {n : ℕ} {pi rho : Fin n} {v : ℤ} (h : pi ≠ rho) :
    deltaVec n pi rho v pi = -v := by
  unfold deltaVec
  rw [if_neg h, if_pos rfl]
  omega

/-- The receiver is credited `v` when the transfer is not a self-transfer. -/
theorem deltaVec_at_receiver {n : ℕ} {pi rho : Fin n} {v : ℤ} (h : pi ≠ rho) :
    deltaVec n pi rho v rho = v := by
  unfold deltaVec
  rw [if_pos rfl, if_neg h.symm]
  omega

/-- Every account other than the sender and the receiver is unchanged. -/
theorem deltaVec_at_decoy {n : ℕ} {pi rho : Fin n} {v : ℤ} {i : Fin n}
    (h : i ≠ pi ∧ i ≠ rho) :
    deltaVec n pi rho v i = 0 := by
  unfold deltaVec
  rw [if_neg h.2, if_neg h.1]
  omega

/-- A self-transfer (`pi = rho`) changes no account. -/
theorem self_transfer_net_zero {n : ℕ} {pi : Fin n} {v : ℤ} :
    ∀ i : Fin n, deltaVec n pi pi v i = 0 := by
  intro i
  unfold deltaVec
  split_ifs <;> omega

end VerifiedZether.SigmaBulletsAnonTransfer
