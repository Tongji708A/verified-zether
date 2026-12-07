import Mathlib.Tactic.Ring

/-!
# Zether front-running pending queue

Zether keeps each account in two balance slots. `current` is the spendable
balance locked for the epoch, and `pending` collects incoming credits. A
same-epoch credit only touches `pending`, so a proof about `current` stays
valid. At epoch rollover the pending slot is folded into `current` and cleared.
-/

namespace VerifiedZether.FrontRunningPendingQueue

/-- Two-slot Zether account: spendable balance, incoming credits, last rollover epoch. -/
structure ZetherAcc where
  current : ℤ
  pending : ℤ
  lastRollEpoch : ℤ

/-- Credit `v` into the pending slot. The spendable `current` balance is left alone. -/
def creditPending (acc : ZetherAcc) (v : ℤ) : ZetherAcc :=
  { acc with pending := acc.pending + v }

/-- Fold `pending` into `current`, clear the pending slot, and record epoch `e`. -/
def rollover (acc : ZetherAcc) (e : ℤ) : ZetherAcc where
  current := acc.current + acc.pending
  pending := 0
  lastRollEpoch := e

/-- An incoming transfer does not change the sender-visible `current` balance. -/
theorem creditPending_preserves_current (acc : ZetherAcc) (v : ℤ) :
    (creditPending acc v).current = acc.current := by
  simp [creditPending]

/-- Crediting `v` increases the sum of the two slots by exactly `v`. -/
theorem creditPending_increases_total_by_v (acc : ZetherAcc) (v : ℤ) :
    (creditPending acc v).current + (creditPending acc v).pending =
      acc.current + acc.pending + v := by
  simp only [creditPending]
  ring

/-- Rollover moves value between slots and preserves the total balance. -/
theorem rollover_conserves_total_balance (acc : ZetherAcc) (e : ℤ) :
    (rollover acc e).current + (rollover acc e).pending =
      acc.current + acc.pending := by
  simp only [rollover]
  ring

/-- After rollover the pending slot is empty. -/
theorem rollover_clears_pending (acc : ZetherAcc) (e : ℤ) :
    (rollover acc e).pending = 0 := by
  simp [rollover]

/-- A second rollover sees a cleared pending slot, so `current` stays the same. -/
theorem idempotent_double_rollover_balance (acc : ZetherAcc) (e₁ e₂ : ℤ) :
    (rollover (rollover acc e₁) e₂).current = (rollover acc e₁).current := by
  simp [rollover]

end VerifiedZether.FrontRunningPendingQueue
