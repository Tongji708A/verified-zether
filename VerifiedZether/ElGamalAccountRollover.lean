import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
# Twisted ElGamal account rollover

Zether (Bünz, Agrawal, Zamani, Boneh, Financial Cryptography 2020) stores each
account balance as a twisted ElGamal ciphertext. Over a commutative ring the
encryption map

`enc G Y b r = (b * G + r * Y, r * G)`

is a ring homomorphism in the balance and the ephemeral randomness, and
decryption `C.1 - sk * C.2` recovers the encoded balance whenever the public
key is `Y = sk * G`.
-/

namespace VerifiedZether.ElGamalAccountRollover

/-- A twisted ElGamal ciphertext `(C, D)`. -/
abbrev Cipher (R : Type*) := R × R

/-- Encrypt encoded balance `b` under public key `Y` with ephemeral `r`. -/
def enc {R : Type*} [CommRing R] (G Y b r : R) : Cipher R :=
  (b * G + r * Y, r * G)

/-- Decrypt with secret key `sk`, returning an element of the ring (an encoded balance). -/
def decrypt {R : Type*} [CommRing R] (sk : R) (c : Cipher R) : R :=
  c.1 - sk * c.2

/-- Decryption cancels the ephemeral term and returns the encoded balance `b * G`. -/
theorem decrypt_recovers_encoded_balance {R : Type*} [CommRing R]
    (G Y sk b r : R) (hY : Y = sk * G) :
    (enc G Y b r).1 - sk * (enc G Y b r).2 = b * G := by
  simp only [enc, hY]
  ring

/-- Componentwise addition of ciphertexts adds balances and randomness. -/
theorem homomorphic_credit_add {R : Type*} [CommRing R] (G Y b1 r1 b2 r2 : R) :
    (enc G Y b1 r1).1 + (enc G Y b2 r2).1
      = (enc G Y (b1 + b2) (r1 + r2)).1 ∧
    (enc G Y b1 r1).2 + (enc G Y b2 r2).2
      = (enc G Y (b1 + b2) (r1 + r2)).2 := by
  constructor <;> simp only [enc] <;> ring

/-- Componentwise subtraction of ciphertexts subtracts balances and randomness. -/
theorem homomorphic_debit_sub {R : Type*} [CommRing R] (G Y b1 r1 b2 r2 : R) :
    (enc G Y b1 r1).1 - (enc G Y b2 r2).1
      = (enc G Y (b1 - b2) (r1 - r2)).1 ∧
    (enc G Y b1 r1).2 - (enc G Y b2 r2).2
      = (enc G Y (b1 - b2) (r1 - r2)).2 := by
  constructor <;> simp only [enc] <;> ring

/-- Adding an encryption of zero rerandomizes `r` to `r + r_fresh` and leaves `b * G`. -/
theorem rerandomize_zero_preserves_balance {R : Type*} [CommRing R]
    (G Y sk b r r_fresh : R) (hY : Y = sk * G) :
    ((enc G Y b r).1 + (enc G Y 0 r_fresh).1,
      (enc G Y b r).2 + (enc G Y 0 r_fresh).2)
      = enc G Y b (r + r_fresh) ∧
    decrypt sk (enc G Y b (r + r_fresh)) = b * G ∧
    decrypt sk (enc G Y b r) = b * G := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [enc]
    apply Prod.ext
    · ring
    · ring
  · simp only [decrypt, enc, hY]
    ring
  · simp only [decrypt, enc, hY]
    ring

/-- A same-randomness transfer debits the sender and credits the receiver by `v`.

The pending left-hand terms are `-v * G + r * Ys` and `v * G + r * Yr`.
After decryption the encoded balances are `(bs - v) * G` and `(br + v) * G`,
and the scalar balances sum to the original total `bs + br`.
-/
theorem same_randomness_multi_recipient_sharing {R : Type*} [CommRing R]
    (G Ys Yr sks skr bs br v r : R) (hYs : Ys = sks * G) (hYr : Yr = skr * G) :
    (enc G Ys (bs - v) r).1 = (enc G Ys bs 0).1 + (-v * G + r * Ys) ∧
    (enc G Yr (br + v) r).1 = (enc G Yr br 0).1 + (v * G + r * Yr) ∧
    decrypt sks (enc G Ys (bs - v) r) = (bs - v) * G ∧
    decrypt skr (enc G Yr (br + v) r) = (br + v) * G ∧
    (bs - v) + (br + v) = bs + br ∧
    decrypt sks (enc G Ys (bs - v) r) + decrypt skr (enc G Yr (br + v) r)
      = (bs + br) * G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [enc]
    ring
  · simp only [enc]
    ring
  · simp only [decrypt, enc, hYs]
    ring
  · simp only [decrypt, enc, hYr]
    ring
  · ring
  · simp only [decrypt, enc, hYs, hYr]
    ring

end VerifiedZether.ElGamalAccountRollover
