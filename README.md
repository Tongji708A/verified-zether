# Verified Zether Confidential Smart-Contract Accounts & Epoch Rollovers in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zether/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zether/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Zether: Towards Privacy in a Smart Contract World* by Benedikt Bünz, Shashank Agrawal, Mahdi Zamani, and Dan Boneh (Financial Cryptography and Data Security — FC 2020, LNCS 12059, pp. 423–443 / [IACR ePrint 2019/191](https://eprint.iacr.org/2019/191)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Zether** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Homomorphic ElGamal Account Algebra (`ElGamalAccountRollover.lean`)**: Proves exact balance homomorphisms across credits, debits, and `sk`-decryption `C_L - sk · C_R = b · G`.
- **Epoch-Boundary Pending Rollover (`FrontRunningPendingQueue.lean`)**: Proves that buffering incoming credits in `pending` during epoch `e` leaves `current` invariant for concurrent outgoing proofs while conserving `current + pending` across rollovers!
- **Anonymous `n`-Account Ring Conservation (`SigmaBulletsAnonTransfer.lean`)**: Proves `∑_{i=0}^{n-1} Δb_i = 0` when `Δb_π = -v`, `Δb_ρ = +v`, and `Δb_j = 0` (`j ∉ {π, ρ}`).
- **Zero-Randomness Deanonymization & Overdraft Guards (`ZetherSoundnessExtractor.lean`)**: Exhibits immediate decoy deanonymization when blinding randomness `r = 0` (`C_R = 0` reveals `b = 0` publicly!) and overdraft inflation when `0 ≤ b_sender - v` or `0 ≤ v` range proofs are omitted!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Twisted ElGamal account ciphertext `(C_L, C_R) = (b · G + r · Y, r · G)` homomorphic addition and subtraction | `decrypt_recovers_encoded_balance`, `homomorphic_credit_add`, `homomorphic_debit_sub`, `rerandomize_zero_preserves_balance`, `same_randomness_multi_recipient_sharing` | [`ElGamalAccountRollover.lean`](VerifiedZether/ElGamalAccountRollover.lean) |
| Zether's two-bucket `(current, pending)` epoch rollover preventing incoming transfers from invalidating in-flight sender proofs | `creditPending_preserves_current`, `creditPending_increases_total_by_v`, `rollover_conserves_total_balance`, `rollover_clears_pending`, `idempotent_double_rollover_balance` | [`FrontRunningPendingQueue.lean`](VerifiedZether/FrontRunningPendingQueue.lean) |
| `1`-of-`n` anonymous ring transfer adding `+v` to receiver, `-v` to sender, and `+0` (rerandomized!) to `n - 2` decoys | `deltaVec_sum_zero`, `deltaVec_at_sender`, `deltaVec_at_receiver`, `deltaVec_at_decoy`, `self_transfer_net_zero` | [`SigmaBulletsAnonTransfer.lean`](VerifiedZether/SigmaBulletsAnonTransfer.lean) |
| Zero-randomness (`r = 0`) anonymity-set collapse & negative-transfer inflation counterexamples, plus global supply conservation | `zero_randomness_exposes_decoy_slot`, `negative_transfer_steals_from_receiver`, `range_checked_transfer_preserves_nonneg_balances`, `global_ring_supply_preserved` | [`ZetherSoundnessExtractor.lean`](VerifiedZether/ZetherSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Decoy Ring Deanonymization Under Zero Blinding Randomness (`r = 0`, [`ZetherSoundnessExtractor.lean`](VerifiedZether/ZetherSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In an `n`-account Zether ring transfer, if decoy ciphertexts `(0 · G + r · Y_i, r · G)` use `r = 0`, `(C_L, C_R) = (0, 0)` visibly distinguishes decoys from non-zero `(±v · G + r · Y, r · G)`!
   - **Our Solution**: We formalize this `r = 0` distinguisher and prove uniform ciphertext hiding when fresh random `r` masks every ring slot identically.
2. **State Front-Running DoS Without `pending` Epoch Buffering ([`FrontRunningPendingQueue.lean`](VerifiedZether/FrontRunningPendingQueue.lean))**:
   - **Open Problem During Verification**: Updating `current` immediately on every incoming transfer invalidates any honest sender's already-computed zk proof against `current_old`.
   - **Our Solution**: We prove `current` stability throughout epoch `e` paired with exact total-balance conservation `current' + 0 = current + pending` upon rollover.

## Scope

This repository mechanizes homomorphic ElGamal account arithmetic, front-running-resistant epoch rollovers, anonymous ring balance conservation, and zero-randomness/overdraft guards of Zether.

## Axiom Audit

[`VerifiedZether/Audit/Axioms.lean`](VerifiedZether/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZether/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zether,
  author       = {Xu, Hao},
  title        = {{Verified Zether}: A {Lean~4} Formalization of Homomorphic {ElGamal} Account Balances, Pending-Queue Epoch Rollovers, $\Sigma$-Bullets Anonymity Rings, and Zero-Randomness Guards},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zether}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Zether: Towards Privacy in a Smart Contract World* by Benedikt Bünz, Shashank Agrawal, Mahdi Zamani, and Dan Boneh (Financial Cryptography and Data Security — FC 2020, LNCS 12059, pp. 423–443 / [IACR ePrint 2019/191](https://eprint.iacr.org/2019/191)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
