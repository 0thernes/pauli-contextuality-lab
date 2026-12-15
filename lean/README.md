# Formal Verification Trust Base (`lean/`)

This single unified Lean 4.35.0 + Mathlib `v4.35.0` (pinned rev `56a005855ea1`) Lake package houses all three Pauli contextuality libraries without cache duplication:

| Library | Track | Key Modules |
|---|---|---|
| `HoggarBound` | Track 1 (`tracks/spectral-bounds/`) | `Moment`, `Pauli`, `Bound`, `Counting`, `Corollaries`, `Quadric`, `Kramers`, `Witness`, `TwoQubit`, `Stability`, `SaturationTheory`, `ConjectureECore`, `ConjectureECones`, `ConjectureE`, `ConjectureEExtras`, `ConjectureECases`, `AuditUpgrades`, `C3ExactOptima`, `SaturatedPhaseSix`, `NormPhaseFamily`, `ExactDegreesN4N5`, `TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`, `OctadExact308`, `OvoidSplits960`, `NonadElliptic252`, `QuasiQuadricExact`, `Q7MinusKernelCerts`, `Q7MinusVerify{A,B,C,D}`, `NonVacuity`, `CarrierFamily`, `Saturated*`, `C3{Certificate,Theorem,Spectra}` |
| `ContextualityTensor` | Track 2 (`tracks/disjoint-mermin/`) | `ContextualityTensor`, `ActualModel`, `Asymptotics`, `Pauli`, `Support`, `PhysicalBridge`, `SeedSupport`, `UnionModel`, `GeneralTheory` |
| `Evidence` | Track 3 (`tracks/sequential-evidence/`) | `Evidence`, `Square`, `Sequential`, `Physical`, `Bridge` |
| `Challenge` / `Solution` | All 3 tracks | 37-target isolated specification & sorry-free proof bridge verified by `lake comparator --config comparator.json --paranoid` |

## Reproduce from a Clean Clone

```bash
cd lean
lake exe cache get
lake build HoggarBound ContextualityTensor Evidence Solution VerifyAll
lake env lean VerifyAll.lean
lake comparator --config comparator.json --paranoid
# Standalone heavy Track 1 finite-certificate & 42-orbit Q⁻(7,2) audits (also run in parallel CI):
lake build VerifyStandalone && lake env lean VerifyStandalone.lean
lake build VerifyPhaseSeven && lake env lean VerifyPhaseSeven.lean
lake build VerifyQ7Minus42 && lake env lean VerifyQ7Minus42.lean
```

## Module Audit Coverage (85 `.lean` Files; 1,944 Authored Declarations / 1,907 Non-Challenge)

- **Unified exhaustive audit (`VerifyAll.lean`, 58 transitive modules + `VerifyAll.lean`):** Imports all active headline libraries across `HoggarBound` (including `HoggarBound.Stability`, `HoggarBound.ConjectureECases`, Theorems 23–30 in `TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`, `OctadExact308`, `OvoidSplits960`, `NonadElliptic252`, `QuasiQuadricExact`, and `Q7MinusKernelCerts`, plus 17 non-vacuity witnesses and 18 perturbed-bound refutations in `NonVacuity.lean`), `ContextualityTensor` (including `SeedSupport`, `ActualModel` minimum-defined asymptotics, and `GeneralTheory` covering 100% of Track 2 Eqs. 1–16), `Evidence`, and `Solution.lean`. Audits `319` explicit `#print axioms` lines plus all `3,361` kernel theorem constants via `Lean.collectAxioms` (corresponding to `1,907` non-Challenge authored `theorem`/`lemma` declarations across all 85 `.lean` files).
- **Standalone finite-certificate & 42-orbit CI audits (`VerifyStandalone.lean`, `VerifyPhaseSeven.lean`, `VerifyQ7Minus42.lean`):** Compile and axiom-audit all nine heavy finite-certificate Track 1 modules (`FlatData`, `PhaseData`, `Saturated`, `SaturatedFive`, `SaturatedPhaseFive`, `C3Certificate`, `C3Theorem`, `C3Spectra`, `SaturatedPhaseSeven`) AND all `42/42` `Sp(6,2)` `W(5,2)` orbits of `Q⁻(7,2)` (`Q7MinusVerify{A,B,C,D}.lean`, `Q7MinusCertsData{Core,A,B,C,D}.lean`) live in parallel CI jobs (`lean-verify-standalone`, `lean-verify-phase7`, `lean-verify-q7minus42`).
- **Isolated specification (`Challenge.lean`, 1 file):** Contains the 37 intentional `sorry` target declarations checked against sorry-free `Solution.lean` by six independent Lean kernels (`lake comparator --config comparator.json --paranoid`).
- **All 84 non-`Challenge` `.lean` files** are scanned for zero forbidden tokens (`sorry`, `admit`, `native_decide`, `unsafe`, `axiom`, `implemented_by`, `@[extern`) in CI and `tests/test_repo_integrity.py`, plus a live CI tamper-injection negative gate, and **26 clean modules** pass all 15 Batteries linters (`lake exe runLinter`) with zero errors.

## Verification Boundary

- **Zero forbidden tokens:** No `sorry`, `admit`, `native_decide`, `@[extern]`, `implemented_by`, or custom `axiom` in any proof module or `Solution.lean`. (`Challenge.lean` contains intentional `sorry` stubs as the comparator specification.)
- **Permitted axioms:** Strictly within `[propext, Classical.choice, Quot.sound]`, audited verbatim in [`results/lean-axioms-all.log`](../results/lean-axioms-all.log) and synced to [`README.md`](../README.md).
- **Outside the Lean kernel:** Statement-to-literature fidelity (mapped line-by-line in [`docs/statement-fidelity.md`](../docs/statement-fidelity.md)), the `Sp(6,2)` `W(5,2)` `n ≤ 92` orbit enumeration (`w52_census_verify.c`; all `42/42` orbit completions `≥ 315` are now Lean 4 kernel-verified in `VerifyQ7Minus42.lean`), Theorem 28's `19`-orbit `n ≤ 89` / `18,240`-matrix exact-integer SDP verification (dual zero-float C11 ASan/UBSan and arbitrary-precision Python), the 540.3M-form `N=9` search, Jonah `[J3, Theorem B4]` single-orbit transitivity, and browser/Moonlab simulations.
