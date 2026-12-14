# Formal Verification Trust Base (`lean/`)

This single unified Lean 4.35.0 + Mathlib `v4.35.0` (pinned rev `56a005855ea1`) Lake package houses all three Pauli contextuality libraries without cache duplication:

| Library | Track | Key Modules |
|---|---|---|
| `HoggarBound` | Track 1 (`tracks/spectral-bounds/`) | `Moment`, `Pauli`, `Bound`, `Counting`, `Corollaries`, `Quadric`, `Kramers`, `Witness`, `TwoQubit`, `Stability`, `SaturationTheory`, `ConjectureECore`, `ConjectureECones`, `ConjectureE`, `ConjectureEExtras`, `ConjectureECases`, `AuditUpgrades`, `C3ExactOptima`, `SaturatedPhaseSix`, `NormPhaseFamily`, `ExactDegreesN4N5`, `TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`, `OctadExact308`, `OvoidSplits960`, `NonadElliptic252`, `NonVacuity`, `CarrierFamily`, `Saturated*`, `C3{Certificate,Theorem,Spectra}` |
| `ContextualityTensor` | Track 2 (`tracks/disjoint-mermin/`) | `ContextualityTensor`, `ActualModel`, `Asymptotics`, `Pauli`, `Support`, `PhysicalBridge`, `SeedSupport`, `UnionModel`, `GeneralTheory` |
| `Evidence` | Track 3 (`tracks/sequential-evidence/`) | `Evidence`, `Square`, `Sequential`, `Physical`, `Bridge` |
| `Challenge` / `Solution` | All 3 tracks | 35-target isolated specification & sorry-free proof bridge verified by `lake comparator --config comparator.json --paranoid` |

## Reproduce from a Clean Clone

```bash
cd lean
lake exe cache get
lake build HoggarBound ContextualityTensor Evidence Solution VerifyAll
lake env lean VerifyAll.lean
lake comparator --config comparator.json --paranoid
# Standalone heavy Track 1 finite-certificate audits (also run in parallel CI):
lake build VerifyStandalone && lake env lean VerifyStandalone.lean
lake build VerifyPhaseSeven && lake env lean VerifyPhaseSeven.lean
```

## Module Audit Coverage (72 `.lean` Files; 1,735 Authored Declarations / 1,700 Non-Challenge)

- **Unified exhaustive audit (`VerifyAll.lean`, 52 transitive modules + `VerifyAll.lean`):** Imports all active headline libraries across `HoggarBound` (including `HoggarBound.Stability`, `HoggarBound.ConjectureECases`, Theorems 23–28 in `TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`, `OctadExact308`, `OvoidSplits960`, and `NonadElliptic252`, plus 15 non-vacuity witnesses and 14 perturbed-bound refutations in `NonVacuity.lean`), `ContextualityTensor` (including `SeedSupport`, `ActualModel` minimum-defined asymptotics, and `GeneralTheory` covering 100% of Track 2 Eqs. 1–16), `Evidence`, and `Solution.lean`. Audits `300` explicit `#print axioms` lines plus all `3,238` kernel theorem constants via `Lean.collectAxioms` (corresponding to `1,700` non-Challenge authored `theorem`/`lemma` declarations across all 72 `.lean` files).
- **Standalone finite-certificate CI audits (`VerifyStandalone.lean`, `VerifyPhaseSeven.lean`):** Compile and axiom-audit all nine heavy finite-certificate Track 1 modules (`FlatData`, `PhaseData`, `Saturated`, `SaturatedFive`, `SaturatedPhaseFive`, `C3Certificate`, `C3Theorem`, `C3Spectra`, `SaturatedPhaseSeven`) live in parallel CI jobs (`lean-verify-standalone`, `lean-verify-phase7`).
- **Isolated specification (`Challenge.lean`, 1 file):** Contains the 35 intentional `sorry` target declarations checked against sorry-free `Solution.lean` by six independent Lean kernels (`lake comparator --config comparator.json --paranoid`).
- **All 71 non-`Challenge` `.lean` files** are scanned for zero forbidden tokens (`sorry`, `admit`, `native_decide`, `unsafe`, `axiom`, `implemented_by`, `@[extern`) in CI and `tests/test_repo_integrity.py`, plus a live CI tamper-injection negative gate, and **22 clean modules** pass all 15 Batteries linters (`lake exe runLinter`) with zero errors.

## Verification Boundary

- **Zero forbidden tokens:** No `sorry`, `admit`, `native_decide`, `@[extern]`, `implemented_by`, or custom `axiom` in any proof module or `Solution.lean`. (`Challenge.lean` contains intentional `sorry` stubs as the comparator specification.)
- **Permitted axioms:** Strictly within `[propext, Classical.choice, Quot.sound]`, audited verbatim in [`results/lean-axioms-all.log`](../results/lean-axioms-all.log) and synced to [`README.md`](../README.md).
- **Outside the Lean kernel:** Statement-to-literature fidelity (mapped line-by-line in [`docs/statement-fidelity.md`](../docs/statement-fidelity.md)), the 42-orbit `W(5,2)` C census, Theorem 28's `19`-orbit `n ≤ 89` / `18,240`-matrix exact-integer SDP verification (dual zero-float C11 ASan/UBSan and arbitrary-precision Python), the 540.3M-form `N=9` search, Jonah `[J3, Theorem B4]` single-orbit transitivity, and browser/Moonlab simulations.
