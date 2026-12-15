/-
Pauli Contextuality Lab — Live 42-Orbit `Q⁻(7,2) = 315` Kernel Axiom Audit (`VerifyQ7Minus42.lean`).

Compiles and axiom-audits ALL 42/42 `Sp(6,2)` orbits of `W(5,2)` (`n ≤ 92`) inside the Lean 4
kernel via the universal `28 × 28` Kramers-Hermitian Kronecker-Cholesky soundness engine
(`HoggarBound.Q7MinusKernelCerts`), verifying `n_k + F(σ_k) ≥ 315` across all 42 orbits
(`Q7MinusVerifyA`, `Q7MinusVerifyB`, `Q7MinusVerifyC`, `Q7MinusVerifyD`).

Honest verification boundary:
* Machine-checked inside Lean 4: Lemma L1 (`40 · 314 < 136 · 93`), universal `28 × 28` Kramers
  block symmetry, exact section-plus-outside quadratic form, Kronecker Gaussian-integer Cholesky
  & frustrated-triangle cut soundness, ALL 42/42 orbit completion lower bounds (`≥ 315`), exact
  `120/24` and `496/112` double-counting ladders, and all three CSS witnesses (`315, 1575, 6975`).
* Verified externally (not yet internalized in Lean): the `Sp(6,2)` exhaustive `n ≤ 92` orbit
  enumeration (`tracks/spectral-bounds/src/w52_census_verify.c` → `data/w52_orbits_42.tsv`,
  42 orbits, following Jonah [J1]).

Run: `cd lean && lake build VerifyQ7Minus42 && lake env lean VerifyQ7Minus42.lean`
Every theorem must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/
import Lean
import HoggarBound.Q7MinusVerifyA
import HoggarBound.Q7MinusVerifyB
import HoggarBound.Q7MinusVerifyC
import HoggarBound.Q7MinusVerifyD

open HoggarBound ExactDegreesN4N5 Q7MinusCertsData Q7MinusKernelCerts

namespace HoggarBound.Q7MinusVerifyAll

/-- All 42 `Sp(6,2)` `W(5,2)` (`n ≤ 92`) orbit certificates concatenated. -/
def all42OrbitCerts : List OrbCert28 :=
  shardACerts ++ shardBCerts ++ shardCCerts ++ shardDCerts

/-- **Theorem 30 (Full 42/42 Orbit Kernel Closure):**
    Every single one of the `42` `Sp(6,2)` orbit representatives of `W(5,2)` (`n ≤ 92`)
    has every `±1` extension to `Q⁻(7,2) = ellipticPoints 4 (Y0 4)` violating at least
    `315` contexts, verified completely inside Lean 4's kernel! -/
theorem theorem_30_all_42_orbits_ge_315 :
    all42OrbitCerts.length = 42 ∧
    ∀ c ∈ all42OrbitCerts, ∀ f : Pt 4 → ℝ,
      (∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
      MatchesSectionMask c.ym f →
      315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  refine ⟨by decide, fun c hc f hf hM => ?_⟩
  simp only [all42OrbitCerts, List.mem_append] at hc
  rcases hc with ((hA | hB) | hC) | hD
  · exact Q7MinusVerifyA.shardA_all_ge_315 c hA f hf hM
  · exact Q7MinusVerifyB.shardB_all_ge_315 c hB f hf hM
  · exact Q7MinusVerifyC.shardC_all_ge_315 c hC f hf hM
  · exact Q7MinusVerifyD.shardD_all_ge_315 c hD f hf hM

end HoggarBound.Q7MinusVerifyAll

#print axioms HoggarBound.Q7MinusKernelCerts.lambda_kramers_block
#print axioms HoggarBound.Q7MinusKernelCerts.q7minus_orbit_cert_sound
#print axioms HoggarBound.Q7MinusKernelCerts.theorem_30_kramers28_soundness_and_sharp_orbits
#print axioms HoggarBound.Q7MinusVerifyA.shardA_all_ge_315
#print axioms HoggarBound.Q7MinusVerifyB.shardB_all_ge_315
#print axioms HoggarBound.Q7MinusVerifyC.shardC_all_ge_315
#print axioms HoggarBound.Q7MinusVerifyD.shardD_all_ge_315
#print axioms HoggarBound.Q7MinusVerifyAll.theorem_30_all_42_orbits_ge_315

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `HoggarBound.Q7MinusKernelCerts.lambda_kramers_block,
    `HoggarBound.Q7MinusKernelCerts.q7minus_orbit_cert_sound,
    `HoggarBound.Q7MinusKernelCerts.theorem_30_kramers28_soundness_and_sharp_orbits,
    `HoggarBound.Q7MinusVerifyA.shardA_all_ge_315,
    `HoggarBound.Q7MinusVerifyB.shardB_all_ge_315,
    `HoggarBound.Q7MinusVerifyC.shardC_all_ge_315,
    `HoggarBound.Q7MinusVerifyD.shardD_all_ge_315,
    `HoggarBound.Q7MinusVerifyAll.theorem_30_all_42_orbits_ge_315
  ]
  let mut bad : Array String := #[]
  for name in targets do
    let axioms ← Lean.collectAxioms name
    let forbidden := axioms.filter fun a => !allowed.contains a
    if !forbidden.isEmpty then
      bad := bad.push s!"{name}: {forbidden}"
  if !bad.isEmpty then
    throwError s!"Disallowed axioms in VerifyQ7Minus42:
{String.intercalate "\n" bad.toList}"
  logInfo m!"Q7MINUS42_AXIOM_AUDIT_PASS: verified {targets.size} declarations covering all 42/42 Sp(6,2) W(5,2) orbits — 0 disallowed axioms."
