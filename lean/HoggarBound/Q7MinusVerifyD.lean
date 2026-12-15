/-
Hoggar Bound Lab — Theorem 30 Full 42-Orbit Kernel Verification (Shard D: Orbits `32..41`).

Verifies every `Sp(6,2)` orbit certificate in Shard D inside the Lean 4 kernel via
`Q7MinusKernelCerts.q7minus_orbit_cert_sound` (zero `sorry`, zero `admit`, zero `native_decide`,
zero `set_option maxRecDepth`, strictly `[propext, Classical.choice, Quot.sound]`).
-/
import HoggarBound.Q7MinusKernelCerts
import HoggarBound.Q7MinusCertsDataD

open HoggarBound ExactDegreesN4N5 Q7MinusCertsData Q7MinusKernelCerts

namespace HoggarBound.Q7MinusVerifyD

private lemma orb32_ok : checkOrbCert28 orbCert32 = true := by decide +kernel
private lemma orb33_ok : checkOrbCert28 orbCert33 = true := by decide +kernel
private lemma orb34_ok : checkOrbCert28 orbCert34 = true := by decide +kernel
private lemma orb35_ok : checkOrbCert28 orbCert35 = true := by decide +kernel
private lemma orb36_ok : checkOrbCert28 orbCert36 = true := by decide +kernel
private lemma orb37_ok : checkOrbCert28 orbCert37 = true := by decide +kernel
private lemma orb38_ok : checkOrbCert28 orbCert38 = true := by decide +kernel
private lemma orb39_ok : checkOrbCert28 orbCert39 = true := by decide +kernel
private lemma orb40_ok : checkOrbCert28 orbCert40 = true := by decide +kernel
private lemma orb41_ok : checkOrbCert28 orbCert41 = true := by decide +kernel

/-- Orbit `32`: every `±1` extension of `orbCert32.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb32_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert32.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert32 orb32_ok f hf hM

/-- Orbit `33`: every `±1` extension of `orbCert33.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb33_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert33.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert33 orb33_ok f hf hM

/-- Orbit `34`: every `±1` extension of `orbCert34.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb34_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert34.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert34 orb34_ok f hf hM

/-- Orbit `35`: every `±1` extension of `orbCert35.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb35_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert35.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert35 orb35_ok f hf hM

/-- Orbit `36`: every `±1` extension of `orbCert36.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb36_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert36.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert36 orb36_ok f hf hM

/-- Orbit `37`: every `±1` extension of `orbCert37.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb37_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert37.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert37 orb37_ok f hf hM

/-- Orbit `38`: every `±1` extension of `orbCert38.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb38_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert38.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert38 orb38_ok f hf hM

/-- Orbit `39`: every `±1` extension of `orbCert39.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb39_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert39.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert39 orb39_ok f hf hM

/-- Orbit `40`: every `±1` extension of `orbCert40.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb40_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert40.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert40 orb40_ok f hf hM

/-- Orbit `41`: every `±1` extension of `orbCert41.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb41_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert41.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert41 orb41_ok f hf hM

/-- All `10` orbits in Shard D (`orbits 32..41`) certified `≥ 315`. -/
theorem shardD_all_ge_315 (c : OrbCert28) (hc : c ∈ shardDCerts)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask c.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  simp only [shardDCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb32_ge_315 f hf hM
  · exact orb33_ge_315 f hf hM
  · exact orb34_ge_315 f hf hM
  · exact orb35_ge_315 f hf hM
  · exact orb36_ge_315 f hf hM
  · exact orb37_ge_315 f hf hM
  · exact orb38_ge_315 f hf hM
  · exact orb39_ge_315 f hf hM
  · exact orb40_ge_315 f hf hM
  · exact orb41_ge_315 f hf hM

end HoggarBound.Q7MinusVerifyD
