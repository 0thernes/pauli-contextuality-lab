/-
Hoggar Bound Lab — Theorem 30 Full 42-Orbit Kernel Verification (Shard C: Orbits `22..31`).

Verifies every `Sp(6,2)` orbit certificate in Shard C inside the Lean 4 kernel via
`Q7MinusKernelCerts.q7minus_orbit_cert_sound` (zero `sorry`, zero `admit`, zero `native_decide`,
zero `set_option maxRecDepth`, strictly `[propext, Classical.choice, Quot.sound]`).
-/
import HoggarBound.Q7MinusKernelCerts
import HoggarBound.Q7MinusCertsDataC

open HoggarBound ExactDegreesN4N5 Q7MinusCertsData Q7MinusKernelCerts

namespace HoggarBound.Q7MinusVerifyC

private lemma orb22_ok : checkOrbCert28 orbCert22 = true := by decide +kernel
private lemma orb23_ok : checkOrbCert28 orbCert23 = true := by decide +kernel
private lemma orb24_ok : checkOrbCert28 orbCert24 = true := by decide +kernel
private lemma orb25_ok : checkOrbCert28 orbCert25 = true := by decide +kernel
private lemma orb26_ok : checkOrbCert28 orbCert26 = true := by decide +kernel
private lemma orb27_ok : checkOrbCert28 orbCert27 = true := by decide +kernel
private lemma orb28_ok : checkOrbCert28 orbCert28 = true := by decide +kernel
private lemma orb29_ok : checkOrbCert28 orbCert29 = true := by decide +kernel
private lemma orb30_ok : checkOrbCert28 orbCert30 = true := by decide +kernel
private lemma orb31_ok : checkOrbCert28 orbCert31 = true := by decide +kernel

/-- Orbit `22`: every `±1` extension of `orbCert22.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb22_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert22.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert22 orb22_ok f hf hM

/-- Orbit `23`: every `±1` extension of `orbCert23.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb23_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert23.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert23 orb23_ok f hf hM

/-- Orbit `24`: every `±1` extension of `orbCert24.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb24_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert24.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert24 orb24_ok f hf hM

/-- Orbit `25`: every `±1` extension of `orbCert25.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb25_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert25.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert25 orb25_ok f hf hM

/-- Orbit `26`: every `±1` extension of `orbCert26.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb26_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert26.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert26 orb26_ok f hf hM

/-- Orbit `27`: every `±1` extension of `orbCert27.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb27_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert27.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert27 orb27_ok f hf hM

/-- Orbit `28`: every `±1` extension of `orbCert28.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb28_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert28.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert28 orb28_ok f hf hM

/-- Orbit `29`: every `±1` extension of `orbCert29.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb29_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert29.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert29 orb29_ok f hf hM

/-- Orbit `30`: every `±1` extension of `orbCert30.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb30_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert30.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert30 orb30_ok f hf hM

/-- Orbit `31`: every `±1` extension of `orbCert31.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb31_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert31.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert31 orb31_ok f hf hM

/-- All `10` orbits in Shard C (`orbits 22..31`) certified `≥ 315`. -/
theorem shardC_all_ge_315 (c : OrbCert28) (hc : c ∈ shardCCerts)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask c.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  simp only [shardCCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb22_ge_315 f hf hM
  · exact orb23_ge_315 f hf hM
  · exact orb24_ge_315 f hf hM
  · exact orb25_ge_315 f hf hM
  · exact orb26_ge_315 f hf hM
  · exact orb27_ge_315 f hf hM
  · exact orb28_ge_315 f hf hM
  · exact orb29_ge_315 f hf hM
  · exact orb30_ge_315 f hf hM
  · exact orb31_ge_315 f hf hM

end HoggarBound.Q7MinusVerifyC
