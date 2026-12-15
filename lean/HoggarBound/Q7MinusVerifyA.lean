/-
Hoggar Bound Lab — Theorem 30 Full 42-Orbit Kernel Verification (Shard A: Orbits `0..10`).

Verifies every `Sp(6,2)` orbit certificate in Shard A inside the Lean 4 kernel via
`Q7MinusKernelCerts.q7minus_orbit_cert_sound` (zero `sorry`, zero `admit`, zero `native_decide`,
zero `set_option maxRecDepth`, strictly `[propext, Classical.choice, Quot.sound]`).
-/
import HoggarBound.Q7MinusKernelCerts
import HoggarBound.Q7MinusCertsDataA

open HoggarBound ExactDegreesN4N5 Q7MinusCertsData Q7MinusKernelCerts

namespace HoggarBound.Q7MinusVerifyA

private lemma orb0_ok : checkOrbCert28 orbCert0 = true := by decide +kernel
private lemma orb1_ok : checkOrbCert28 orbCert1 = true := by decide +kernel
private lemma orb2_ok : checkOrbCert28 orbCert2 = true := by decide +kernel
private lemma orb3_ok : checkOrbCert28 orbCert3 = true := by decide +kernel
private lemma orb4_ok : checkOrbCert28 orbCert4 = true := by decide +kernel
private lemma orb5_ok : checkOrbCert28 orbCert5 = true := by decide +kernel
private lemma orb6_ok : checkOrbCert28 orbCert6 = true := by decide +kernel
private lemma orb7_ok : checkOrbCert28 orbCert7 = true := by decide +kernel
private lemma orb8_ok : checkOrbCert28 orbCert8 = true := by decide +kernel
private lemma orb9_ok : checkOrbCert28 orbCert9 = true := by decide +kernel
private lemma orb10_ok : checkOrbCert28 orbCert10 = true := by decide +kernel

/-- Orbit `0`: every `±1` extension of `orbCert0.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb0_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert0.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert0 orb0_ok f hf hM

/-- Orbit `1`: every `±1` extension of `orbCert1.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb1_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert1.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert1 orb1_ok f hf hM

/-- Orbit `2`: every `±1` extension of `orbCert2.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb2_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert2.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert2 orb2_ok f hf hM

/-- Orbit `3`: every `±1` extension of `orbCert3.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb3_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert3.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert3 orb3_ok f hf hM

/-- Orbit `4`: every `±1` extension of `orbCert4.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb4_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert4.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert4 orb4_ok f hf hM

/-- Orbit `5`: every `±1` extension of `orbCert5.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb5_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert5.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert5 orb5_ok f hf hM

/-- Orbit `6`: every `±1` extension of `orbCert6.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb6_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert6.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert6 orb6_ok f hf hM

/-- Orbit `7`: every `±1` extension of `orbCert7.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb7_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert7.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert7 orb7_ok f hf hM

/-- Orbit `8`: every `±1` extension of `orbCert8.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb8_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert8.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert8 orb8_ok f hf hM

/-- Orbit `9`: every `±1` extension of `orbCert9.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb9_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert9.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert9 orb9_ok f hf hM

/-- Orbit `10`: every `±1` extension of `orbCert10.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb10_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert10.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert10 orb10_ok f hf hM

/-- All `11` orbits in Shard A (`orbits 0..10`) certified `≥ 315`. -/
theorem shardA_all_ge_315 (c : OrbCert28) (hc : c ∈ shardACerts)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask c.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  simp only [shardACerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb0_ge_315 f hf hM
  · exact orb1_ge_315 f hf hM
  · exact orb2_ge_315 f hf hM
  · exact orb3_ge_315 f hf hM
  · exact orb4_ge_315 f hf hM
  · exact orb5_ge_315 f hf hM
  · exact orb6_ge_315 f hf hM
  · exact orb7_ge_315 f hf hM
  · exact orb8_ge_315 f hf hM
  · exact orb9_ge_315 f hf hM
  · exact orb10_ge_315 f hf hM

end HoggarBound.Q7MinusVerifyA
