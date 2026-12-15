/-
Hoggar Bound Lab — Theorem 30 Full 42-Orbit Kernel Verification (Shard B: Orbits `11..21`).

Verifies every `Sp(6,2)` orbit certificate in Shard B inside the Lean 4 kernel via
`Q7MinusKernelCerts.q7minus_orbit_cert_sound` (zero `sorry`, zero `admit`, zero `native_decide`,
zero `set_option maxRecDepth`, strictly `[propext, Classical.choice, Quot.sound]`).
-/
import HoggarBound.Q7MinusKernelCerts
import HoggarBound.Q7MinusCertsDataB

open HoggarBound ExactDegreesN4N5 Q7MinusCertsData Q7MinusKernelCerts

namespace HoggarBound.Q7MinusVerifyB

private lemma orb11_ok : checkOrbCert28 orbCert11 = true := by decide +kernel
private lemma orb12_ok : checkOrbCert28 orbCert12 = true := by decide +kernel
private lemma orb13_ok : checkOrbCert28 orbCert13 = true := by decide +kernel
private lemma orb14_ok : checkOrbCert28 orbCert14 = true := by decide +kernel
private lemma orb15_ok : checkOrbCert28 orbCert15 = true := by decide +kernel
private lemma orb16_ok : checkOrbCert28 orbCert16 = true := by decide +kernel
private lemma orb17_ok : checkOrbCert28 orbCert17 = true := by decide +kernel
private lemma orb18_ok : checkOrbCert28 orbCert18 = true := by decide +kernel
private lemma orb19_ok : checkOrbCert28 orbCert19 = true := by decide +kernel
private lemma orb20_ok : checkOrbCert28 orbCert20 = true := by decide +kernel
private lemma orb21_ok : checkOrbCert28 orbCert21 = true := by decide +kernel

/-- Orbit `11`: every `±1` extension of `orbCert11.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb11_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert11.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert11 orb11_ok f hf hM

/-- Orbit `12`: every `±1` extension of `orbCert12.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb12_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert12.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert12 orb12_ok f hf hM

/-- Orbit `13`: every `±1` extension of `orbCert13.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb13_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert13.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert13 orb13_ok f hf hM

/-- Orbit `14`: every `±1` extension of `orbCert14.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb14_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert14.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert14 orb14_ok f hf hM

/-- Orbit `15`: every `±1` extension of `orbCert15.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb15_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert15.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert15 orb15_ok f hf hM

/-- Orbit `16`: every `±1` extension of `orbCert16.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb16_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert16.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert16 orb16_ok f hf hM

/-- Orbit `17`: every `±1` extension of `orbCert17.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb17_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert17.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert17 orb17_ok f hf hM

/-- Orbit `18`: every `±1` extension of `orbCert18.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb18_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert18.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert18 orb18_ok f hf hM

/-- Orbit `19`: every `±1` extension of `orbCert19.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb19_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert19.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert19 orb19_ok f hf hM

/-- Orbit `20`: every `±1` extension of `orbCert20.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb20_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert20.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert20 orb20_ok f hf hM

/-- Orbit `21`: every `±1` extension of `orbCert21.ym` on `Q⁻(7,2)` violates `≥ 315` contexts. -/
theorem orb21_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert21.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert21 orb21_ok f hf hM

/-- All `11` orbits in Shard B (`orbits 11..21`) certified `≥ 315`. -/
theorem shardB_all_ge_315 (c : OrbCert28) (hc : c ∈ shardBCerts)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask c.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  simp only [shardBCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb11_ge_315 f hf hM
  · exact orb12_ge_315 f hf hM
  · exact orb13_ge_315 f hf hM
  · exact orb14_ge_315 f hf hM
  · exact orb15_ge_315 f hf hM
  · exact orb16_ge_315 f hf hM
  · exact orb17_ge_315 f hf hM
  · exact orb18_ge_315 f hf hM
  · exact orb19_ge_315 f hf hM
  · exact orb20_ge_315 f hf hM
  · exact orb21_ge_315 f hf hM

end HoggarBound.Q7MinusVerifyB
