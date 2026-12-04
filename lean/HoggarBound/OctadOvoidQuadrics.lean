/-
Hoggar Bound Lab — Theorem 26 (Octad of 8 Quadratic `W(5,2)`s on `Q⁺(7,2)` & Union of 9
Ovoid-Indexed Hyperbolic Quadrics `Q⁺(7,2)` in `W(7,2)`).

Answers Metod Saniga's 29 Nov 2026 four-qubit suggestions (`octad-of-troilies2.pdf` and
`ovoid-4Q.pdf`) with universal machine-checked Lean 4 proofs and certified attaining witnesses:

1. **Part 1 — Single-Point Deletions `Q⁺(7,2) \ {p}` & Octad of 8 Quadratic `W(5,2)`s ("Troilies"):**
   * `single_point_deletion_ge_303` : Universally for EVERY `p ∈ Q⁺(7,2)` (all `135` copies),
     `|(Q⁺(7,2) \ {p})| = 134`, `|contexts| = 1,540`, and `303 ≤ d(Q⁺(7,2) \ {p})`.
   * `OffQuadricOctad.octad_troilies_flags_eq_erase` : Universally for EVERY octad `O` of 8
     pairwise-anticommuting off-quadric poles (`qform = 1`), their sum `O.center` lies on
     `Q⁺(7,2)`, and the union of the 8 quadratic `W(5,2)`s (`Q⁺(7,2) ∩ (O.poles i)⊥`) equals
     **exact** `Q⁺(7,2) \ {O.center}` (`134` observables, `1,540` contexts; only the `35` lines
     through `O.center` are missed).
   * `octad_troilies_bounds_303_308` : Sharp bracket `303 ≤ d(⋃_{i=1}^8 W_i(5,2)) ≤ 308` on
     Metod Saniga's octad (`IIIY, ZZYZ, XZYZ, IYZX, IYXX, IXYZ, IYIZ, IIYX`, center `YZYZ`),
     with exact multiplicity histogram `(1: 840, 2: 420, 3: 280)` and attaining `308`-violation
     witness `octadOptNeg` (`315 - 7 = 308`).

2. **Part 2 — Universal `Cl_9` Clifford Operator Norm Bound (`≤ 15`):**
   * `clifford_oneform_norm_le_3` & `clifford_twoform_norm_le_12` : Universally for EVERY 9
     pairwise-anticommuting observables `P : Fin 9 → Pt 4`, every `±1` assignment `f`, and every
     unit vector `v ∈ ℂ¹⁶`, `|⟨v, A_{D(P)} v⟩| ≤ 3 + 12 = 15`, where `D(P) = P ∪ Pair(P)`
     (`9 + 36 = 45` observables).

3. **Part 3 — Exact Rational Two-Case Bipartite Spectral Inequality:**
   * `bipartite_cubic_bound_1123` : Pure real inequality on `L, d : Fin 16 → ℝ` satisfying
     `∑ L = 0`, `∑ L² = 3360`, `∑ d = 0`, `∑ L·d = 0`, `∑ d² ≤ 720`, and `∀ i, |d i| ≤ 15`:
     `∑ i, (L i ^ 3 + 3 * L i ^ 2 * d i) ≤ 238108`, via the ellipsoid `3 L² + 14 d² ≤ 9450`,
     a `λ_max ≶ 46` case split, and explicit exact-rational sum-of-squares certificates.

4. **Part 4 — Universal Union of 9 Ovoid-Indexed Hyperbolic Quadrics `Q⁺(7,2)` in `W(7,2)`:**
   * `Ovoid4` : Any 9-point ovoid `O : Fin 9 → Pt 4` of `Q⁺(7,2)`.
   * `Ovoid4.mem_unionFlags_iff`, `Ovoid4.q0_subset_unionFlags`, `Ovoid4.card_unionFlags` :
     Universally for EVERY ovoid `O ⊂ Q⁺(7,2)`, the union `ℒ_{9Q}(O)` has `255` observables and
     `4,725` contexts (`630` complement lines = all lines with 2 points in `D(O)` and 1 in `U(O)`),
     **automatically contains all 1,575 lines of the 10th hyperbolic quadric `Q₀⁺(7,2)`**, and
     `D(O)` (`45` pts) is line-free while `U(O)` (`210` pts) induces the `3,150` core lines `L_{3,0}`.
   * `Ovoid4.nine_ovoid_quadrics_ge_1123` : Universally for EVERY ovoid `O ⊂ Q⁺(7,2)` and EVERY
     `±1` assignment `f`, `1,123 ≤ d(ℒ_{9Q}(O))`.
   * `nine_ovoid_quadrics_bounds_1123_1358` : Sharp bracket `1,123 ≤ d(ℒ_{9Q}(O*)) ≤ 1,358` on
     Metod Saniga's `ovoid-4Q.pdf` ovoid `O*`, attained by `nineQuadricsOptNeg` (`1596 - 238 = 1358`).

Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import HoggarBound.TrialityResiduals

open Finset Matrix HoggarBound
open scoped InnerProductSpace

namespace HoggarBound.OctadOvoidQuadrics

/-! ### Irreducible `N = 4` Finset Aliases (preventing WHNF unfolding of `Fintype.piFinset`) -/

/-- Irreducible alias for `allPoints 4` preventing elaborator WHNF unfolding on `N = 4`. -/
irreducible_def allPts4 : Finset (Pt 4) := allPoints 4

lemma mem_allPts4 {u : Pt 4} : u ∈ allPts4 ↔ u ≠ 0 := by
  rw [allPts4_def]; simp [allPoints]

lemma allPts4_eq : allPts4 = allPoints 4 := allPts4_def

/-- Irreducible alias for `flags (allPoints 4)`. -/
irreducible_def allFlags4 : Finset (Pt 4 × Pt 4) := flags (allPoints 4)

lemma mem_allFlags4 {p : Pt 4 × Pt 4} :
    p ∈ allFlags4 ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ symp p.1 p.2 = 0 := by
  rw [allFlags4_def, mem_flags]; simp [allPoints]

lemma allFlags4_eq : allFlags4 = flags (allPoints 4) := allFlags4_def

private lemma mem_real4 {u : Pt 4} : u ∈ realPoints 4 ↔ u ≠ 0 ∧ qform u = 0 := by
  simp [realPoints]

private lemma card_realPoints4 : (realPoints 4).card = 135 := by
  have h := card_realPoints (N := 4)
  norm_num at h
  omega

private lemma card_flags_realPoints4 : (flags (realPoints 4)).card = 9450 := by
  have h := card_flags_real (N := 4)
  rw [card_realPoints4] at h
  norm_num at h
  omega

private lemma card_allPts4 : allPts4.card = 255 := by
  rw [allPts4_def, card_allPoints]; norm_num

private lemma card_allFlags4 : allFlags4.card = 32130 := by
  rw [allFlags4_def]
  have h := card_flags_all (N := 4)
  norm_num at h
  omega

/-! ### Part 1. Universal Single-Point Deletion `Q⁺(7,2) \ {p}` & Octad of 8 Troilies -/

/-- Every point `p ∈ Q⁺(7,2)` has exactly `70` collinear neighbors in `Q⁺(7,2)`. -/
lemma card_real4_collinear_neighbors {p : Pt 4} (hp : p ∈ realPoints 4) :
    (TrialityResiduals.q7pPts.filter fun q => p + q ∈ realPoints 4 ∧ symp p q = 0).card = 70 := by
  obtain ⟨hp0, hpq⟩ := mem_real4.mp hp
  have h := card_inner_real hp0 hpq
  have heq : TrialityResiduals.q7pPts.filter (fun q => p + q ∈ realPoints 4 ∧ symp p q = 0) =
      (realPoints 4).filter (fun q => p + q ∈ realPoints 4 ∧ symp p q = 0) := by
    ext q; simp only [mem_filter, TrialityResiduals.mem_q7pPts]
  rw [heq]
  norm_num at h
  omega

/-- Deleting any single point `p ∈ Q⁺(7,2)` leaves exactly `134` observables. -/
theorem card_realPoints4_erase {p : Pt 4} (hp : p ∈ realPoints 4) :
    ((realPoints 4).erase p).card = 134 := by
  rw [Finset.card_erase_of_mem hp, card_realPoints4]

/-- Deleting any single point `p ∈ Q⁺(7,2)` deletes `210 = 6 * 35` flags, leaving `9,240 = 6 * 1,540`. -/
theorem card_flags_realPoints4_erase {p : Pt 4} (hp : p ∈ realPoints 4) :
    (flags ((realPoints 4).erase p)).card = 6 * 1540 := by
  classical
  set F := TrialityResiduals.q7pFlags
  set F0 := F.filter fun x => x.1 ≠ p ∧ x.2 ≠ p ∧ x.1 + x.2 ≠ p
  set F1 := F.filter fun x => x.1 = p
  set F2 := F.filter fun x => x.2 = p
  set F3 := F.filter fun x => x.1 + x.2 = p
  have hF0_eq : flags ((realPoints 4).erase p) = F0 := by
    ext x
    simp only [F0, F, mem_filter, TrialityResiduals.mem_q7pFlags, mem_flags, mem_erase]
    tauto
  have hpart : F = F0 ∪ (F1 ∪ (F2 ∪ F3)) := by
    ext x
    simp only [F0, F1, F2, F3, mem_union, mem_filter]
    constructor
    · intro hx
      by_cases h1 : x.1 = p
      · exact Or.inr (Or.inl ⟨hx, h1⟩)
      · by_cases h2 : x.2 = p
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h2⟩))
        · by_cases h3 : x.1 + x.2 = p
          · exact Or.inr (Or.inr (Or.inr ⟨hx, h3⟩))
          · exact Or.inl ⟨hx, h1, h2, h3⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hnot_eq : ∀ x ∈ F, x.1 ≠ x.2 ∧ x.1 + x.2 ≠ x.1 ∧ x.1 + x.2 ≠ x.2 := by
    intro x hx
    obtain ⟨h1, h2, h12, _⟩ := TrialityResiduals.mem_q7pFlags.mp hx
    have h10 : x.1 ≠ 0 := (mem_real4.mp h1).1
    have h20 : x.2 ≠ 0 := (mem_real4.mp h2).1
    have h120 : x.1 + x.2 ≠ 0 := (mem_real4.mp h12).1
    refine ⟨fun h => h120 (by rw [h, pt_add_self]), fun h => h20 ?_, fun h => h10 ?_⟩
    · calc x.2 = x.1 + (x.1 + x.2) := by rw [← add_assoc, pt_add_self, zero_add]
        _ = x.1 + x.1 := by rw [h]
        _ = 0 := pt_add_self _
    · calc x.1 = (x.1 + x.2) + x.2 := by rw [add_assoc, pt_add_self, add_zero]
        _ = x.2 + x.2 := by rw [h]
        _ = 0 := pt_add_self _
  have hd23 : Disjoint F2 F3 := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    exact (hnot_eq x (mem_filter.mp hx2).1).2.2 ((mem_filter.mp hx3).2.trans (mem_filter.mp hx2).2.symm)
  have hd123 : Disjoint F1 (F2 ∪ F3) := by
    rw [Finset.disjoint_left]; intro x hx1 hx23
    have hneq := hnot_eq x (mem_filter.mp hx1).1
    rcases mem_union.mp hx23 with hx2 | hx3
    · exact hneq.1 ((mem_filter.mp hx1).2.trans (mem_filter.mp hx2).2.symm)
    · exact hneq.2.1 ((mem_filter.mp hx3).2.trans (mem_filter.mp hx1).2.symm)
  have hd0 : Disjoint F0 (F1 ∪ (F2 ∪ F3)) := by
    rw [Finset.disjoint_left]; intro x hx0 hx123
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hx0
    rcases mem_union.mp hx123 with hx1 | hx23
    · exact h1 (mem_filter.mp hx1).2
    · rcases mem_union.mp hx23 with hx2 | hx3
      · exact h2 (mem_filter.mp hx2).2
      · exact h3 (mem_filter.mp hx3).2
  set Np := TrialityResiduals.q7pPts.filter fun q => p + q ∈ realPoints 4 ∧ symp p q = 0
  have hNp : Np.card = 70 := card_real4_collinear_neighbors hp
  have hF1 : F1.card = 70 := by
    rw [← hNp]
    refine Finset.card_nbij' (fun x => x.2) (fun q => (p, q)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxF, hx1⟩ := mem_filter.mp hx
      obtain ⟨_, h2, h12, hs⟩ := TrialityResiduals.mem_q7pFlags.mp hxF
      rw [hx1] at h12 hs
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pPts.mpr h2, h12, hs⟩
    · intro q hq
      obtain ⟨hqR, hpqR, hspq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pFlags.mpr
        ⟨hp, TrialityResiduals.mem_q7pPts.mp hqR, hpqR, hspq⟩, rfl⟩
    · intro x hx; exact Prod.ext (mem_filter.mp hx).2.symm rfl
    · intro _ _; rfl
  have hF2 : F2.card = 70 := by
    rw [← hNp]
    refine Finset.card_nbij' (fun x => x.1) (fun q => (q, p)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxF, hx2⟩ := mem_filter.mp hx
      obtain ⟨h1, _, h12, hs⟩ := TrialityResiduals.mem_q7pFlags.mp hxF
      rw [hx2, add_comm] at h12
      rw [hx2, symp_comm] at hs
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pPts.mpr h1, h12, hs⟩
    · intro q hq
      obtain ⟨hqR, hpqR, hspq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pFlags.mpr
        ⟨TrialityResiduals.mem_q7pPts.mp hqR, hp, by rwa [add_comm], by rwa [symp_comm]⟩, rfl⟩
    · intro x hx; exact Prod.ext rfl (mem_filter.mp hx).2.symm
    · intro _ _; rfl
  have hF3 : F3.card = 70 := by
    rw [← hNp]
    refine Finset.card_nbij' (fun x => x.1) (fun q => (q, p + q)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxF, hx3⟩ := mem_filter.mp hx
      obtain ⟨h1, h2, _, hs⟩ := TrialityResiduals.mem_q7pFlags.mp hxF
      have hpx1 : p + x.1 = x.2 := by
        calc p + x.1 = (x.1 + x.2) + x.1 := by rw [hx3]
          _ = (x.1 + x.1) + x.2 := by abel
          _ = x.2 := by rw [pt_add_self, zero_add]
      have hsp1 : symp p x.1 = 0 := by
        rw [← hx3, ExactDegreesN4N5.symp_add_left, symp_self, symp_comm x.2 x.1, hs, zero_add]
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pPts.mpr h1, hpx1 ▸ h2, hsp1⟩
    · intro q hq
      obtain ⟨hqR, hpqR, hspq⟩ := mem_filter.mp hq
      have hsum : q + (p + q) = p := by
        calc q + (p + q) = (q + q) + p := by abel
          _ = p := by rw [pt_add_self, zero_add]
      have hs : symp q (p + q) = 0 := by
        rw [symp_add_right, symp_comm q p, hspq, symp_self, add_zero]
      exact mem_filter.mpr ⟨TrialityResiduals.mem_q7pFlags.mpr
        ⟨TrialityResiduals.mem_q7pPts.mp hqR, hpqR, by rwa [hsum], hs⟩, hsum⟩
    · intro x hx
      obtain ⟨_, hx3⟩ := mem_filter.mp hx
      refine Prod.ext rfl ?_
      calc p + x.1 = (x.1 + x.2) + x.1 := by rw [hx3]
        _ = (x.1 + x.1) + x.2 := by abel
        _ = x.2 := by rw [pt_add_self, zero_add]
    · intro _ _; rfl
  have hcard : F.card = F0.card + (F1.card + (F2.card + F3.card)) := by
    rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd23]
  have hFtot : F.card = 9450 := TrialityResiduals.card_q7pFlags
  rw [hF0_eq]
  omega

/-- **Universal Single-Point Deletion Lower Bound (`d(Q⁺(7,2) \ {p}) ≥ 303`):**
For EVERY observable `p ∈ Q⁺(7,2)` (all `135` copies simultaneously) and EVERY `±1` assignment `f`,
at least `303` of the `1,540` contexts of `Q⁺(7,2) \ {p}` are violated. -/
theorem single_point_deletion_ge_303 {p : Pt 4} (hp : p ∈ realPoints 4)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ (realPoints 4).erase p, f u = 1 ∨ f u = -1) :
    303 ≤ (violatedLines ((realPoints 4).erase p) f).card := by
  have h0 : (0 : Pt 4) ∉ (realPoints 4).erase p := fun h =>
    (mem_real4.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hb := hoggar_bound_violated (N := 4) (by norm_num) ((realPoints 4).erase p) h0 f hf
  rw [card_realPoints4_erase hp, card_flags_realPoints4_erase hp] at hb
  have e1 : ((2 : ℝ) ^ 4 - 1) * ((134 : ℕ) : ℝ) = 2010 := by norm_num
  have e2 : ((2 : ℝ) ^ 4 - 1) = 15 := by norm_num
  have e3 : ((2 : ℝ) ^ 4 - 2) * ((134 : ℕ) : ℝ) = 1876 := by norm_num
  have e4 : ((6 * 1540 : ℕ) : ℝ) = 9240 := by norm_num
  rw [e1, e2, e3, e4] at hb
  have hsq : Real.sqrt 2010 < 44.84 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hV : (1813 : ℝ) ≤ ((violated ((realPoints 4).erase p) f).card : ℝ) := by linarith
  have hV' : 1813 ≤ (violated ((realPoints 4).erase p) f).card := by exact_mod_cast hV
  have h6 := card_violated_le ((realPoints 4).erase p) h0 f
  omega

/-- An octad of `8` pairwise-anticommuting off-quadric poles (`qform = 1`) in `W(7,2)`. -/
structure OffQuadricOctad where
  /-- The 8 off-quadric poles of the octad. -/
  poles : Fin 8 → Pt 4
  off_q7p : ∀ i, qform (poles i) = 1
  anticomm : ∀ i j, i ≠ j → symp (poles i) (poles j) = 1

namespace OffQuadricOctad

/-- The unique 9th ovoid point (`∈ Q⁺(7,2)`) defined as the product (sum) of all 8 octad poles. -/
def center (O : OffQuadricOctad) : Pt 4 := ∑ i : Fin 8, O.poles i

/-- The `i`-th quadratic `W(5,2)` ("troily") `Q⁺(7,2) ∩ (O.poles i)⊥`. -/
def troily (O : OffQuadricOctad) (i : Fin 8) : Finset (Pt 4) :=
  TrialityResiduals.q7pPts.filter fun u => symp (O.poles i) u = 0

/-- Linear combination of the 8 octad poles indexed by a subset `S ⊆ Fin 8`. -/
def sumSub (O : OffQuadricOctad) (S : Finset (Fin 8)) : Pt 4 := ∑ i ∈ S, O.poles i

lemma symp_sum_right {N : ℕ} {ι : Type*} (u : Pt N) (S : Finset ι) (g : ι → Pt N) :
    symp u (∑ i ∈ S, g i) = ∑ i ∈ S, symp u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [symp_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, symp_add_right, ih, Finset.sum_insert ha]

lemma symp_pole_sumSub (O : OffQuadricOctad) (k : Fin 8) (S : Finset (Fin 8)) :
    symp (O.poles k) (O.sumSub S) = (((S.card - if k ∈ S then 1 else 0 : ℕ)) : ZMod 2) := by
  classical
  rw [sumSub, symp_sum_right]
  have hterm : ∀ i ∈ S, symp (O.poles k) (O.poles i) = if i = k then 0 else 1 := by
    intro i _
    by_cases hik : i = k
    · subst hik; simp [symp_self]
    · simp [hik, O.anticomm k i (Ne.symm hik)]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, ← Finset.add_sum_erase _ _ hk, ite_eq_left rfl, zero_add]
    have h1 : ∀ i ∈ S.erase k, (if i = k then (0 : ZMod 2) else 1) = 1 := fun i hi => by
      simp [(Finset.mem_erase.mp hi).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hk, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hk, Nat.sub_zero]
    have h1 : ∀ i ∈ S, (if i = k then (0 : ZMod 2) else 1) = 1 := fun i hi => by
      simp [show i ≠ k from fun h => hk (h ▸ hi)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma qform_sumSub (O : OffQuadricOctad) (S : Finset (Fin 8)) :
    qform (O.sumSub S) = (((S.card * (S.card + 1) / 2 : ℕ)) : ZMod 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sumSub, qform_zero]
  | insert a s ha ih =>
    have hsum : O.sumSub (insert a s) = O.poles a + O.sumSub s := by
      simp [sumSub, Finset.sum_insert ha]
    rw [hsum, qform_add, O.off_q7p a, ih, O.symp_pole_sumSub a s, ite_eq_right ha, Nat.sub_zero,
      Finset.card_insert_of_notMem ha]
    have hnat : (s.card + 1) * (s.card + 1 + 1) / 2 = 1 + s.card * (s.card + 1) / 2 + s.card := by
      have hev : Even (s.card * (s.card + 1)) := Nat.even_mul_succ_self s.card
      obtain ⟨m, hm⟩ := hev
      have h2 : (s.card + 1) * (s.card + 1 + 1) = 2 * (m + s.card + 1) := by linarith
      rw [h2, hm]; omega
    rw [hnat]; push_cast; ring

lemma symp_sumSub (O : OffQuadricOctad) (S T : Finset (Fin 8)) :
    symp (O.sumSub S) (O.sumSub T) = (((S.card * T.card - (S ∩ T).card : ℕ)) : ZMod 2) := by
  classical
  have hL : symp (O.sumSub S) (O.sumSub T) = ∑ i ∈ S, symp (O.poles i) (O.sumSub T) := by
    rw [symp_comm]
    conv_lhs => arg 2; unfold sumSub
    rw [symp_sum_right]
    refine Finset.sum_congr rfl fun i _ => symp_comm _ _
  rw [hL]
  have hterm : ∀ i ∈ S, symp (O.poles i) (O.sumSub T) =
      (((T.card - if i ∈ T then 1 else 0 : ℕ)) : ZMod 2) := fun i _ => O.symp_pole_sumSub i T
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  have hsub : ∀ i ∈ S, (if i ∈ T then 1 else 0) ≤ T.card := fun i _ => by
    split_ifs with h
    · exact Finset.card_pos.mpr ⟨i, h⟩
    · exact Nat.zero_le _
  have hadd : ∑ i ∈ S, (T.card - if i ∈ T then 1 else 0) + ∑ i ∈ S, (if i ∈ T then 1 else 0) =
      S.card * T.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ S, (T.card - if i ∈ T then 1 else 0) + (if i ∈ T then 1 else 0) = T.card :=
      fun i hi => Nat.sub_add_cancel (hsub i hi)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hinter : ∑ i ∈ S, (if i ∈ T then 1 else 0) = (S ∩ T).card := by
    rw [← Finset.card_filter]; congr 1
  rw [hinter] at hadd
  omega

lemma symp_pole_center (O : OffQuadricOctad) (k : Fin 8) : symp (O.poles k) O.center = 1 := by
  have h := O.symp_pole_sumSub k univ
  rw [show O.sumSub univ = O.center from rfl, Finset.card_univ, Fintype.card_fin, ite_eq_left (mem_univ k)] at h
  exact h.trans (by decide)

lemma center_mem_realPoints (O : OffQuadricOctad) : O.center ∈ realPoints 4 := by
  refine mem_real4.mpr ⟨?_, ?_⟩
  · intro h0
    have h := O.symp_pole_center 0
    rw [h0, symp_zero_right] at h
    exact absurd h (by decide)
  · have h := O.qform_sumSub univ
    rw [show O.sumSub univ = O.center from rfl, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (by decide)

lemma sumSub_add (O : OffQuadricOctad) (A B : Finset (Fin 8)) :
    O.sumSub A + O.sumSub B = O.sumSub (symmDiff A B) := by
  classical
  have h1 : O.sumSub A = (∑ i ∈ A \ B, O.poles i) + (∑ i ∈ A ∩ B, O.poles i) := by
    unfold sumSub; rw [← Finset.sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have h2 : O.sumSub B = (∑ i ∈ B \ A, O.poles i) + (∑ i ∈ A ∩ B, O.poles i) := by
    unfold sumSub; rw [Finset.inter_comm A B, ← Finset.sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
  have h3 : O.sumSub (symmDiff A B) = (∑ i ∈ A \ B, O.poles i) + (∑ i ∈ B \ A, O.poles i) := by
    unfold sumSub; rw [symmDiff_def, Finset.sup_eq_union, Finset.sum_union disjoint_sdiff_sdiff]
  rw [h1, h2, h3]
  calc ((∑ i ∈ A \ B, O.poles i) + ∑ i ∈ A ∩ B, O.poles i) +
          ((∑ i ∈ B \ A, O.poles i) + ∑ i ∈ A ∩ B, O.poles i)
      = (∑ i ∈ A \ B, O.poles i) + (∑ i ∈ B \ A, O.poles i) +
          ((∑ i ∈ A ∩ B, O.poles i) + ∑ i ∈ A ∩ B, O.poles i) := by abel
    _ = (∑ i ∈ A \ B, O.poles i) + (∑ i ∈ B \ A, O.poles i) := by rw [pt_add_self, add_zero]

lemma sumSub_inj (O : OffQuadricOctad) : Function.Injective O.sumSub := by
  classical
  intro S T hST
  set D := symmDiff S T
  have hD0 : O.sumSub D = 0 := by rw [← O.sumSub_add S T, hST, pt_add_self]
  by_contra hne
  have hDne : D ≠ ∅ := fun h => hne (symmDiff_eq_bot.mp h)
  have hall : ∀ k : Fin 8, (((D.card - if k ∈ D then 1 else 0 : ℕ)) : ZMod 2) = 0 := by
    intro k
    have h := O.symp_pole_sumSub k D
    rw [hD0, symp_zero_right] at h
    exact h.symm
  by_cases hfull : D = univ
  · have h := O.symp_pole_center 0
    have hc : O.sumSub D = O.center := by rw [hfull]; rfl
    rw [hc] at hD0
    rw [hD0, symp_zero_right] at h
    exact absurd h (by decide)
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hDne
    have hne_u : (univ \ D).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hfull
      ext x; simp only [mem_univ, iff_true]
      by_contra hx
      have : x ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hemp] at this; exact notMem_empty x this
    obtain ⟨l, hl⟩ := hne_u
    have hlD : l ∉ D := (mem_sdiff.mp hl).2
    have h1 := hall k; rw [ite_eq_left hk] at h1
    have h2 := hall l; rw [ite_eq_right hlD, Nat.sub_zero] at h2
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨k, hk⟩
    have e1 := ZMod.natCast_eq_zero_iff_even.mp h1
    have e2 := ZMod.natCast_eq_zero_iff_even.mp h2
    rw [Nat.even_iff] at e1 e2
    omega

lemma sumSub_surj (O : OffQuadricOctad) : Function.Surjective O.sumSub := by
  intro u
  have hcard : ((univ : Finset (Finset (Fin 8))).image O.sumSub).card = Fintype.card (Pt 4) := by
    rw [Finset.card_image_of_injective _ O.sumSub_inj, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, card_pt]
    norm_num
  have hu : u ∈ (univ : Finset (Finset (Fin 8))).image O.sumSub :=
    (Finset.eq_univ_of_card _ hcard) ▸ mem_univ u
  obtain ⟨S, _, hSu⟩ := mem_image.mp hu
  exact ⟨S, hSu⟩

/-- **Universal Octad Equivalence:** For EVERY octad `O` of 8 pairwise-anticommuting off-quadric
poles, the union of the flags of its 8 quadratic `W(5,2)` troilies equals **exact**
`flags (Q⁺(7,2) \ {O.center})` (`1,540` contexts, `134` observables). -/
theorem octad_troilies_flags_eq_erase (O : OffQuadricOctad) :
    (univ : Finset (Fin 8)).biUnion (fun i => flags (O.troily i)) =
      flags ((realPoints 4).erase O.center) := by
  classical
  ext ⟨u, v⟩
  simp only [mem_biUnion, mem_univ, true_and, mem_flags, troily, mem_filter,
    TrialityResiduals.mem_q7pPts, mem_erase]
  constructor
  · rintro ⟨i, ⟨huR, hiu⟩, ⟨hvR, hiv⟩, ⟨huvR, hiuv⟩, huv⟩
    refine ⟨⟨?_, huR⟩, ⟨?_, hvR⟩, ⟨?_, huvR⟩, huv⟩
    · intro h; rw [h, O.symp_pole_center i] at hiu; exact absurd hiu (by decide)
    · intro h; rw [h, O.symp_pole_center i] at hiv; exact absurd hiv (by decide)
    · intro h; rw [h, O.symp_pole_center i] at hiuv; exact absurd hiuv (by decide)
  · rintro ⟨⟨huC, huR⟩, ⟨hvC, hvR⟩, ⟨huvC, huvR⟩, huv⟩
    obtain ⟨S, rfl⟩ := O.sumSub_surj u
    obtain ⟨T, rfl⟩ := O.sumSub_surj v
    have hS0 : S ≠ ∅ := fun h => (mem_real4.mp huR).1 (by simp [sumSub, h])
    have hT0 : T ≠ ∅ := fun h => (mem_real4.mp hvR).1 (by simp [sumSub, h])
    have hSu : S ≠ univ := fun h => huC (by rw [h]; rfl)
    have hTu : T ≠ univ := fun h => hvC (by rw [h]; rfl)
    have hS_lt : S.card < 8 := by
      have hle : S.card ≤ 8 := by simpa using Finset.card_le_univ S
      by_contra h; exact hSu (Finset.eq_univ_of_card S (by simp; omega))
    have hT_lt : T.card < 8 := by
      have hle : T.card ≤ 8 := by simpa using Finset.card_le_univ T
      by_contra h; exact hTu (Finset.eq_univ_of_card T (by simp; omega))
    have hS_pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    have hT_pos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
    have hqS : (S.card * (S.card + 1) / 2) % 2 = 0 := by
      have hq := (mem_real4.mp huR).2
      rw [O.qform_sumSub S, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hq
      exact hq
    have hqT : (T.card * (T.card + 1) / 2) % 2 = 0 := by
      have hq := (mem_real4.mp hvR).2
      rw [O.qform_sumSub T, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hq
      exact hq
    have hS_cases : S.card = 3 ∨ S.card = 4 ∨ S.card = 7 := by
      interval_cases hc : S.card <;> norm_num at hqS <;> omega
    have hT_cases : T.card = 3 ∨ T.card = 4 ∨ T.card = 7 := by
      interval_cases hc : T.card <;> norm_num at hqT <;> omega
    have hcomm : (S.card * T.card - (S ∩ T).card) % 2 = 0 := by
      rw [O.symp_sumSub S T, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at huv
      exact huv
    have hzero_iff : ∀ (A : Finset (Fin 8)) (i : Fin 8),
        (A.card = 3 ∨ A.card = 4 ∨ A.card = 7) →
        (symp (O.poles i) (O.sumSub A) = 0 ↔ if A.card = 4 then i ∉ A else i ∈ A) := by
      intro A i hA
      rw [O.symp_pole_sumSub i A, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
      rcases hA with h | h | h <;> by_cases hi : i ∈ A <;> simp [h, hi]
    have hex : ∃ i : Fin 8, symp (O.poles i) (O.sumSub S) = 0 ∧ symp (O.poles i) (O.sumSub T) = 0 := by
      by_contra hnone
      push Not at hnone
      let ZS : Finset (Fin 8) := if S.card = 4 then univ \ S else S
      let ZT : Finset (Fin 8) := if T.card = 4 then univ \ T else T
      have hdisj : Disjoint ZS ZT := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        have h1 : symp (O.poles i) (O.sumSub S) = 0 := by
          rw [hzero_iff S i hS_cases]
          dsimp [ZS] at hiS; split_ifs at hiS ⊢
          · exact (mem_sdiff.mp hiS).2
          · exact hiS
        have h2 : symp (O.poles i) (O.sumSub T) = 0 := by
          rw [hzero_iff T i hT_cases]
          dsimp [ZT] at hiT; split_ifs at hiT ⊢
          · exact (mem_sdiff.mp hiT).2
          · exact hiT
        exact hnone i h1 h2
      have hZS_card : ZS.card = S.card := by
        dsimp [ZS]; split_ifs with h
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, h]
        · rfl
      have hZT_card : ZT.card = T.card := by
        dsimp [ZT]; split_ifs with h
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, h]
        · rfl
      have hle8 : ZS.card + ZT.card ≤ 8 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp)
      rcases hS_cases with hS3 | hS4 | hS7 <;> rcases hT_cases with hT3 | hT4 | hT7
      · have hST0 : (S ∩ T).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
          simpa [ZS, ZT, hS3, hT3] using hdisj
        rw [hS3, hT3, hST0] at hcomm; norm_num at hcomm
      · have hsub : S ⊆ T := by
          intro x hx
          by_contra hxT
          exact Finset.disjoint_left.mp hdisj (by simpa [ZS, hS3] using hx)
            (by simpa [ZT, hT4] using mem_sdiff.mpr ⟨mem_univ x, hxT⟩)
        have hST3 : (S ∩ T).card = 3 := by rw [Finset.inter_eq_left.mpr hsub, hS3]
        rw [hS3, hT4, hST3] at hcomm; norm_num at hcomm
      · omega
      · have hsub : T ⊆ S := by
          intro x hx
          by_contra hxS
          exact Finset.disjoint_left.mp hdisj
            (by simpa [ZS, hS4] using mem_sdiff.mpr ⟨mem_univ x, hxS⟩)
            (by simpa [ZT, hT3] using hx)
        have hST3 : (S ∩ T).card = 3 := by rw [Finset.inter_eq_right.mpr hsub, hT3]
        rw [hS4, hT3, hST3] at hcomm; norm_num at hcomm
      · have hST_disj : Disjoint S T := by
          have hu : (univ \ S) ∪ (univ \ T) = univ :=
            Finset.eq_univ_of_card _ (by
              rw [Finset.card_union_of_disjoint (by simpa [ZS, ZT, hS4, hT4] using hdisj),
                Finset.card_sdiff_of_subset (Finset.subset_univ S),
                Finset.card_sdiff_of_subset (Finset.subset_univ T),
                Finset.card_univ, Fintype.card_fin, hS4, hT4])
          rw [Finset.disjoint_left]
          intro x hxS hxT
          have hx : x ∈ (univ \ S) ∪ (univ \ T) := by rw [hu]; exact mem_univ x
          rcases mem_union.mp hx with h | h
          · exact (mem_sdiff.mp h).2 hxS
          · exact (mem_sdiff.mp h).2 hxT
        have hST_u : S ∪ T = univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hST_disj, hS4, hT4]; simp)
        apply huvC
        change O.sumSub S + O.sumSub T = O.sumSub univ
        rw [← hST_u, sumSub, sumSub, sumSub, Finset.sum_union hST_disj]
      · omega
      · omega
      · omega
      · omega
    obtain ⟨i, hiu, hiv⟩ := hex
    refine ⟨i, ⟨huR, hiu⟩, ⟨hvR, hiv⟩, ⟨huvR, ?_⟩, huv⟩
    rw [symp_add_right, hiu, hiv, add_zero]

/-- **Universal Lower Bound for Every Octad of 8 Troilies (`≥ 303`):**
Every assignment to the union of any 8 off-quadric troilies violates at least `303` of its `1,540` contexts. -/
theorem octad_troilies_ge_303 (O : OffQuadricOctad) (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ (realPoints 4).erase O.center, f u = 1 ∨ f u = -1) :
    303 ≤ (((univ : Finset (Fin 8)).biUnion (fun i => flags (O.troily i))).filter
      (fun p => f p.1 * f p.2 * f (p.1 + p.2) ≠ lineSign p.1 p.2) |>.image lineOf).card := by
  rw [O.octad_troilies_flags_eq_erase]
  exact single_point_deletion_ge_303 O.center_mem_realPoints f hf

end OffQuadricOctad

/-! #### Concrete Instantiation: Metod Saniga's Octad (`octad-of-troilies2.pdf`) & `308` Witness -/

/-- Codes of Metod Saniga's 8 off-quadric poles: `IIIY, ZZYZ, XZYZ, IYZX, IYXX, IXYZ, IYIZ, IIYX`. -/
def metodOctadCodes : Fin 8 → ℕ := ![17, 242, 122, 101, 71, 54, 84, 35]

/-- Bitmask of `Q⁺(7,2) \ {YZYZ}` (`134` points, `1,540` lines). -/
def octadUnionMask : ℕ := 0x92693cc35aa5f00f6699cc33aa5500ff6969c3c3a5a50f0f999933335555fffe

/-- Attaining `308`-violation witness (`315 - 7 = 308`) on `Q⁺(7,2) \ {YZYZ}`. -/
def octadOptNeg : ℕ := 0x120100c000a0000000880000000000000000808080800808808020204040fe00

private lemma qform_ptOfCode4_eq (z : ℕ) :
    qform (ptOfCode 4 z) = ((common z 0 z 4 4 : ℕ) : ZMod 2) := by
  rw [qform, dot_eq_ycount, ycount_ptOfCode]

/-- Metod Saniga's concrete `OffQuadricOctad` from `octad-of-troilies2.pdf`. -/
def metodOctad : OffQuadricOctad where
  poles i := ptOfCode 4 (metodOctadCodes i)
  off_q7p i := by
    fin_cases i <;> rw [qform_ptOfCode4_eq] <;> decide
  anticomm i j hij := by
    have hnot : commB 4 (metodOctadCodes i) (metodOctadCodes j) = false := by
      revert hij; fin_cases i <;> fin_cases j <;> decide
    rcases zmod2_cases (symp (ptOfCode 4 (metodOctadCodes i)) (ptOfCode 4 (metodOctadCodes j))) with h0 | h1
    · have hc := (symp_ptOfCode_eq_zero 4 (metodOctadCodes i) (metodOctadCodes j)).mp h0
      rw [hnot] at hc; exact absurd hc (by decide)
    · exact h1

lemma metodOctad_center_eq : metodOctad.center = ptOfCode 4 250 := by
  unfold OffQuadricOctad.center metodOctad metodOctadCodes
  rw [Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  repeat rw [← ptOfCode_xor]
  rfl

/-- Depth-16 blocked 256-step sum matching `loop f 256` without deep kernel recursion. -/
private def loop256 (f : ℕ → ℕ) : ℕ := loop (block f 16) 16

private lemma loop256_eq (f : ℕ → ℕ) : loop f 256 = loop256 f := loop_blocks f 16 16

lemma cfg_octadUnionMask_eq : cfg 4 octadUnionMask = (realPoints 4).erase (ptOfCode 4 250) := by
  have hq : cfg 4 TrialityResiduals.q7plusMask = realPoints 4 := TrialityResiduals.cfg_q7plus_eq
  rw [← hq]
  have hxor : octadUnionMask = TrialityResiduals.q7plusMask ^^^ (2 ^ 250) := by decide
  have h250 : TrialityResiduals.q7plusMask.testBit 250 = true := by decide
  have hcode : ∀ z < 256, octadUnionMask.testBit z = true ↔
      TrialityResiduals.q7plusMask.testBit z = true ∧ z ≠ 250 := by
    intro z _
    rw [hxor, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hz : z = 250
    · subst hz; simp [h250]
    · have hne : (250 = z) ↔ False := by simp [Ne.symm hz]
      simp [hz, hne]
  ext u
  constructor
  · intro hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    obtain ⟨hzlt, hzbit⟩ := mem_codes.mp hz
    obtain ⟨hqbit, hzne⟩ := (hcode z hzlt).mp hzbit
    refine mem_erase.mpr ⟨fun heq => hzne (ptOfCode_inj hzlt (by norm_num) heq), ?_⟩
    exact mem_image.mpr ⟨z, mem_codes.mpr ⟨hzlt, hqbit⟩, rfl⟩
  · intro hu
    obtain ⟨hne, huq⟩ := mem_erase.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp huq
    obtain ⟨hzlt, hqbit⟩ := mem_codes.mp hz
    have hzne : z ≠ 250 := fun h => hne (by rw [h])
    exact mem_image.mpr ⟨z, mem_codes.mpr ⟨hzlt, (hcode z hzlt).mpr ⟨hqbit, hzne⟩⟩, rfl⟩

private lemma octad_opt_vb :
    let r := fastViolRow 10 4 octadUnionMask octadOptNeg
    loop (fun j => r (0 * 16 + j)) 16 = 210 ∧
    loop (fun j => r (1 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (2 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (3 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (4 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (5 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (6 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (7 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (8 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (9 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (10 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (11 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (12 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (13 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (14 * 16 + j)) 16 = 110 ∧
    loop (fun j => r (15 * 16 + j)) 16 = 98 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Theorem 26(a) — Sharp Bracket `303 ≤ d(⋃_{i=1}^8 W_i(5,2)) ≤ 308`:**
On Metod Saniga's octad of 8 quadratic `W(5,2)` troilies (`= Q⁺(7,2) \ {YZYZ}`, `134` observables,
`1,540` contexts), every `±1` assignment violates at least `303` contexts, and `octadOptNeg`
attains `308` violations. -/
theorem octad_troilies_bounds_303_308 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ (realPoints 4).erase metodOctad.center, f u = 1 ∨ f u = -1) →
      303 ≤ (violatedLines ((realPoints 4).erase metodOctad.center) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines ((realPoints 4).erase metodOctad.center) f).card = 308) := by
  refine ⟨fun f hf => single_point_deletion_ge_303 metodOctad.center_mem_realPoints f hf, ?_⟩
  rw [metodOctad_center_eq, ← cfg_octadUnionMask_eq]
  let f : Pt 4 → ℝ := fun u => ((sgnOf 4 octadOptNeg u : ℤ) : ℝ)
  refine ⟨f, sgnOf_values 4 octadOptNeg, ?_⟩
  have hv : (violated (cfg 4 octadUnionMask) f).card = 6 * 308 := by
    have h := loop_blocks (fastViolRow 10 4 octadUnionMask octadOptNeg) 16 16
    rcases octad_opt_vb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    rw [loop_sixteen] at h
    dsimp [block] at h
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at h
    have e : (2 : ℕ) ^ (2 * 4) = 16 * 16 := by norm_num
    rw [card_violated_cfg_fast (b := 10) (N := 4) (by norm_num) (by norm_num), e]
    exact h.trans (by norm_num)
  have h6 := card_violated_eq_six (cfg 4 octadUnionMask) (zero_not_mem_cfg (by decide)) f
  omega

/-- Per-row multiplicity flag counter on `Q⁺(7,2) \ {YZYZ}` across the 8 troilies,
pre-filtering the poles commuting with `z` outside the inner loop. -/
private def octadMultRow (k z : ℕ) : ℕ :=
  if octadUnionMask.testBit z then
    let polesZ : List ℕ := ([17, 242, 122, 101, 71, 54, 84, 35] : List ℕ).filter (fun p => commB 4 p z)
    loop256 (fun w =>
      if flagB 4 octadUnionMask z w then
        if polesZ.countP (fun p => commB 4 p w) == k then 1 else 0
      else 0)
  else 0

private lemma octad_mult1_lo :
    let r := octadMultRow 1
    loop (fun j => r (0 * 16 + j)) 16 = 588 ∧
    loop (fun j => r (1 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (2 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (3 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (4 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (5 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (6 * 16 + j)) 16 = 336 ∧
    loop (fun j => r (7 * 16 + j)) 16 = 336 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma octad_mult1_hi :
    let r := octadMultRow 1
    loop (fun j => r (8 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (9 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (10 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (11 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (12 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (13 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (14 * 16 + j)) 16 = 276 ∧
    loop (fun j => r (15 * 16 + j)) 16 = 168 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma octad_mult2_lo :
    let r := octadMultRow 2
    loop (fun j => r (0 * 16 + j)) 16 = 252 ∧
    loop (fun j => r (1 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (2 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (3 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (4 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (5 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (6 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (7 * 16 + j)) 16 = 144 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma octad_mult2_hi :
    let r := octadMultRow 2
    loop (fun j => r (8 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (9 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (10 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (11 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (12 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (13 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (14 * 16 + j)) 16 = 144 ∧
    loop (fun j => r (15 * 16 + j)) 16 = 252 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma octad_mult3_lo :
    let r := octadMultRow 3
    loop (fun j => r (0 * 16 + j)) 16 = 196 ∧
    loop (fun j => r (1 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (2 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (3 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (4 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (5 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (6 * 16 + j)) 16 = 72 ∧
    loop (fun j => r (7 * 16 + j)) 16 = 72 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma octad_mult3_hi :
    let r := octadMultRow 3
    loop (fun j => r (8 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (9 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (10 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (11 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (12 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (13 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (14 * 16 + j)) 16 = 132 ∧
    loop (fun j => r (15 * 16 + j)) 16 = 56 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma countP_filter_eq {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter p).countP q = l.countP (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.countP_cons, hp, ih]

/-- Exact multiplicity distribution `(1: 840, 2: 420, 3: 280)` across the 8 troilies on `Q⁺(7,2) \ {YZYZ}`
(counted on flags: `6 * 840 = 5,040`, `6 * 420 = 2,520`, `6 * 280 = 1,680`). -/
theorem metodOctad_multiplicity_counts :
    let poles : List ℕ := [17, 242, 122, 101, 71, 54, 84, 35]
    let m (z w : ℕ) : ℕ := poles.countP fun p => commB 4 p z && commB 4 p w
    let countFlags (k : ℕ) : ℕ :=
      loop (fun z => if octadUnionMask.testBit z then
        loop (fun w => if flagB 4 octadUnionMask z w && (m z w == k) then 1 else 0) 256 else 0) 256
    countFlags 1 = 6 * 840 ∧ countFlags 2 = 6 * 420 ∧ countFlags 3 = 6 * 280 := by
  have hrow : ∀ k z, (if octadUnionMask.testBit z then
      loop (fun w => if flagB 4 octadUnionMask z w &&
        (([17, 242, 122, 101, 71, 54, 84, 35].countP fun p => commB 4 p z && commB 4 p w) == k) then 1 else 0) 256
      else 0) = octadMultRow k z := by
    intro k z
    unfold octadMultRow
    split_ifs
    · rw [← loop256_eq]
      refine loop_congr fun w _ => ?_
      rw [countP_filter_eq]
      cases flagB 4 octadUnionMask z w <;> simp
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · change loop _ 256 = 6 * 840
    rw [loop_congr fun z _ => hrow 1 z, loop_blocks (octadMultRow 1) 16 16, loop_sixteen]
    rcases octad_mult1_lo with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rcases octad_mult1_hi with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
    dsimp [block]; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · change loop _ 256 = 6 * 420
    rw [loop_congr fun z _ => hrow 2 z, loop_blocks (octadMultRow 2) 16 16, loop_sixteen]
    rcases octad_mult2_lo with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rcases octad_mult2_hi with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
    dsimp [block]; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · change loop _ 256 = 6 * 280
    rw [loop_congr fun z _ => hrow 3 z, loop_blocks (octadMultRow 3) 16 16, loop_sixteen]
    rcases octad_mult3_lo with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rcases octad_mult3_hi with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
    dsimp [block]; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-! ### Part 2. Universal `Cl_9` Clifford Operator Norm Bound (`|⟨v, A_D v⟩| ≤ 15`) -/

section CliffordNorm

private noncomputable def quadFormC (M : Matrix (Vec 4) (Vec 4) ℂ) (v : Vec 4 → ℂ) : ℂ :=
  ∑ x : Vec 4, star (v x) * (M *ᵥ v) x

private lemma quadFormC_add (M N : Matrix (Vec 4) (Vec 4) ℂ) (v : Vec 4 → ℂ) :
    quadFormC (M + N) v = quadFormC M v + quadFormC N v := by
  simp only [quadFormC, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma quadFormC_smul (c : ℂ) (M : Matrix (Vec 4) (Vec 4) ℂ) (v : Vec 4 → ℂ) :
    quadFormC (c • M) v = c * quadFormC M v := by
  simp only [quadFormC, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma quadFormC_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Vec 4) (Vec 4) ℂ)
    (v : Vec 4 → ℂ) :
    quadFormC (∑ i ∈ s, M i) v = ∑ i ∈ s, quadFormC (M i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadFormC]
  | insert a t ha ih => rw [Finset.sum_insert ha, quadFormC_add, ih, Finset.sum_insert ha]

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [mul_comm, show star z = starRingEnd ℂ z from rfl, Complex.mul_conj]

private lemma quadFormC_one (v : Vec 4 → ℂ) (hv : ∑ x : Vec 4, Complex.normSq (v x) = 1) :
    quadFormC 1 v = 1 := by
  simp only [quadFormC, Matrix.one_mulVec]
  rw [Finset.sum_congr rfl (fun x _ => star_mul_self_eq_normSq (v x)), ← Complex.ofReal_sum, hv,
    Complex.ofReal_one]

private lemma quadFormC_conjTranspose_mul_self (B : Matrix (Vec 4) (Vec 4) ℂ) (v : Vec 4 → ℂ) :
    quadFormC (Bᴴ * B) v = ((∑ y : Vec 4, Complex.normSq ((B *ᵥ v) y) : ℝ) : ℂ) := by
  unfold quadFormC
  set w : Vec 4 → ℂ := B *ᵥ v
  have hmv : (Bᴴ * B) *ᵥ v = Bᴴ *ᵥ w := by rw [Matrix.mulVec_mulVec]
  rw [hmv]
  have hl : ∑ x : Vec 4, star (v x) * (Bᴴ *ᵥ w) x = ∑ y : Vec 4, star (w y) * w y := by
    have hlhs : ∑ x : Vec 4, star (v x) * (Bᴴ *ᵥ w) x =
        ∑ x : Vec 4, ∑ y : Vec 4, star (v x) * (star (B y x) * w y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mulVec, dotProduct, conjTranspose_apply, Finset.mul_sum]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hwy : star (w y) = ∑ x : Vec 4, star (B y x) * star (v x) := by
      simp only [w, mulVec, dotProduct, star_sum, star_mul']
    rw [hwy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hl, Finset.sum_congr rfl (fun y _ => star_mul_self_eq_normSq (w y)), Complex.ofReal_sum]

private lemma quadFormC_hermitian_im {M : Matrix (Vec 4) (Vec 4) ℂ} (hM : M.IsHermitian)
    (v : Vec 4 → ℂ) : (quadFormC M v).im = 0 := by
  have hconj : star (quadFormC M v) = quadFormC M v := by
    simp only [quadFormC, mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hxy : star (M x y) = M y x := by
      have := congrFun (congrFun hM.eq y) x
      simpa [conjTranspose_apply] using this
    rw [hxy]; ring
  exact Complex.conj_eq_iff_im.mp hconj

private lemma quadFormC_abs_re_le_of_sq_eq {M : Matrix (Vec 4) (Vec 4) ℂ} (hM : M.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hsq : M * M = ((c ^ 2 : ℝ) : ℂ) • 1)
    (v : Vec 4 → ℂ) (hv : ∑ x : Vec 4, Complex.normSq (v x) = 1) :
    |(quadFormC M v).re| ≤ c := by
  have h1 : quadFormC (Mᴴ * M) v = ((c ^ 2 : ℝ) : ℂ) := by
    rw [hM.eq, hsq, quadFormC_smul, quadFormC_one v hv, mul_one]
  have hnorm : ∑ y : Vec 4, Complex.normSq ((M *ᵥ v) y) = c ^ 2 := by
    rw [quadFormC_conjTranspose_mul_self] at h1
    exact Complex.ofReal_injective h1
  have hcs : Complex.normSq (quadFormC M v) ≤
      (∑ x : Vec 4, Complex.normSq (v x)) * (∑ x : Vec 4, Complex.normSq ((M *ᵥ v) x)) := by
    have hnorm_le : ‖quadFormC M v‖ ≤ ∑ x : Vec 4, ‖v x‖ * ‖(M *ᵥ v) x‖ := by
      calc ‖quadFormC M v‖ ≤ ∑ x : Vec 4, ‖star (v x) * (M *ᵥ v) x‖ := norm_sum_le _ _
        _ = ∑ x : Vec 4, ‖v x‖ * ‖(M *ᵥ v) x‖ := by
            refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have hsq1 : (∑ x : Vec 4, ‖v x‖ * ‖(M *ᵥ v) x‖) ^ 2 ≤
        (∑ x : Vec 4, ‖v x‖ ^ 2) * (∑ x : Vec 4, ‖(M *ᵥ v) x‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => ‖v x‖) (fun x => ‖(M *ᵥ v) x‖)
    have hnormSq_eq : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => Complex.normSq_eq_norm_sq z
    simp_rw [hnormSq_eq]
    calc ‖quadFormC M v‖ ^ 2 ≤ (∑ x : Vec 4, ‖v x‖ * ‖(M *ᵥ v) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ _ := hsq1
  rw [hv, hnorm, one_mul, Complex.normSq_apply, quadFormC_hermitian_im hM v] at hcs
  have hre2 : (quadFormC M v).re ^ 2 ≤ c ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq hre2 hc

private lemma tau_anticomm_eq_I_mul {N : ℕ} {u v : Pt N} (h : symp u v = 1) :
    tau u v = Complex.I * (((-Complex.I * tau u v).re : ℝ) : ℂ) ∧
    ((-Complex.I * tau u v).re = 1 ∨ (-Complex.I * tau u v).re = -1) := by
  have hsq : tau u v ^ 2 = -1 := by rw [tau_sq, h, eps_one]
  have hcases : tau u v = Complex.I ∨ tau u v = -Complex.I := by
    have h0 : (tau u v - Complex.I) * (tau u v + Complex.I) = 0 := by
      calc (tau u v - Complex.I) * (tau u v + Complex.I) = tau u v ^ 2 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hsq, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hcases with hI | hmI
  · rw [hI]; refine ⟨by simp, Or.inl (by simp)⟩
  · rw [hmI]; refine ⟨by simp, Or.inr (by simp)⟩

/-- For any `9` pairwise-anticommuting 4-qubit observables `P : Fin 9 → Pt 4`, the operator
`A_P = ∑ i, f(P i) P_{P i}` satisfies `A_P² = 9 · I`, hence `|⟨v, A_P v⟩| ≤ 3`. -/
lemma clifford_oneform_norm_le_3 (P : Fin 9 → Pt 4)
    (hanti : ∀ i j, i ≠ j → symp (P i) (P j) = 1)
    (f : Pt 4 → ℝ) (hf : ∀ i, f (P i) = 1 ∨ f (P i) = -1)
    (v : Vec 4 → ℂ) (hv : ∑ x : Vec 4, Complex.normSq (v x) = 1) :
    |(quadFormC (∑ i : Fin 9, ((f (P i) : ℝ) : ℂ) • pauli (P i)) v).re| ≤ 3 := by
  set M : Matrix (Vec 4) (Vec 4) ℂ := ∑ i : Fin 9, ((f (P i) : ℝ) : ℂ) • pauli (P i)
  have hM : M.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, (pauli_isHermitian (P i)).eq]; simp
  have hsq : M * M = (((3 : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Finset.sum_mul_sum]
    have hsplit : ∀ i : Fin 9,
        ∑ j : Fin 9, (((f (P i) : ℝ) : ℂ) • pauli (P i)) * (((f (P j) : ℝ) : ℂ) • pauli (P j)) =
        (1 : Matrix (Vec 4) (Vec 4) ℂ) +
        ∑ j ∈ univ.erase i, (((f (P i) : ℝ) : ℂ) * ((f (P j) : ℝ) : ℂ)) • (pauli (P i) * pauli (P j)) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      congr 1
      · rw [Matrix.smul_mul, Matrix.mul_smul, pauli_mul_self, smul_smul]
        rcases hf i with h | h <;> simp [h]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ _i : Fin 9, (1 : Matrix (Vec 4) (Vec 4) ℂ) = (((3 : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext x y; by_cases hxy : x = y <;> simp [hxy]; norm_num
    have hoff : ∑ i : Fin 9, ∑ j ∈ univ.erase i,
        (((f (P i) : ℝ) : ℂ) * ((f (P j) : ℝ) : ℂ)) • (pauli (P i) * pauli (P j)) = 0 := by
      have hsig : ∑ i : Fin 9, ∑ j ∈ univ.erase i,
            (((f (P i) : ℝ) : ℂ) * ((f (P j) : ℝ) : ℂ)) • (pauli (P i) * pauli (P j)) =
          ∑ p ∈ (univ : Finset (Fin 9)).sigma (fun i => univ.erase i),
            (((f (P p.1) : ℝ) : ℂ) * ((f (P p.2) : ℝ) : ℂ)) • (pauli (P p.1) * pauli (P p.2)) :=
        (Finset.sum_sigma (univ : Finset (Fin 9)) (fun i => univ.erase i)
          (fun p => (((f (P p.1) : ℝ) : ℂ) * ((f (P p.2) : ℝ) : ℂ)) • (pauli (P p.1) * pauli (P p.2)))).symm
      rw [hsig]
      refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        have hij : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
        have hcomm : pauli (P j) * pauli (P i) = -(pauli (P i) * pauli (P j)) := by
          rw [pauli_comm (P i) (P j), hanti i j (Ne.symm hij), eps_one, neg_one_smul]
        simp only [hcomm, smul_neg]
        rw [mul_comm ((f (P j) : ℝ) : ℂ), add_neg_cancel]
      · intro ⟨i, j⟩ hp _ hfix
        exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1 (congrArg Sigma.fst hfix)
      · intro ⟨i, j⟩ hp
        have hij : j ≠ i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
        exact Finset.mem_sigma.mpr ⟨mem_univ j, Finset.mem_erase.mpr ⟨Ne.symm hij, mem_univ i⟩⟩
      · intro ⟨i, j⟩ _; rfl
    rw [hdiag, hoff, add_zero]
  exact quadFormC_abs_re_le_of_sq_eq hM (by norm_num) hsq v hv

private lemma clifford_twoform_anti (P : Fin 9 → Pt 4)
    (hanti : ∀ i j, i ≠ j → symp (P i) (P j) = 1)
    (U : Matrix (Fin 9) (Fin 9) ℂ) (hU_mul : Uᴴ * U = 1) (a : Fin 9) :
    let B : Matrix (Vec 4) (Vec 4) ℂ := ∑ j : Fin 9, U j a • pauli (P j)
    Bᴴ * B + B * Bᴴ = (2 : ℂ) • 1 := by
  intro B
  have hBh : Bᴴ = ∑ j : Fin 9, star (U j a) • pauli (P j) := by
    simp only [B, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (pauli_isHermitian _).eq]
  rw [hBh]
  simp only [B, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.sum_add_distrib]
  have hstep : ∑ j : Fin 9,
      ((∑ k : Fin 9, (U k a * star (U j a)) • (pauli (P j) * pauli (P k))) +
       (∑ k : Fin 9, (star (U k a) * U j a) • (pauli (P j) * pauli (P k)))) =
      ∑ j : Fin 9,
      ((2 * (star (U j a) * U j a)) • (1 : Matrix (Vec 4) (Vec 4) ℂ) +
       ∑ k ∈ univ.erase j, ((U k a * star (U j a)) • (pauli (P j) * pauli (P k)) +
         (star (U k a) * U j a) • (pauli (P j) * pauli (P k)))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (mem_univ j), pauli_mul_self]
    congr 1; rw [mul_comm (U j a), ← add_smul]; ring_nf
  rw [hstep, Finset.sum_add_distrib]
  have hdiag : ∑ j : Fin 9, (2 * (star (U j a) * U j a)) • (1 : Matrix (Vec 4) (Vec 4) ℂ) = (2 : ℂ) • 1 := by
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    have hcol : ∑ j : Fin 9, star (U j a) * U j a = 1 := by
      have := congrFun (congrFun hU_mul a) a
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    rw [hcol, mul_one]
  have hoff : ∑ j : Fin 9, ∑ k ∈ univ.erase j,
      ((U k a * star (U j a)) • (pauli (P j) * pauli (P k)) +
        (star (U k a) * U j a) • (pauli (P j) * pauli (P k))) = 0 := by
    have hsig : ∑ j : Fin 9, ∑ k ∈ univ.erase j,
          ((U k a * star (U j a)) • (pauli (P j) * pauli (P k)) +
            (star (U k a) * U j a) • (pauli (P j) * pauli (P k))) =
        ∑ q ∈ (univ : Finset (Fin 9)).sigma (fun j => univ.erase j),
          ((U q.2 a * star (U q.1 a)) • (pauli (P q.1) * pauli (P q.2)) +
            (star (U q.2 a) * U q.1 a) • (pauli (P q.1) * pauli (P q.2))) :=
      (Finset.sum_sigma (univ : Finset (Fin 9)) (fun j => univ.erase j)
        (fun q => (U q.2 a * star (U q.1 a)) • (pauli (P q.1) * pauli (P q.2)) +
          (star (U q.2 a) * U q.1 a) • (pauli (P q.1) * pauli (P q.2)))).symm
    rw [hsig]
    refine Finset.sum_involution (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨j, k⟩ hq
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
      have hc : pauli (P k) * pauli (P j) = -(pauli (P j) * pauli (P k)) := by
        rw [pauli_comm (P j) (P k), hanti j k (Ne.symm hkj), eps_one, neg_one_smul]
      simp only [hc, smul_neg]
      rw [mul_comm (U j a) (star (U k a)), mul_comm (star (U j a)) (U k a)]
      abel
    · intro ⟨j, k⟩ hq _ hfix
      exact (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1 (congrArg Sigma.fst hfix)
    · intro ⟨j, k⟩ hq
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
      exact Finset.mem_sigma.mpr ⟨mem_univ k, Finset.mem_erase.mpr ⟨Ne.symm hkj, mem_univ j⟩⟩
    · intro _ _; rfl
  rw [hdiag, hoff, add_zero]

set_option maxHeartbeats 400000 in
private lemma clifford_twoform_op_decomp (P : Fin 9 → Pt 4)
    (hanti : ∀ i j, i ≠ j → symp (P i) (P j) = 1)
    (f : Pt 4 → ℝ)
    (H : Matrix (Fin 9) (Fin 9) ℂ) (μ : Fin 9 → ℝ) (U : Matrix (Fin 9) (Fin 9) ℂ)
    (hU_spec : H = U * diagonal (fun a => ((μ a : ℝ) : ℂ)) * Uᴴ)
    (hH_diag : ∀ j : Fin 9, H j j = 0)
    (hH_skew : ∀ j k : Fin 9, H k j = -H j k)
    (hH_lt : ∀ j k : Fin 9, j < k →
      H j k = Complex.I * (((f (P j + P k) : ℝ) : ℂ) * (((-Complex.I * tau (P j) (P k)).re : ℝ) : ℂ))) :
    let B : Fin 9 → Matrix (Vec 4) (Vec 4) ℂ := fun a => ∑ j : Fin 9, U j a • pauli (P j)
    ∑ a : Fin 9, ((μ a : ℝ) : ℂ) • ((B a)ᴴ * B a) =
      (2 : ℂ) • ∑ p ∈ (univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2),
        ((f (P p.1 + P p.2) : ℝ) : ℂ) • pauli (P p.1 + P p.2) := by
  classical
  intro B
  have hstep1 : ∑ a : Fin 9, ((μ a : ℝ) : ℂ) • ((B a)ᴴ * B a) =
      ∑ j : Fin 9, ∑ k : Fin 9, H k j • (pauli (P j) * pauli (P k)) := by
    have hexp : ∀ a : Fin 9, ((μ a : ℝ) : ℂ) • ((B a)ᴴ * B a) =
        ∑ j : Fin 9, ∑ k : Fin 9, (U k a * ((μ a : ℝ) : ℂ) * star (U j a)) • (pauli (P j) * pauli (P k)) := by
      intro a
      have hBh : (B a)ᴴ = ∑ j : Fin 9, star (U j a) • pauli (P j) := by
        simp only [B, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (pauli_isHermitian _).eq]
      rw [hBh, Finset.sum_mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]; congr 1; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have hkj := congrFun (congrFun hU_spec k) j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Matrix.conjTranspose_apply, mem_univ, ↓reduceIte] at hkj
    exact hkj.symm
  rw [hstep1, ← Finset.sum_product']
  set Pset : Finset (Fin 9 × Fin 9) := univ
  have hsplit : Pset = (Pset.filter fun p => p.1 < p.2) ∪
      ((Pset.filter fun p => p.2 < p.1) ∪ (Pset.filter fun p => p.1 = p.2)) := by
    ext ⟨j, k⟩; simp only [Pset, mem_union, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy j k with h | h | h <;> simp [h]
  have hd1 : Disjoint (Pset.filter fun p => p.2 < p.1) (Pset.filter fun p => p.1 = p.2) := by
    rw [Finset.disjoint_left]; intro p h1 h2; exact ne_of_lt (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm
  have hd2 : Disjoint (Pset.filter fun p => p.1 < p.2)
      ((Pset.filter fun p => p.2 < p.1) ∪ (Pset.filter fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h23
    rcases mem_union.mp h23 with h2 | h3
    · exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    · exact ne_of_lt (mem_filter.mp h1).2 (mem_filter.mp h3).2
  have hLHS_prod : (univ : Finset (Fin 9)) ×ˢ (univ : Finset (Fin 9)) = Pset := rfl
  rw [hLHS_prod]
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hsum_eq : ∑ p ∈ Pset.filter (fun p => p.1 = p.2), H p.2 p.1 • (pauli (P p.1) * pauli (P p.2)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(mem_filter.mp hp).2, hH_diag, zero_smul]
  have hsum_gt : ∑ p ∈ Pset.filter (fun p => p.2 < p.1), H p.2 p.1 • (pauli (P p.1) * pauli (P p.2)) =
      ∑ p ∈ Pset.filter (fun p => p.1 < p.2), H p.1 p.2 • (pauli (P p.2) * pauli (P p.1)) := by
    refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro ⟨a, b⟩ _; rfl
    · intro ⟨a, b⟩ _; rfl
    · intro ⟨a, b⟩ _; rfl
  rw [hsum_eq, add_zero, hsum_gt, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr (by ext p; simp only [Pset, mem_filter, mem_univ, true_and]) fun p hp => ?_
  have hlt : p.1 < p.2 := (mem_filter.mp hp).2
  have hne : p.1 ≠ p.2 := ne_of_lt hlt
  have hcomm : pauli (P p.2) * pauli (P p.1) = -(pauli (P p.1) * pauli (P p.2)) := by
    rw [pauli_comm (P p.1) (P p.2), hanti p.1 p.2 hne, eps_one, neg_one_smul]
  rw [hcomm, smul_neg, hH_skew p.1 p.2, ← neg_smul, ← add_smul, pauli_mul, smul_smul, smul_smul]
  congr 1
  have ht := tau_anticomm_eq_I_mul (hanti p.1 p.2 hne)
  rw [hH_lt p.1 p.2 hlt]
  set fx : ℂ := ((f (P p.1 + P p.2) : ℝ) : ℂ)
  set tx : ℂ := (((-Complex.I * tau (P p.1) (P p.2)).re : ℝ) : ℂ)
  have htsq : tx ^ 2 = 1 := by
    dsimp [tx]
    rcases ht.2 with h1 | h1 <;> (rw [h1]; norm_num)
  rw [show tau (P p.1) (P p.2) = Complex.I * tx from ht.1]
  calc (-(Complex.I * (fx * tx)) + -(Complex.I * (fx * tx))) * (Complex.I * tx)
      = -2 * (Complex.I ^ 2) * fx * (tx ^ 2) := by ring
    _ = 2 * fx := by rw [Complex.I_sq, htsq]; ring

/-- **Universal `Cl_9` Two-Form Norm Bound (`≤ 12`):**
For ANY `9` pairwise-anticommuting observables `P : Fin 9 → Pt 4`, every `±1` assignment `f`, and
every unit vector `v ∈ ℂ¹⁶`,
`|(⟪v, (∑_{i < j} f(P_i + P_j) P_{P_i + P_j}) v⟫_ℂ).re| ≤ 12`. -/
theorem clifford_twoform_norm_le_12 (P : Fin 9 → Pt 4)
    (hanti : ∀ i j, i ≠ j → symp (P i) (P j) = 1)
    (f : Pt 4 → ℝ) (hf : ∀ i j, i < j → f (P i + P j) = 1 ∨ f (P i + P j) = -1)
    (v : Vec 4 → ℂ) (hv : ∑ x : Vec 4, Complex.normSq (v x) = 1) :
    |(quadFormC (∑ p ∈ (univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2),
        ((f (P p.1 + P p.2) : ℝ) : ℂ) • pauli (P p.1 + P p.2)) v).re| ≤ 12 := by
  classical
  let sgn : Fin 9 → Fin 9 → ℝ := fun i j =>
    if h : i < j then f (P i + P j) * (-Complex.I * tau (P i) (P j)).re
    else if h' : j < i then -(f (P j + P i) * (-Complex.I * tau (P j) (P i)).re)
    else 0
  let C : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of sgn
  have hC_skew : Cᵀ = -C := by
    ext i j
    simp only [C, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, sgn]
    by_cases h1 : i < j
    · have h2 : ¬ j < i := not_lt.mpr (le_of_lt h1)
      simp [h1, h2]
    · by_cases h2 : j < i <;> simp [h1, h2]
  have hC_sq : ∀ i j : Fin 9, (C i j) ^ 2 = if i = j then 0 else 1 := by
    intro i j
    simp only [C, Matrix.of_apply, sgn]
    by_cases h1 : i < j
    · have hne : i ≠ j := ne_of_lt h1
      rw [dite_eq_left h1, ite_eq_right hne]
      have ht := (tau_anticomm_eq_I_mul (hanti i j hne)).2
      rcases hf i j h1 with hfi | hfi <;> rcases ht with hti | hti <;> rw [hfi, hti] <;> norm_num
    · by_cases h2 : j < i
      · have hne : i ≠ j := Ne.symm (ne_of_lt h2)
        rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right hne]
        have ht := (tau_anticomm_eq_I_mul (hanti j i (ne_of_lt h2))).2
        rcases hf j i h2 with hfi | hfi <;> rcases ht with hti | hti <;> rw [hfi, hti] <;> norm_num
      · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left heq]; norm_num
  let H : Matrix (Fin 9) (Fin 9) ℂ := Complex.I • C.map Complex.ofReal
  have hH : H.IsHermitian := by
    ext i j
    have hsk : C j i = -C i j := by
      have := congrFun (congrFun hC_skew i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    simp [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, hsk]
  have hC_det : C.det = 0 := by
    have h1 : C.det = Cᵀ.det := (Matrix.det_transpose C).symm
    rw [hC_skew, Matrix.det_neg, Fintype.card_fin] at h1
    have : (-1 : ℝ) ^ 9 = -1 := by norm_num
    rw [this] at h1
    linarith
  have hH_det : H.det = 0 := by
    have hmap : (C.map Complex.ofReal).det = (C.det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom C).symm
    rw [show H = Complex.I • C.map Complex.ofReal from rfl, Matrix.det_smul, Fintype.card_fin,
      hmap, hC_det, Complex.ofReal_zero, mul_zero]
  have hH_tr : H.trace = 0 := by
    simp only [H, Matrix.trace, Matrix.diag]
    have hdiag0 : ∀ i : Fin 9, C i i = 0 := fun i => by simp [C, sgn]
    simp [hdiag0]
  have hH_tr2 : (H ^ 2).trace = 72 := by
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hterm : ∀ i j : Fin 9, H i j * H j i = if i = j then 0 else 1 := by
      intro i j
      have hsk : C j i = -C i j := by
        have := congrFun (congrFun hC_skew i) j
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      simp only [H, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hsk, Complex.ofReal_neg]
      have hsq' : ((C i j : ℝ) : ℂ) ^ 2 = if i = j then 0 else 1 := by
        have := congrArg Complex.ofReal (hC_sq i j)
        split_ifs at this ⊢ <;> simpa using this
      calc (Complex.I * (C i j : ℂ)) * (Complex.I * -(C i j : ℂ))
          = -(Complex.I ^ 2) * ((C i j : ℂ) ^ 2) := by ring
        _ = (C i j : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = if i = j then 0 else 1 := hsq'
    simp_rw [hterm]
    have hinner : ∀ i : Fin 9, ∑ j : Fin 9, (if i = j then (0 : ℂ) else 1) = 8 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (mem_univ i), ite_eq_left rfl, zero_add]
      have h1 : ∀ j ∈ univ.erase i, (if i = j then (0 : ℂ) else 1) = 1 := fun j hj =>
        ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  let μ : Fin 9 → ℝ := hH.eigenvalues
  have hμ_sum : ∑ a : Fin 9, μ a = 0 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hH_tr] at h
    exact RCLike.ofReal_eq_zero.mp (by exact_mod_cast h.symm)
  have hμ_sq : ∑ a : Fin 9, μ a ^ 2 = 72 := by
    have h := trace_pow_eq_sum_eigenvalues_pow hH 2
    rw [hH_tr2] at h
    exact_mod_cast h.symm
  have hμ_zero : ∃ a₀ : Fin 9, μ a₀ = 0 := by
    have hdet := hH.det_eq_prod_eigenvalues
    rw [hH_det] at hdet
    have hprod0 : ∏ a : Fin 9, ((μ a : ℝ) : ℂ) = 0 := by simpa [μ] using hdet.symm
    obtain ⟨a₀, _, ha0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact ⟨a₀, Complex.ofReal_eq_zero.mp ha0⟩
  have hμ_l1 : ∑ a : Fin 9, |μ a| ≤ 24 := by
    obtain ⟨a₀, ha0⟩ := hμ_zero
    have h1 : ∑ a : Fin 9, |μ a| = ∑ a ∈ univ.erase a₀, |μ a| := by
      rw [← Finset.add_sum_erase _ _ (mem_univ a₀), ha0, abs_zero, zero_add]
    have h2 : ∑ a ∈ univ.erase a₀, |μ a| ^ 2 = 72 := by
      have hsq_abs : ∀ a, |μ a| ^ 2 = μ a ^ 2 := fun a => sq_abs (μ a)
      simp_rw [hsq_abs]
      have := Finset.add_sum_erase univ (fun a => μ a ^ 2) (mem_univ a₀)
      rw [ha0] at this; linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase a₀) (f := fun a => |μ a|)
    rw [h2, Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ, Fintype.card_fin] at hcs
    have h8 : ((9 - 1 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hcs
    rw [h1]
    have hnonneg : 0 ≤ ∑ a ∈ univ.erase a₀, |μ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  let U : Matrix (Fin 9) (Fin 9) ℂ := hH.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_spec : H = U * diagonal (fun a => ((μ a : ℝ) : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let B : Fin 9 → Matrix (Vec 4) (Vec 4) ℂ := fun a => ∑ j : Fin 9, U j a • pauli (P j)
  have hB_anti : ∀ a : Fin 9, (B a)ᴴ * B a + B a * (B a)ᴴ = (2 : ℂ) • 1 :=
    fun a => clifford_twoform_anti P hanti U hU_mul a
  set Apairs : Matrix (Vec 4) (Vec 4) ℂ :=
    ∑ p ∈ (univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2),
      ((f (P p.1 + P p.2) : ℝ) : ℂ) • pauli (P p.1 + P p.2)
  have hOp : ∑ a : Fin 9, ((μ a : ℝ) : ℂ) • ((B a)ᴴ * B a) = (2 : ℂ) • Apairs :=
    clifford_twoform_op_decomp P hanti f H μ U hU_spec
      (fun j => by simp [H, C, sgn])
      (fun j k => by
        have hsk : C k j = -C j k := by
          have := congrFun (congrFun hC_skew j) k
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
        simp [H, hsk])
      (fun j k hlt => by
        have hC12 : C j k = f (P j + P k) * (-Complex.I * tau (P j) (P k)).re := by simp [C, sgn, hlt]
        simp [H, hC12])
  have hQ := congrArg (fun M => (quadFormC M v).re) hOp
  rw [quadFormC_sum, quadFormC_smul, Complex.re_sum] at hQ
  have hQ_rhs : (2 * quadFormC Apairs v).re = 2 * (quadFormC Apairs v).re := by simp
  rw [hQ_rhs] at hQ
  let w : Fin 9 → ℝ := fun a => ∑ y : Vec 4, Complex.normSq ((B a *ᵥ v) y)
  have hw_eq : ∀ a : Fin 9, (quadFormC (((μ a : ℝ) : ℂ) • ((B a)ᴴ * B a)) v).re = μ a * w a := by
    intro a
    rw [quadFormC_smul, quadFormC_conjTranspose_mul_self]
    simp [w]
  have hw_bounds : ∀ a : Fin 9, 0 ≤ w a ∧ w a ≤ 2 := by
    intro a
    refine ⟨Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
    have hBa := congrArg (fun M => (quadFormC M v).re) (hB_anti a)
    rw [quadFormC_add, quadFormC_smul, quadFormC_one v hv,
      quadFormC_conjTranspose_mul_self] at hBa
    have hother : 0 ≤ (quadFormC (B a * (B a)ᴴ) v).re := by
      have heq : B a * (B a)ᴴ = ((B a)ᴴ)ᴴ * (B a)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
      rw [heq, quadFormC_conjTranspose_mul_self, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    simp only [Complex.add_re, Complex.ofReal_re, mul_one, Complex.re_ofNat] at hBa
    change w a + (quadFormC (B a * (B a)ᴴ) v).re = 2 at hBa
    linarith
  have h2val : 2 * (quadFormC Apairs v).re = ∑ a : Fin 9, μ a * (w a - 1) := by
    have hsub : ∑ a : Fin 9, μ a * (w a - 1) = (∑ a : Fin 9, μ a * w a) - ∑ a : Fin 9, μ a := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsub, hμ_sum, sub_zero, ← hQ]
    refine Finset.sum_congr rfl fun a _ => hw_eq a
  have habs : |2 * (quadFormC Apairs v).re| ≤ ∑ a : Fin 9, |μ a| := by
    rw [h2val]
    calc |∑ a : Fin 9, μ a * (w a - 1)|
        ≤ ∑ a : Fin 9, |μ a * (w a - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 9, |μ a| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          have hw1 : |w a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hw_bounds a).1], by linarith [(hw_bounds a).2]⟩
          calc |μ a| * |w a - 1| ≤ |μ a| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
            _ = |μ a| := mul_one _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

end CliffordNorm

/-! ### Part 3. Pure Real 16-Variable Bipartite Spectral Inequality (`≤ 238,108 ⇒ d ≥ 1,123`) -/

section BipartiteAnalytic

/-- Pointwise ellipsoid bound: if `∑ L = 0`, `∑ L² = 3360`, `∑ d = 0`, `∑ L·d = 0`, `∑ d² ≤ 720`
over `Fin 16`, then every index satisfies `3 Lᵢ² + 14 dᵢ² ≤ 9450`. -/
lemma ellipsoid_bound_16 (L d : Fin 16 → ℝ)
    (hL1 : ∑ i, L i = 0) (hL2 : ∑ i, L i ^ 2 = 3360)
    (hd1 : ∑ i, d i = 0) (hLd : ∑ i, L i * d i = 0) (hd2 : ∑ i, d i ^ 2 ≤ 720)
    (i : Fin 16) : 3 * L i ^ 2 + 14 * d i ^ 2 ≤ 9450 := by
  have hsam : ∀ t : ℝ, (L i + t * d i) ^ 2 ≤ 15 * (210 + 45 * t ^ 2) := by
    intro t
    let x : Fin 16 → ℝ := fun j => L j + t * d j
    have hx1 : ∑ j ∈ univ.erase i, x j = -x i := by
      have htot : ∑ j : Fin 16, x j = 0 := by
        simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, hL1, hd1, mul_zero, add_zero]
      have := Finset.add_sum_erase univ x (mem_univ i)
      linarith
    have hx2 : ∑ j ∈ univ.erase i, x j ^ 2 ≤ 3360 + 720 * t ^ 2 - x i ^ 2 := by
      have htot : ∑ j : Fin 16, x j ^ 2 ≤ 3360 + 720 * t ^ 2 := by
        have hexp : ∑ j : Fin 16, x j ^ 2 =
            (∑ j, L j ^ 2) + 2 * t * (∑ j, L j * d j) + t ^ 2 * (∑ j, d j ^ 2) := by
          simp only [x, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hL2, hLd]
        nlinarith [sq_nonneg t]
      have := Finset.add_sum_erase univ (fun j => x j ^ 2) (mem_univ i)
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := x)
    rw [hx1, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin] at hcs
    have h15 : ((16 - 1 : ℕ) : ℝ) = 15 := by norm_num
    rw [h15] at hcs
    nlinarith
  by_cases hLi : L i = 0
  · have hd_le : d i ^ 2 ≤ 675 := by
      have hs1 : ∑ j ∈ univ.erase i, d j = -d i := by
        have := Finset.add_sum_erase univ d (mem_univ i); linarith
      have hs2 : ∑ j ∈ univ.erase i, d j ^ 2 ≤ 720 - d i ^ 2 := by
        have := Finset.add_sum_erase univ (fun j => d j ^ 2) (mem_univ i); linarith
      have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := d)
      rw [hs1, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin] at hcs
      have h15 : ((16 - 1 : ℕ) : ℝ) = 15 := by norm_num
      rw [h15] at hcs; nlinarith
    rw [hLi]; nlinarith
  · have h := hsam (14 * d i / (3 * L i))
    have hmul : (3 * L i) ^ 2 > 0 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hLi)
    have hcl : (3 * L i) ^ 2 * (L i + (14 * d i / (3 * L i)) * d i) ^ 2 ≤
        (3 * L i) ^ 2 * (15 * (210 + 45 * (14 * d i / (3 * L i)) ^ 2)) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hmul)
    have hne3 : (3 * L i : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hLi
    have hLhs : (3 * L i) ^ 2 * (L i + (14 * d i / (3 * L i)) * d i) ^ 2 =
        (3 * L i ^ 2 + 14 * d i ^ 2) ^ 2 := by
      field_simp [hne3]
    have hRhs : (3 * L i) ^ 2 * (15 * (210 + 45 * (14 * d i / (3 * L i)) ^ 2)) =
        9450 * (3 * L i ^ 2 + 14 * d i ^ 2) := by
      field_simp [hne3]; ring
    rw [hLhs, hRhs] at hcl
    have hpos : 0 < 3 * L i ^ 2 + 14 * d i ^ 2 := by nlinarith [sq_pos_of_ne_zero hLi, sq_nonneg (d i)]
    nlinarith

/-- Pointwise SOS Lemma (Case 1, `L ≤ 46` and `d ≤ 15`). -/
private lemma poly_case1 (L d : ℝ) (hLlo : -57 ≤ L) (hLhi : L ≤ 46) (hd : d ≤ 15) :
    L ^ 3 + 3 * L ^ 2 * d ≤ 969 + 340 * L + 44 * L ^ 2 + 533 * d + 85 * L * d + 75 * d ^ 2 := by
  set w : ℝ := 3 * L ^ 2 - 85 * L - 533
  by_cases hw : w ≤ 2250
  · have hQ : 0 ≤ 300 * (969 + 340 * L + 44 * L ^ 2 - L ^ 3) - w ^ 2 := by
      have hLge : -(107 / 5 : ℝ) ≤ L := by by_contra hlt; push Not at hlt; nlinarith
      have hid : 300 * (969 + 340 * L + 44 * L ^ 2 - L ^ 3) - w ^ 2 =
          (46 - L) * (L + 107 / 5) * (9 * (L + 19 / 30) ^ 2 + 39 / 100) +
          (924 / 25 * (L + 31 / 33) ^ 2 + 2178647 / 825) := by
        dsimp [w]; ring
      rw [hid]
      nlinarith [mul_nonneg (sub_nonneg.mpr hLhi) (by linarith : (0 : ℝ) ≤ L + 107 / 5),
        sq_nonneg (L + 19 / 30), sq_nonneg (L + 31 / 33)]
    have hcomp : 300 * ((969 + 340 * L + 44 * L ^ 2 + 533 * d + 85 * L * d + 75 * d ^ 2) -
        (L ^ 3 + 3 * L ^ 2 * d)) =
        (150 * d - w) ^ 2 + (300 * (969 + 340 * L + 44 * L ^ 2 - L ^ 3) - w ^ 2) := by
      dsimp [w]; ring
    nlinarith [sq_nonneg (150 * d - w)]
  · push Not at hw
    have hP15 : 0 ≤ 969 + 340 * L + 44 * L ^ 2 + 533 * 15 + 85 * L * 15 + 75 * 15 ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * 15) := by
      have hid : 969 + 340 * L + 44 * L ^ 2 + 533 * 15 + 85 * L * 15 + 75 * 15 ^ 2 -
          (L ^ 3 + 3 * L ^ 2 * 15) =
          (46 - L) * ((L + 47 / 2) ^ 2 + 3 / 4) + (6 * L + 401) := by ring
      rw [hid]
      nlinarith [sub_nonneg.mpr hLhi, sq_nonneg (L + 47 / 2)]
    have hdiff : (969 + 340 * L + 44 * L ^ 2 + 533 * d + 85 * L * d + 75 * d ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * d)) -
        (969 + 340 * L + 44 * L ^ 2 + 533 * 15 + 85 * L * 15 + 75 * 15 ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * 15)) = (15 - d) * ((w - 2250) + 75 * (15 - d)) := by
      dsimp [w]; ring
    nlinarith [sub_nonneg.mpr hd]

/-- Pointwise SOS Lemma (Case 2 Rest, `-36 ≤ L ≤ 36` and `d ≤ 15`). -/
private lemma poly_case2_rest (L d : ℝ) (hLlo : -36 ≤ L) (hLhi : L ≤ 36) (hd : d ≤ 15) :
    L ^ 3 + 3 * L ^ 2 * d ≤ 555 + 276 * L + 47 * L ^ 2 + 238 * d + 44 * L * d + 28 * d ^ 2 := by
  set w : ℝ := 3 * L ^ 2 - 44 * L - 238
  by_cases hw : w ≤ 840
  · have hQ : 0 ≤ 112 * (555 + 276 * L + 47 * L ^ 2 - L ^ 3) - w ^ 2 := by
      have hL1 : -(130 / 9 : ℝ) ≤ L := by by_contra hlt; push Not at hlt; nlinarith
      have hL2 : L ≤ 302 / 9 := by by_contra hlt; push Not at hlt; nlinarith
      have hid : 112 * (555 + 276 * L + 47 * L ^ 2 - L ^ 3) - w ^ 2 =
          (302 / 9 - L) * (L + 130 / 9) * (9 * (L + 10 / 9) ^ 2 + 4 / 45) +
          (1024 / 45 * (L + 761 / 576) ^ 2 + 695999 / 14580) := by
        dsimp [w]; ring
      rw [hid]
      nlinarith [mul_nonneg (sub_nonneg.mpr hL2) (by linarith : (0 : ℝ) ≤ L + 130 / 9),
        sq_nonneg (L + 10 / 9), sq_nonneg (L + 761 / 576)]
    have hcomp : 112 * ((555 + 276 * L + 47 * L ^ 2 + 238 * d + 44 * L * d + 28 * d ^ 2) -
        (L ^ 3 + 3 * L ^ 2 * d)) =
        (56 * d - w) ^ 2 + (112 * (555 + 276 * L + 47 * L ^ 2 - L ^ 3) - w ^ 2) := by
      dsimp [w]; ring
    nlinarith [sq_nonneg (56 * d - w)]
  · push Not at hw
    have hP15 : 0 ≤ 555 + 276 * L + 47 * L ^ 2 + 238 * 15 + 44 * L * 15 + 28 * 15 ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * 15) := by
      have hid : 555 + 276 * L + 47 * L ^ 2 + 238 * 15 + 44 * L * 15 + 28 * 15 ^ 2 -
          (L ^ 3 + 3 * L ^ 2 * 15) =
          (1801 / 50 - L) * ((L + 1701 / 100) ^ 2 + 603 / 10000) + 99699 / 125000 := by ring
      rw [hid]
      nlinarith [show (0 : ℝ) ≤ 1801 / 50 - L by linarith, sq_nonneg (L + 1701 / 100)]
    have hdiff : (555 + 276 * L + 47 * L ^ 2 + 238 * d + 44 * L * d + 28 * d ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * d)) -
        (555 + 276 * L + 47 * L ^ 2 + 238 * 15 + 44 * L * 15 + 28 * 15 ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * 15)) = (15 - d) * ((w - 840) + 28 * (15 - d)) := by
      dsimp [w]; ring
    nlinarith [sub_nonneg.mpr hd]

/-- Pointwise SOS Lemma (Case 2 Top, `46 ≤ L` and `3 L² + 14 d² ≤ 9450`). -/
private lemma poly_case2_top (L d : ℝ) (hL : 46 ≤ L) (hell : 3 * L ^ 2 + 14 * d ^ 2 ≤ 9450) :
    L ^ 3 + 3 * L ^ 2 * d ≤ 51703 + 276 * L + 47 * L ^ 2 + 238 * d + 44 * L * d + 28 * d ^ 2 := by
  set dlin : ℝ := (18900 - 309 * L) / 287
  have hd_le : d ≤ dlin := by
    have hsq : 0 ≤ 3 * (L - 103 / 2) ^ 2 + 14 * (d - 41 / 4) ^ 2 := by positivity
    have htan : 309 * L + 287 * d ≤ 18900 := by linarith
    dsimp [dlin]; linarith
  set w : ℝ := 3 * L ^ 2 - 44 * L - 238
  have hw_ge : 56 * dlin ≤ w := by
    have : 287 * (w - 56 * dlin) = 861 * (L - 46) ^ 2 + 83888 * (L - 46) + 910266 := by
      dsimp [w, dlin]; ring
    nlinarith [sq_nonneg (L - 46)]
  have hP_lin : 0 ≤ 51703 + 276 * L + 47 * L ^ 2 + 238 * dlin + 44 * L * dlin + 28 * dlin ^ 2 -
      (L ^ 3 + 3 * L ^ 2 * dlin) := by
    have hid : 287 ^ 2 * (51703 + 276 * L + 47 * L ^ 2 + 238 * dlin + 44 * L * dlin + 28 * dlin ^ 2 -
        (L ^ 3 + 3 * L ^ 2 * dlin)) =
        (L + 1537 / 50) * (183680 * (L - 13768903 / 262400) ^ 2 + 165035545129 / 2624000) +
        37585826551 / 12500 := by
      dsimp [dlin]; ring
    nlinarith [show (0 : ℝ) ≤ L + 1537 / 50 by linarith, sq_nonneg (L - 13768903 / 262400)]
  have hdiff : (51703 + 276 * L + 47 * L ^ 2 + 238 * d + 44 * L * d + 28 * d ^ 2 -
      (L ^ 3 + 3 * L ^ 2 * d)) -
      (51703 + 276 * L + 47 * L ^ 2 + 238 * dlin + 44 * L * dlin + 28 * dlin ^ 2 -
      (L ^ 3 + 3 * L ^ 2 * dlin)) = (dlin - d) * ((w - 56 * dlin) + 28 * (dlin - d)) := by
    dsimp [w]; ring
  nlinarith [sub_nonneg.mpr hd_le]

/-- **Main Analytic Bound for `Q2`:**
For any `L, d : Fin 16 → ℝ` with `∑ L = 0`, `∑ L² = 3360`, `∑ d = 0`, `∑ L·d = 0`, `∑ d² ≤ 720`,
and `∀ i, |d i| ≤ 15`, we have `∑ i, (L i ^ 3 + 3 * L i ^ 2 * d i) ≤ 238108`. -/
theorem bipartite_cubic_bound_1123 (L d : Fin 16 → ℝ)
    (hL1 : ∑ i, L i = 0) (hL2 : ∑ i, L i ^ 2 = 3360)
    (hd1 : ∑ i, d i = 0) (hLd : ∑ i, L i * d i = 0) (hd2 : ∑ i, d i ^ 2 ≤ 720)
    (hdbox : ∀ i, |d i| ≤ 15) :
    ∑ i, (L i ^ 3 + 3 * L i ^ 2 * d i) ≤ 238108 := by
  have hell : ∀ i, 3 * L i ^ 2 + 14 * d i ^ 2 ≤ 9450 :=
    ellipsoid_bound_16 L d hL1 hL2 hd1 hLd hd2
  by_cases htop : ∃ i₀ : Fin 16, 46 < L i₀
  · obtain ⟨i₀, hi0⟩ := htop
    have hrest : ∀ j : Fin 16, j ≠ i₀ → -36 ≤ L j ∧ L j ≤ 36 := by
      intro j hj
      have h2le : L j ^ 2 + L i₀ ^ 2 ≤ 3360 := by
        have hpair : L j ^ 2 + L i₀ ^ 2 = ∑ k ∈ ({j, i₀} : Finset (Fin 16)), L k ^ 2 := by
          rw [Finset.sum_pair hj]
        rw [hpair, ← hL2]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (L k)
      have hj2 : L j ^ 2 ≤ 36 ^ 2 := by nlinarith
      exact abs_le.mp (abs_le_of_sq_le_sq hj2 (by norm_num))
    have hpt : ∀ j : Fin 16, L j ^ 3 + 3 * L j ^ 2 * d j ≤
        (if j = i₀ then (51703 : ℝ) else 555) + 276 * L j + 47 * L j ^ 2 +
          238 * d j + 44 * L j * d j + 28 * d j ^ 2 := by
      intro j
      by_cases hj : j = i₀
      · subst hj; rw [ite_eq_left rfl]
        exact poly_case2_top (L j) (d j) (le_of_lt hi0) (hell j)
      · rw [ite_eq_right hj]
        exact poly_case2_rest (L j) (d j) (hrest j hj).1 (hrest j hj).2 (le_of_abs_le (hdbox j))
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 16))) => hpt j
    have hrhs : ∑ j : Fin 16, ((if j = i₀ then (51703 : ℝ) else 555) + 276 * L j + 47 * L j ^ 2 +
          238 * d j + 44 * L j * d j + 28 * d j ^ 2) ≤ 238108 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hc0 : ∑ j : Fin 16, (if j = i₀ then (51703 : ℝ) else 555) = 51703 + 15 * 555 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), ite_eq_left rfl]
        have h1 : ∀ j ∈ univ.erase i₀, (if j = i₀ then (51703 : ℝ) else 555) = 555 := fun j hj =>
          ite_eq_right (Finset.mem_erase.mp hj).1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
        norm_num
      have hmul_sum : ∑ j : Fin 16, 44 * L j * d j = 44 * ∑ j : Fin 16, L j * d j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hc0, hmul_sum, hL1, hL2, hd1, hLd]
      linarith
    exact hsum.trans hrhs
  · push Not at htop
    have hpt : ∀ j : Fin 16, L j ^ 3 + 3 * L j ^ 2 * d j ≤
        969 + 340 * L j + 44 * L j ^ 2 + 533 * d j + 85 * L j * d j + 75 * d j ^ 2 := by
      intro j
      have hLlo : -57 ≤ L j := by
        have hsq : L j ^ 2 ≤ 57 ^ 2 := by nlinarith [hell j, sq_nonneg (d j)]
        exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by norm_num))).1
      exact poly_case1 (L j) (d j) hLlo (htop j) (le_of_abs_le (hdbox j))
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 16))) => hpt j
    have hrhs : ∑ j : Fin 16, (969 + 340 * L j + 44 * L j ^ 2 + 533 * d j + 85 * L j * d j +
          75 * d j ^ 2) ≤ 238108 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hmul_sum : ∑ j : Fin 16, 85 * L j * d j = 85 * ∑ j : Fin 16, L j * d j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_sum, hL1, hL2, hd1, hLd]
      norm_num; linarith
    exact hsum.trans hrhs

end BipartiteAnalytic

/-! ### Part 4. Universal Union of 9 Ovoid-Indexed Hyperbolic Quadrics `Q⁺(7,2)` in `W(7,2)` -/

/-- A 9-point ovoid of the four-qubit hyperbolic quadric `Q⁺(7,2)`: 9 pairwise-anticommuting
observables with `qform = 0`. -/
structure Ovoid4 where
  /-- The 9 pairwise-anticommuting points of the ovoid. -/
  pts : Fin 9 → Pt 4
  on_q7p : ∀ i, qform (pts i) = 0
  anticomm : ∀ i j, i ≠ j → symp (pts i) (pts j) = 1

namespace Ovoid4

/-- Hyperbolic quadric `Q⁺_v(7,2) = {x ∈ W(7,2) : qform x = symp v x}` indexed by `v ∈ Q⁺(7,2)`. -/
def quadricPts (v : Pt 4) : Finset (Pt 4) :=
  allPts4.filter fun x => qform x = symp v x

/-- Union of all flags across the 9 ovoid-indexed hyperbolic quadrics `Q⁺_{O.pts i}(7,2)`. -/
def unionFlags (O : Ovoid4) : Finset (Pt 4 × Pt 4) :=
  (univ : Finset (Fin 9)).biUnion fun i => flags (quadricPts (O.pts i))

open Classical in
/-- Violated flags of the 9-quadric union. -/
noncomputable def unionViolated (O : Ovoid4) (f : Pt 4 → ℝ) : Finset (Pt 4 × Pt 4) :=
  (O.unionFlags).filter fun p => f p.1 * f p.2 * f (p.1 + p.2) ≠ lineSign p.1 p.2

open Classical in
/-- Violated contexts (lines) of the 9-quadric union. -/
noncomputable def unionViolatedLines (O : Ovoid4) (f : Pt 4 → ℝ) : Finset (Finset (Pt 4)) :=
  (O.unionViolated f).image lineOf

/-- The 45-point distinguished set `D(O) = O ∪ Pair(O)` (irreducible to prevent WHNF unfolding). -/
irreducible_def setD (O : Ovoid4) : Finset (Pt 4) :=
  ((univ : Finset (Fin 9)).image O.pts) ∪
  (((univ : Finset (Fin 9 × Fin 9)).filter fun p => p.1 < p.2).image fun p => O.pts p.1 + O.pts p.2)

/-- The 210-point complement `U(O) = W(7,2) \ D(O)`. -/
def setU (O : Ovoid4) : Finset (Pt 4) := allPts4 \ O.setD

/-- Linear combination of the first 8 ovoid points `O.pts 0..7`. -/
def sumSub8 (O : Ovoid4) (S : Finset (Fin 8)) : Pt 4 := ∑ i ∈ S, O.pts i.castSucc

lemma symp_pt_sumSub8 (O : Ovoid4) (k : Fin 8) (S : Finset (Fin 8)) :
    symp (O.pts k.castSucc) (O.sumSub8 S) = (((S.card - if k ∈ S then 1 else 0 : ℕ)) : ZMod 2) := by
  classical
  rw [sumSub8, OffQuadricOctad.symp_sum_right]
  have hterm : ∀ i ∈ S, symp (O.pts k.castSucc) (O.pts i.castSucc) = if i = k then 0 else 1 := by
    intro i _
    by_cases hik : i = k
    · subst hik; simp [symp_self]
    · simp [hik, O.anticomm k.castSucc i.castSucc (fun h => hik (Fin.castSucc_inj.mp h).symm)]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, ← Finset.add_sum_erase _ _ hk, ite_eq_left rfl, zero_add]
    have h1 : ∀ i ∈ S.erase k, (if i = k then (0 : ZMod 2) else 1) = 1 := fun i hi => by
      simp [(Finset.mem_erase.mp hi).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hk, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hk, Nat.sub_zero]
    have h1 : ∀ i ∈ S, (if i = k then (0 : ZMod 2) else 1) = 1 := fun i hi => by
      simp [show i ≠ k from fun h => hk (h ▸ hi)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma qform_sumSub8 (O : Ovoid4) (S : Finset (Fin 8)) :
    qform (O.sumSub8 S) = (((S.card * (S.card - 1) / 2 : ℕ)) : ZMod 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sumSub8, qform_zero]
  | insert a s ha ih =>
    have hsum : O.sumSub8 (insert a s) = O.pts a.castSucc + O.sumSub8 s := by
      simp [sumSub8, Finset.sum_insert ha]
    rw [hsum, qform_add, O.on_q7p a.castSucc, zero_add, ih, O.symp_pt_sumSub8 a s, ite_eq_right ha,
      Nat.sub_zero, Finset.card_insert_of_notMem ha]
    have hnat : (s.card + 1) * (s.card + 1 - 1) / 2 = s.card * (s.card - 1) / 2 + s.card := by
      cases hc : s.card with
      | zero => simp
      | succ n =>
        have hev : Even (n * (n + 1)) := Nat.even_mul_succ_self n
        obtain ⟨m, hm⟩ := hev
        have h1 : (n + 1) * n = 2 * m := by linarith
        have h2 : (n + 1 + 1) * (n + 1) = 2 * (m + (n + 1)) := by linarith
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, h2]; omega
    rw [hnat]; push_cast; ring

lemma symp_sumSub8 (O : Ovoid4) (S T : Finset (Fin 8)) :
    symp (O.sumSub8 S) (O.sumSub8 T) = (((S.card * T.card - (S ∩ T).card : ℕ)) : ZMod 2) := by
  classical
  have hL : symp (O.sumSub8 S) (O.sumSub8 T) = ∑ i ∈ S, symp (O.pts i.castSucc) (O.sumSub8 T) := by
    rw [symp_comm]
    conv_lhs => arg 2; unfold sumSub8
    rw [OffQuadricOctad.symp_sum_right]
    refine Finset.sum_congr rfl fun i _ => symp_comm _ _
  rw [hL]
  have hterm : ∀ i ∈ S, symp (O.pts i.castSucc) (O.sumSub8 T) =
      (((T.card - if i ∈ T then 1 else 0 : ℕ)) : ZMod 2) := fun i _ => O.symp_pt_sumSub8 i T
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  have hsub : ∀ i ∈ S, (if i ∈ T then 1 else 0) ≤ T.card := fun i _ => by
    split_ifs with h
    · exact Finset.card_pos.mpr ⟨i, h⟩
    · exact Nat.zero_le _
  have hadd : ∑ i ∈ S, (T.card - if i ∈ T then 1 else 0) + ∑ i ∈ S, (if i ∈ T then 1 else 0) =
      S.card * T.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ S, (T.card - if i ∈ T then 1 else 0) + (if i ∈ T then 1 else 0) = T.card :=
      fun i hi => Nat.sub_add_cancel (hsub i hi)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hinter : ∑ i ∈ S, (if i ∈ T then 1 else 0) = (S ∩ T).card := by
    rw [← Finset.card_filter]; congr 1
  rw [hinter] at hadd; omega

lemma sumSub8_add (O : Ovoid4) (A B : Finset (Fin 8)) :
    O.sumSub8 A + O.sumSub8 B = O.sumSub8 (symmDiff A B) := by
  classical
  have h1 : O.sumSub8 A = (∑ i ∈ A \ B, O.pts i.castSucc) + (∑ i ∈ A ∩ B, O.pts i.castSucc) := by
    unfold sumSub8; rw [← Finset.sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have h2 : O.sumSub8 B = (∑ i ∈ B \ A, O.pts i.castSucc) + (∑ i ∈ A ∩ B, O.pts i.castSucc) := by
    unfold sumSub8; rw [Finset.inter_comm A B, ← Finset.sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
  have h3 : O.sumSub8 (symmDiff A B) = (∑ i ∈ A \ B, O.pts i.castSucc) + (∑ i ∈ B \ A, O.pts i.castSucc) := by
    unfold sumSub8; rw [symmDiff_def, Finset.sup_eq_union, Finset.sum_union disjoint_sdiff_sdiff]
  rw [h1, h2, h3]
  calc ((∑ i ∈ A \ B, O.pts i.castSucc) + ∑ i ∈ A ∩ B, O.pts i.castSucc) +
          ((∑ i ∈ B \ A, O.pts i.castSucc) + ∑ i ∈ A ∩ B, O.pts i.castSucc)
      = (∑ i ∈ A \ B, O.pts i.castSucc) + (∑ i ∈ B \ A, O.pts i.castSucc) +
          ((∑ i ∈ A ∩ B, O.pts i.castSucc) + ∑ i ∈ A ∩ B, O.pts i.castSucc) := by abel
    _ = (∑ i ∈ A \ B, O.pts i.castSucc) + (∑ i ∈ B \ A, O.pts i.castSucc) := by rw [pt_add_self, add_zero]

lemma sumSub8_univ_ne_zero (O : Ovoid4) : O.sumSub8 univ ≠ 0 := by
  intro h0
  have h := O.symp_pt_sumSub8 0 univ
  rw [h0, symp_zero_right, Finset.card_univ, Fintype.card_fin, ite_eq_left (mem_univ 0)] at h
  exact absurd h (by decide)

lemma sumSub8_inj (O : Ovoid4) : Function.Injective O.sumSub8 := by
  classical
  intro S T hST
  set D := symmDiff S T
  have hD0 : O.sumSub8 D = 0 := by rw [← O.sumSub8_add S T, hST, pt_add_self]
  by_contra hne
  have hDne : D ≠ ∅ := fun h => hne (symmDiff_eq_bot.mp h)
  by_cases hfull : D = univ
  · exact O.sumSub8_univ_ne_zero (hfull ▸ hD0)
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hDne
    have hne_u : (univ \ D).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hfull
      ext x; simp only [mem_univ, iff_true]; by_contra hx
      have : x ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hemp] at this; exact notMem_empty x this
    obtain ⟨l, hl⟩ := hne_u
    have hlD : l ∉ D := (mem_sdiff.mp hl).2
    have h1 := O.symp_pt_sumSub8 k D; rw [hD0, symp_zero_right, ite_eq_left hk] at h1
    have h2 := O.symp_pt_sumSub8 l D; rw [hD0, symp_zero_right, ite_eq_right hlD, Nat.sub_zero] at h2
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨k, hk⟩
    have e1 := ZMod.natCast_eq_zero_iff_even.mp h1.symm
    have e2 := ZMod.natCast_eq_zero_iff_even.mp h2.symm
    rw [Nat.even_iff] at e1 e2; omega

lemma sumSub8_surj (O : Ovoid4) : Function.Surjective O.sumSub8 := by
  intro u
  have hcard : ((univ : Finset (Finset (Fin 8))).image O.sumSub8).card = Fintype.card (Pt 4) := by
    rw [Finset.card_image_of_injective _ O.sumSub8_inj, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, card_pt]
    norm_num
  have hu : u ∈ (univ : Finset (Finset (Fin 8))).image O.sumSub8 :=
    (Finset.eq_univ_of_card _ hcard) ▸ mem_univ u
  obtain ⟨S, _, hSu⟩ := mem_image.mp hu
  exact ⟨S, hSu⟩

/-- The 9th ovoid point is AUTOMATICALLY the sum of the first 8 ovoid points. -/
lemma last_eq_sumSub8_univ (O : Ovoid4) : O.pts (Fin.last 8) = O.sumSub8 univ := by
  obtain ⟨S, hS⟩ := O.sumSub8_surj (O.pts (Fin.last 8))
  suffices hSu : S = univ by rw [← hS, hSu]
  have hall : ∀ k : Fin 8, (((S.card - if k ∈ S then 1 else 0 : ℕ)) : ZMod 2) = 1 := by
    intro k
    have h1 := O.symp_pt_sumSub8 k S
    rw [hS, O.anticomm k.castSucc (Fin.last 8) (Fin.castSucc_lt_last k).ne] at h1
    exact h1.symm
  by_contra hne
  have hne_u : (univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hne
    ext x; simp only [mem_univ, iff_true]; by_contra hx
    have : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ x, hx⟩
    rw [hemp] at this; exact notMem_empty x this
  obtain ⟨l, hl⟩ := hne_u
  have hlS : l ∉ S := (mem_sdiff.mp hl).2
  by_cases hS0 : S = ∅
  · have h := hall l; rw [hS0] at h; simp at h
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have h1 := hall k; rw [ite_eq_left hk] at h1
    have h2 := hall l; rw [ite_eq_right hlS, Nat.sub_zero] at h2
    have h1v := congrArg ZMod.val h1; have h2v := congrArg ZMod.val h2
    simp only [ZMod.val_natCast, ZMod.val_one] at h1v h2v
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hk⟩
    omega

lemma symp_last_sumSub8 (O : Ovoid4) (S : Finset (Fin 8)) :
    symp (O.pts (Fin.last 8)) (O.sumSub8 S) = ((S.card : ℕ) : ZMod 2) := by
  rw [O.last_eq_sumSub8_univ, O.symp_sumSub8 univ S]
  have hcard : (univ : Finset (Fin 8)).card = 8 := by simp
  have hint : (univ ∩ S).card = S.card := by simp
  rw [hcard, hint]
  have hmod : (8 * S.card - S.card) = 7 * S.card := by omega
  rw [hmod, Nat.cast_mul]
  have h7 : ((7 : ℕ) : ZMod 2) = 1 := by decide
  rw [h7, one_mul]

/-- Exact characterization of `D(O)` in the `sumSub8` basis: `|S| ∈ {1, 2, 7, 8}` (`45` points). -/
lemma mem_setD_iff_card (O : Ovoid4) (S : Finset (Fin 8)) :
    O.sumSub8 S ∈ O.setD ↔ S.card = 1 ∨ S.card = 2 ∨ S.card = 7 ∨ S.card = 8 := by
  classical
  rw [setD_def]
  have hsingle : ∀ k : Fin 8, O.pts k.castSucc = O.sumSub8 {k} := fun k => by simp [sumSub8]
  constructor
  · intro h
    rcases mem_union.mp h with h1 | h2
    · obtain ⟨i, _, hi⟩ := mem_image.mp h1
      revert hi
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro hi
        rw [O.last_eq_sumSub8_univ] at hi
        have := O.sumSub8_inj hi.symm; subst this; right; right; right; simp
      · intro hi
        rw [hsingle k] at hi
        have := O.sumSub8_inj hi.symm; subst this; left; simp
    · obtain ⟨⟨i, j⟩, hij, heq⟩ := mem_image.mp h2
      have hlt : i < j := (mem_filter.mp hij).2
      dsimp only at heq
      revert heq hlt
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro heq hlt
        obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
        rw [← ha, hsingle a, O.last_eq_sumSub8_univ, O.sumSub8_add] at heq
        have hS := O.sumSub8_inj heq.symm; subst hS
        have hsd : symmDiff ({a} : Finset (Fin 8)) univ = univ.erase a := by
          ext x; simp [Finset.mem_symmDiff, eq_comm]
        rw [hsd, Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Fintype.card_fin]
        right; right; left; rfl
      · intro heq hlt
        have hi_ne : i ≠ Fin.last 8 := ne_of_lt (lt_trans hlt (Fin.castSucc_lt_last k))
        obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.mpr hi_ne
        rw [← ha] at hlt heq
        have hak : a ≠ k := (Fin.castSucc_lt_castSucc_iff.mp hlt).ne
        rw [hsingle a, hsingle k, O.sumSub8_add] at heq
        have hS := O.sumSub8_inj heq.symm; subst hS
        have hsd : symmDiff ({a} : Finset (Fin 8)) {k} = {a, k} := by
          ext x
          simp only [Finset.mem_symmDiff, mem_singleton, mem_insert]
          by_cases hxa : x = a
          · subst hxa; simp [hak]
          · by_cases hxk : x = k
            · subst hxk; simp [Ne.symm hak]
            · simp [hxa, hxk]
        rw [hsd, Finset.card_pair hak]
        right; left; rfl
  · rintro (h1 | h2 | h7 | h8)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨a.castSucc, mem_univ _, hsingle a⟩))
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hpair : O.sumSub8 {a, b} = O.pts a.castSucc + O.pts b.castSucc := by
        simp [sumSub8, Finset.sum_pair hab]
      rw [hpair]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(a.castSucc, b.castSucc),
          mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩, rfl⟩))
      · rw [add_comm]
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(b.castSucc, a.castSucc),
          mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hgt⟩, rfl⟩))
    · have hc : (univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, h7]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
      have hSe : S = symmDiff ({a} : Finset (Fin 8)) univ := by
        ext x
        have hx : x ∈ univ \ S ↔ x = a := by rw [ha, mem_singleton]
        simp only [Finset.mem_symmDiff, mem_singleton, mem_univ, mem_sdiff, true_and] at hx ⊢
        tauto
      rw [hSe, ← O.sumSub8_add, ← hsingle a, ← O.last_eq_sumSub8_univ]
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(a.castSucc, Fin.last 8),
        mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_last a⟩, rfl⟩))
    · have hSu : S = univ := Finset.eq_univ_of_card S (by simpa using h8)
      rw [hSu, ← O.last_eq_sumSub8_univ]
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨Fin.last 8, mem_univ _, rfl⟩))

lemma zero_not_mem_setD (O : Ovoid4) : (0 : Pt 4) ∉ O.setD := by
  have h0 : (0 : Pt 4) = O.sumSub8 ∅ := by simp [sumSub8]
  rw [h0, O.mem_setD_iff_card]; simp

lemma setD_subset_allPts4 (O : Ovoid4) : O.setD ⊆ allPts4 := fun _ hu =>
  mem_allPts4.mpr (fun h => O.zero_not_mem_setD (h ▸ hu))

lemma card_setD (O : Ovoid4) : O.setD.card = 45 := by
  classical
  have hEq : O.setD = ((univ : Finset (Finset (Fin 8))).filter fun S =>
      S.card = 1 ∨ S.card = 2 ∨ S.card = 7 ∨ S.card = 8).image O.sumSub8 := by
    ext u
    obtain ⟨S, rfl⟩ := O.sumSub8_surj u
    simp only [O.mem_setD_iff_card, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨S, h, rfl⟩, fun ⟨T, hT, hEq⟩ => O.sumSub8_inj hEq ▸ hT⟩
  rw [hEq, Finset.card_image_of_injective _ O.sumSub8_inj]
  have hdec : ((univ : Finset (Finset (Fin 8))).filter fun S =>
      S.card = 1 ∨ S.card = 2 ∨ S.card = 7 ∨ S.card = 8).card = 45 := by decide
  exact hdec

lemma card_setU (O : Ovoid4) : O.setU.card = 210 := by
  rw [setU, Finset.card_sdiff_of_subset O.setD_subset_allPts4, card_allPts4, O.card_setD]

lemma zero_not_mem_setU (O : Ovoid4) : (0 : Pt 4) ∉ O.setU := fun h =>
  mem_allPts4.mp (mem_sdiff.mp h).1 rfl

lemma disjoint_setU_setD (O : Ovoid4) : Disjoint O.setU O.setD := disjoint_sdiff_self_left

private lemma no_commuting_triple_in_D_arith {a b c d : ℕ}
    (ha : a = 1 ∨ a = 2 ∨ a = 7 ∨ a = 8)
    (hb : b = 1 ∨ b = 2 ∨ b = 7 ∨ b = 8)
    (hc : c = 1 ∨ c = 2 ∨ c = 7 ∨ c = 8)
    (hcomm : (a * b - d) % 2 = 0)
    (hsd : c + 2 * d = a + b)
    (hle1 : d ≤ a) (hle2 : d ≤ b) (hge : a + b ≤ 8 + d) : False := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> omega

lemma not_all_three_in_setD (O : Ovoid4) {u v : Pt 4}
    (hu : u ∈ O.setD) (hv : v ∈ O.setD) (huv : u + v ∈ O.setD) (hs : symp u v = 0) : False := by
  classical
  obtain ⟨S, rfl⟩ := O.sumSub8_surj u
  obtain ⟨T, rfl⟩ := O.sumSub8_surj v
  rw [O.sumSub8_add] at huv
  have hS := (O.mem_setD_iff_card S).mp hu
  have hT := (O.mem_setD_iff_card T).mp hv
  have hST := (O.mem_setD_iff_card (symmDiff S T)).mp huv
  have hcomm : (S.card * T.card - (S ∩ T).card) % 2 = 0 := by
    rw [O.symp_sumSub8 S T, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hs; exact hs
  have hsd_card : (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
    have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have h2 : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
    have h3 : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  have hi_le1 : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  have hi_le2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have hi_ge : S.card + T.card ≤ 8 + (S ∩ T).card := by
    have hu8 : (S ∪ T).card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
    have hiu := Finset.card_union_add_card_inter S T
    omega
  exact no_commuting_triple_in_D_arith hS hT hST hcomm hsd_card hi_le1 hi_le2 hi_ge

/-- `D(O)` is **completely line-free**: no commuting triple `{u, v, u+v}` lies inside `D(O)`. -/
theorem flags_setD_eq_empty (O : Ovoid4) : flags O.setD = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hu, hv, huv, hs⟩ := (mem_flags (S := O.setD)).mp hp
  exact O.not_all_three_in_setD hu hv huv hs

/-- **Universal Bipartite Characterization of `ℒ_{9Q}(O)`:**
A flag `(u, v)` of `W(7,2)` belongs to the union of the 9 ovoid-indexed hyperbolic quadrics
`Q⁺_{O.pts i}(7,2)` **if and only if** at most one of `{u, v, u + v}` lies in `D(O)`. -/
theorem mem_unionFlags_iff (O : Ovoid4) {p : Pt 4 × Pt 4} (hp : p ∈ allFlags4) :
    p ∈ O.unionFlags ↔ ¬ (p.1 ∈ O.setD ∧ p.2 ∈ O.setD) ∧
      ¬ (p.1 ∈ O.setD ∧ p.1 + p.2 ∈ O.setD) ∧ ¬ (p.2 ∈ O.setD ∧ p.1 + p.2 ∈ O.setD) := by
  classical
  rcases p with ⟨u, v⟩
  obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hp
  obtain ⟨S, rfl⟩ := O.sumSub8_surj u
  obtain ⟨T, rfl⟩ := O.sumSub8_surj v
  have hxor := O.sumSub8_add S T
  let M : Finset (Fin 8) → Finset (Fin 9) := fun A =>
    univ.filter fun i => qform (O.sumSub8 A) = symp (O.pts i) (O.sumSub8 A)
  have hmemU : (O.sumSub8 S, O.sumSub8 T) ∈ O.unionFlags ↔ (M S ∩ M T).Nonempty := by
    simp only [unionFlags, mem_biUnion, mem_univ, true_and, mem_flags, quadricPts, mem_filter,
      mem_allPts4, Finset.Nonempty, mem_inter, M]
    constructor
    · rintro ⟨i, ⟨_, h1⟩, ⟨_, h2⟩, _, _⟩; exact ⟨i, h1, h2⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨i, ⟨hu0, h1⟩, ⟨hv0, h2⟩, ⟨huv0, ?_⟩, huv⟩
      rw [qform_add, symp_add_right, h1, h2, huv, add_zero]
  have hM_card : ∀ A : Finset (Fin 8), A ≠ ∅ →
      (M A).card = match A.card with
        | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 5 | 6 => 6 | 7 => 2 | 8 => 1 | _ => 0 := by
    intro A hA0
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
    have hAle : A.card ≤ 8 := (Finset.card_le_univ A).trans (by simp)
    have hsplit9 : (M A).card =
        ((univ : Finset (Fin 8)).filter fun k =>
          qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)).card +
        (if qform (O.sumSub8 A) = symp (O.pts (Fin.last 8)) (O.sumSub8 A) then 1 else 0) := by
      have hpart : M A =
          (((univ : Finset (Fin 8)).filter fun k =>
            qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)).image Fin.castSucc) ∪
          (if qform (O.sumSub8 A) = symp (O.pts (Fin.last 8)) (O.sumSub8 A) then {Fin.last 8} else ∅) := by
        ext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp only [M, mem_union, mem_image, mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp only [h, notMem_empty, or_false, false_iff, not_exists]
            intro a ⟨_, ha⟩; exact Fin.castSucc_ne_last a ha
        · simp only [M, mem_union, mem_image, mem_filter, mem_univ, true_and, Fin.castSucc_inj, exists_eq_right]
          have hne : k.castSucc ≠ Fin.last 8 := Fin.castSucc_ne_last k
          split_ifs with h
          · simp only [mem_singleton, hne, or_false]
          · simp only [notMem_empty, or_false]
      have hdisj : Disjoint
          (((univ : Finset (Fin 8)).filter fun k =>
            qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)).image Fin.castSucc)
          (if qform (O.sumSub8 A) = symp (O.pts (Fin.last 8)) (O.sumSub8 A) then {Fin.last 8} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          intro hmem
          obtain ⟨a, _, ha⟩ := mem_image.mp hmem
          exact Fin.castSucc_ne_last a ha
        · exact Finset.disjoint_empty_right _
      rw [hpart, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castSucc_injective 8)]
      split_ifs <;> simp
    rw [hsplit9]
    have hqA := O.qform_sumSub8 A
    have hlast := O.symp_last_sumSub8 A
    have hpred : ∀ k : Fin 8,
        (qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)) ↔
        (((A.card * (A.card - 1) / 2 : ℕ) : ZMod 2) = (((A.card - if k ∈ A then 1 else 0 : ℕ)) : ZMod 2)) :=
      fun k => by rw [hqA, O.symp_pt_sumSub8 k A]
    have hlast_iff : (qform (O.sumSub8 A) = symp (O.pts (Fin.last 8)) (O.sumSub8 A)) ↔
        (((A.card * (A.card - 1) / 2 : ℕ) : ZMod 2) = ((A.card : ℕ) : ZMod 2)) := by
      rw [hqA, hlast]
    have hfilt_in : (∀ k : Fin 8, (qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)) ↔ k ∈ A) →
        ((univ : Finset (Fin 8)).filter fun k =>
          qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)).card = A.card := by
      intro hb
      have : ((univ : Finset (Fin 8)).filter fun k =>
            qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)) = A := by
        ext k; simp [hb k]
      rw [this]
    have hfilt_out : (∀ k : Fin 8, (qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)) ↔ k ∉ A) →
        ((univ : Finset (Fin 8)).filter fun k =>
          qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)).card = 8 - A.card := by
      intro hb
      have : ((univ : Finset (Fin 8)).filter fun k =>
            qform (O.sumSub8 A) = symp (O.pts k.castSucc) (O.sumSub8 A)) = univ \ A := by
        ext k; simp [hb k]
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨
        A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [hfilt_in (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk]),
        ite_eq_right (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_in (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A; { simp [hk] }; { simp [hk]; decide }),
        ite_eq_right (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_out (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A; { simp [hk]; decide }; { simp [hk] }),
        ite_eq_left (by rw [hlast_iff, h]), h]; norm_num
    · rw [hfilt_out (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk] <;> decide),
        ite_eq_left (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_in (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk] <;> decide),
        ite_eq_right (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_in (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk] <;> decide),
        ite_eq_right (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_out (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk] <;> decide),
        ite_eq_left (by rw [hlast_iff, h]; decide), h]; norm_num
    · rw [hfilt_out (fun k => by rw [hpred k, h]; by_cases hk : k ∈ A <;> simp [hk] <;> decide),
        ite_eq_left (by rw [hlast_iff, h]; decide), h]; norm_num
  have hM_eq1 : M S ∩ M T = M S ∩ M (symmDiff S T) := by
    ext i; simp only [mem_inter, M, mem_filter, mem_univ, true_and]
    rw [← hxor, qform_add, symp_add_right, huv, add_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
    · rintro ⟨h1, h3⟩; refine ⟨h1, ?_⟩
      have hadd : symp (O.pts i) (O.sumSub8 S) + qform (O.sumSub8 T) =
          symp (O.pts i) (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T) := by
        calc symp (O.pts i) (O.sumSub8 S) + qform (O.sumSub8 T)
            = qform (O.sumSub8 S) + qform (O.sumSub8 T) := by rw [h1]
          _ = symp (O.pts i) (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T) := h3
      exact add_left_cancel hadd
  have hM_eq2 : M S ∩ M T = M T ∩ M (symmDiff S T) := by
    ext i; simp only [mem_inter, M, mem_filter, mem_univ, true_and]
    rw [← hxor, qform_add, symp_add_right, huv, add_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [h1, h2]⟩
    · rintro ⟨h2, h3⟩; refine ⟨?_, h2⟩
      have hadd : qform (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T) =
          symp (O.pts i) (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T) := by
        calc qform (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T)
            = qform (O.sumSub8 S) + qform (O.sumSub8 T) := by rw [h2]
          _ = symp (O.pts i) (O.sumSub8 S) + symp (O.pts i) (O.sumSub8 T) := h3
      exact add_right_cancel hadd
  have hS0 : S ≠ ∅ := fun h => hu0 (by simp [sumSub8, h])
  have hT0 : T ≠ ∅ := fun h => hv0 (by simp [sumSub8, h])
  have hST0 : symmDiff S T ≠ ∅ := fun h => huv0 (by rw [hxor, h]; simp [sumSub8])
  have hDD_disj : ∀ A B : Finset (Fin 8), A ≠ ∅ → B ≠ ∅ → A ≠ B →
      O.sumSub8 A ∈ O.setD → O.sumSub8 B ∈ O.setD →
      symp (O.sumSub8 A) (O.sumSub8 B) = 0 → M A ∩ M B = ∅ := by
    intro A B _ _ hAB hAD hBD hsAB
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hiA, hiB⟩ := mem_inter.mp hi
    simp only [M, mem_filter, mem_univ, true_and] at hiA hiB
    have hAc := (O.mem_setD_iff_card A).mp hAD
    have hBc := (O.mem_setD_iff_card B).mp hBD
    have hcomm : (A.card * B.card - (A ∩ B).card) % 2 = 0 := by
      rw [O.symp_sumSub8 A B, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hsAB; exact hsAB
    revert hiA hiB
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hiA hiB
      have hlastX : ∀ X : Finset (Fin 8),
          (X.card = 1 ∨ X.card = 2 ∨ X.card = 7 ∨ X.card = 8) →
          qform (O.sumSub8 X) = symp (O.pts (Fin.last 8)) (O.sumSub8 X) → X.card = 7 ∨ X.card = 8 := by
        intro X hXc hq
        rw [O.qform_sumSub8 X, O.symp_last_sumSub8 X] at hq
        rcases hXc with h | h | h | h
        · rw [h] at hq; exact absurd hq (by decide)
        · rw [h] at hq; exact absurd hq (by decide)
        · exact Or.inl h
        · exact Or.inr h
      have hA78 := hlastX A hAc hiA
      have hB78 := hlastX B hBc hiB
      have hi_le1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have hi_le2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have hi_ge : A.card + B.card ≤ 8 + (A ∩ B).card := by
        have hu8 : (A ∪ B).card ≤ 8 := (Finset.card_le_univ _).trans (by simp)
        have hiu := Finset.card_union_add_card_inter A B; omega
      rcases hA78 with hA7 | hA8 <;> rcases hB78 with hB7 | hB8
      · have hlt7 : (A ∩ B).card < 7 := by
          by_contra hge
          have hsub1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hsub2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hAB (hsub1.symm.trans hsub2)
        rw [hA7, hB7] at hcomm; omega
      · have hB_u : B = univ := Finset.eq_univ_of_card B (by simpa using hB8)
        have : (A ∩ B).card = 7 := by rw [hB_u, Finset.inter_univ, hA7]
        rw [hA7, hB8, this] at hcomm; norm_num at hcomm
      · have hA_u : A = univ := Finset.eq_univ_of_card A (by simpa using hA8)
        have : (A ∩ B).card = 7 := by rw [hA_u, Finset.univ_inter, hB7]
        rw [hA8, hB7, this] at hcomm; norm_num at hcomm
      · exact hAB ((Finset.eq_univ_of_card A (by simpa using hA8)).trans
          (Finset.eq_univ_of_card B (by simpa using hB8)).symm)
    · intro hiA hiB
      have hkX : ∀ X : Finset (Fin 8),
          (X.card = 1 ∨ X.card = 2 ∨ X.card = 7 ∨ X.card = 8) →
          qform (O.sumSub8 X) = symp (O.pts k.castSucc) (O.sumSub8 X) →
          ((X.card = 1 ∨ X.card = 2) ∧ k ∈ X) ∨ (X.card = 7 ∧ k ∉ X) := by
        intro X hXc hq
        rw [O.qform_sumSub8 X, O.symp_pt_sumSub8 k X] at hq
        rcases hXc with h | h | h | h <;> by_cases hk : k ∈ X
        · exact Or.inl ⟨Or.inl h, hk⟩
        · rw [h, ite_eq_right hk] at hq; exact absurd hq (by decide)
        · exact Or.inl ⟨Or.inr h, hk⟩
        · rw [h, ite_eq_right hk] at hq; exact absurd hq (by decide)
        · rw [h, ite_eq_left hk] at hq; exact absurd hq (by decide)
        · exact Or.inr ⟨h, hk⟩
        · rw [h, ite_eq_left hk] at hq; exact absurd hq (by decide)
        · exact absurd ((Finset.eq_univ_of_card X (by simpa using h)).symm ▸ mem_univ k) hk
      have hAk := hkX A hAc hiA
      have hBk := hkX B hBc hiB
      have hi_le1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have hi_le2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      rcases hAk with ⟨hA12, hkA⟩ | ⟨hA7, hkA⟩ <;> rcases hBk with ⟨hB12, hkB⟩ | ⟨hB7, hkB⟩
      · have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨k, mem_inter.mpr ⟨hkA, hkB⟩⟩
        rcases hA12 with hA1 | hA2 <;> rcases hB12 with hB1 | hB2
        · exact hAB ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
        · rw [hA1, hB2] at hcomm; omega
        · rw [hA2, hB1] at hcomm; omega
        · have hlt2 : (A ∩ B).card < 2 := by
            by_contra hge
            exact hAB ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
          rw [hA2, hB2] at hcomm; omega
      · have hBe : B = univ.erase k := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact mem_erase.mpr ⟨fun h => hkB (h ▸ hx), mem_univ x⟩
          · rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin, hB7]
        have hABe : A ∩ B = A.erase k := by ext x; rw [hBe]; simp [and_comm]
        have hic : (A ∩ B).card = A.card - 1 := by rw [hABe, Finset.card_erase_of_mem hkA]
        rcases hA12 with hA1 | hA2
        · rw [hA1, hB7, hic, hA1] at hcomm; norm_num at hcomm
        · rw [hA2, hB7, hic, hA2] at hcomm; norm_num at hcomm
      · have hAe : A = univ.erase k := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact mem_erase.mpr ⟨fun h => hkA (h ▸ hx), mem_univ x⟩
          · rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin, hA7]
        have hABe : A ∩ B = B.erase k := by ext x; rw [hAe]; simp
        have hic : (A ∩ B).card = B.card - 1 := by rw [hABe, Finset.card_erase_of_mem hkB]
        rcases hB12 with hB1 | hB2
        · rw [hA7, hB1, hic, hB1] at hcomm; norm_num at hcomm
        · rw [hA7, hB2, hic, hB2] at hcomm; norm_num at hcomm
      · have hAe : A = univ.erase k := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact mem_erase.mpr ⟨fun h => hkA (h ▸ hx), mem_univ x⟩
          · rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin, hA7]
        have hBe : B = univ.erase k := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact mem_erase.mpr ⟨fun h => hkB (h ▸ hx), mem_univ x⟩
          · rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin, hB7]
        exact hAB (hAe.trans hBe.symm)
  rw [hmemU, hxor]
  constructor
  · intro hne
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hneST : S ≠ T := fun h => hST0 (by rw [h, symmDiff_self]; rfl)
      rw [hDD_disj S T hS0 hT0 hneST h1 h2 huv] at hne
      exact Finset.not_nonempty_empty hne
    · rintro ⟨h1, h3⟩
      have hne13 : S ≠ symmDiff S T := fun h => hT0 (by
        have h0 : O.sumSub8 T = 0 := by
          calc O.sumSub8 T = O.sumSub8 S + (O.sumSub8 S + O.sumSub8 T) := by rw [← add_assoc, pt_add_self, zero_add]
            _ = O.sumSub8 S + O.sumSub8 (symmDiff S T) := by rw [hxor]
            _ = O.sumSub8 S + O.sumSub8 S := by rw [← h]
            _ = 0 := pt_add_self _
        exact O.sumSub8_inj (h0.trans (by simp [sumSub8])))
      have hs13 : symp (O.sumSub8 S) (O.sumSub8 (symmDiff S T)) = 0 := by
        rw [← hxor, symp_add_right, symp_self, huv, zero_add]
      rw [hM_eq1, hDD_disj S (symmDiff S T) hS0 hST0 hne13 h1 h3 hs13] at hne
      exact Finset.not_nonempty_empty hne
    · rintro ⟨h2, h3⟩
      have hne23 : T ≠ symmDiff S T := fun h => hS0 (by
        have h0 : O.sumSub8 S = 0 := by
          calc O.sumSub8 S = (O.sumSub8 S + O.sumSub8 T) + O.sumSub8 T := by rw [add_assoc, pt_add_self, add_zero]
            _ = O.sumSub8 (symmDiff S T) + O.sumSub8 T := by rw [hxor]
            _ = O.sumSub8 T + O.sumSub8 T := by rw [← h]
            _ = 0 := pt_add_self _
        exact O.sumSub8_inj (h0.trans (by simp [sumSub8])))
      have hs23 : symp (O.sumSub8 T) (O.sumSub8 (symmDiff S T)) = 0 := by
        rw [← hxor, symp_add_right, symp_comm (O.sumSub8 T) (O.sumSub8 S), huv, symp_self, add_zero]
      rw [hM_eq2, hDD_disj T (symmDiff S T) hT0 hST0 hne23 h2 h3 hs23] at hne
      exact Finset.not_nonempty_empty hne
  · rintro ⟨h12, h13, h23⟩
    have hU_ge5 : ∀ A : Finset (Fin 8), A ≠ ∅ → O.sumSub8 A ∉ O.setD → 5 ≤ (M A).card := by
      intro A hA0 hAnD
      have hAc := (O.mem_setD_iff_card A).not.mp hAnD
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
      have hle : A.card ≤ 8 := (Finset.card_le_univ A).trans (by simp)
      rw [hM_card A hA0]
      have h3456 : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
      rcases h3456 with h | h | h | h <;> rw [h] <;> norm_num
    have hpig : ∀ X Y : Finset (Fin 9), 5 ≤ X.card → 5 ≤ Y.card → (X ∩ Y).Nonempty := by
      intro X Y hX hY
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hu : (X ∪ Y).card ≤ 9 := (Finset.card_le_univ _).trans (by simp)
      have hiu := Finset.card_union_add_card_inter X Y
      rw [hemp, Finset.card_empty, add_zero] at hiu
      omega
    by_cases hSD : O.sumSub8 S ∈ O.setD
    · have hTnD : O.sumSub8 T ∉ O.setD := fun h => h12 ⟨hSD, h⟩
      have hSTnD : O.sumSub8 (symmDiff S T) ∉ O.setD := fun h => h13 ⟨hSD, h⟩
      rw [hM_eq2]
      exact hpig (M T) (M (symmDiff S T)) (hU_ge5 T hT0 hTnD) (hU_ge5 (symmDiff S T) hST0 hSTnD)
    · by_cases hTD : O.sumSub8 T ∈ O.setD
      · have hSTnD : O.sumSub8 (symmDiff S T) ∉ O.setD := fun h => h23 ⟨hTD, h⟩
        rw [hM_eq1]
        exact hpig (M S) (M (symmDiff S T)) (hU_ge5 S hS0 hSD) (hU_ge5 (symmDiff S T) hST0 hSTnD)
      · exact hpig (M S) (M T) (hU_ge5 S hS0 hSD) (hU_ge5 T hT0 hTD)

/-- **Automatic 10th-Quadric Closure:** For EVERY ovoid `O ⊂ Q⁺(7,2)`, the union of its 9
ovoid-indexed hyperbolic quadrics AUTOMATICALLY contains ALL `1,575` lines (`9,450` flags) of the
symmetric hyperbolic quadric `Q₀⁺(7,2)`. -/
theorem q0_subset_unionFlags (O : Ovoid4) : flags (realPoints 4) ⊆ O.unionFlags := by
  rw [← TrialityResiduals.q7pFlags_def]
  intro ⟨u, v⟩ hp
  obtain ⟨huR, hvR, huvR, huv⟩ := TrialityResiduals.mem_q7pFlags.mp hp
  have hpA : (u, v) ∈ allFlags4 := mem_allFlags4.mpr
    ⟨(mem_real4.mp huR).1, (mem_real4.mp hvR).1, (mem_real4.mp huvR).1, huv⟩
  rw [O.mem_unionFlags_iff hpA]
  have hRD : ∀ x ∈ realPoints 4, x ∈ O.setD → ∃ i : Fin 9, x = O.pts i := by
    intro x hxR hxD
    rw [setD_def] at hxD
    have hqx : qform x = 0 := (mem_real4.mp hxR).2
    rcases mem_union.mp hxD with h1 | h2
    · obtain ⟨i, _, hi⟩ := mem_image.mp h1; exact ⟨i, hi.symm⟩
    · obtain ⟨⟨i, j⟩, hij, heq⟩ := mem_image.mp h2
      have hne : i ≠ j := (mem_filter.mp hij).2.ne
      have hq1 : qform x = 1 := by
        rw [← heq, qform_add, O.on_q7p i, O.on_q7p j, O.anticomm i j hne]; simp
      rw [hqx] at hq1; exact absurd hq1 (by decide)
  have hno : ∀ a b, a ∈ realPoints 4 → b ∈ realPoints 4 → a ≠ b → symp a b = 0 →
      ¬ (a ∈ O.setD ∧ b ∈ O.setD) := by
    intro a b haR hbR hab hsab ⟨haD, hbD⟩
    obtain ⟨i, rfl⟩ := hRD a haR haD
    obtain ⟨j, rfl⟩ := hRD b hbR hbD
    have hij : i ≠ j := fun h => hab (by rw [h])
    rw [O.anticomm i j hij] at hsab; exact absurd hsab (by decide)
  have hu0 : u ≠ 0 := (mem_real4.mp huR).1
  have hv0 : v ≠ 0 := (mem_real4.mp hvR).1
  have huv0 : u + v ≠ 0 := (mem_real4.mp huvR).1
  refine ⟨hno u v huR hvR (fun h => huv0 (by rw [h, pt_add_self])) huv,
    hno u (u + v) huR huvR (fun h => hv0 (by
      calc v = u + (u + v) := by rw [← add_assoc, pt_add_self, zero_add]
        _ = u + u := by rw [← h]
        _ = 0 := pt_add_self _)) (by rw [symp_add_right, symp_self, huv, zero_add]),
    hno v (u + v) hvR huvR (fun h => hu0 (by
      calc u = (u + v) + v := by rw [add_assoc, pt_add_self, add_zero]
        _ = v + v := by rw [← h]
        _ = 0 := pt_add_self _)) (by rw [symp_add_right, symp_comm v u, huv, symp_self, add_zero])⟩

lemma unionFlags_subset_allFlags4 (O : Ovoid4) : O.unionFlags ⊆ allFlags4 := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨h1, h2, h12, hs⟩ := mem_flags.mp hi
  exact mem_allFlags4.mpr ⟨mem_allPts4.mp (mem_filter.mp h1).1,
    mem_allPts4.mp (mem_filter.mp h2).1, mem_allPts4.mp (mem_filter.mp h12).1, hs⟩

/-- Exact cardinality of the union flags (`6 * 4,725 = 28,350`; complement = `6 * 630 = 3,780`). -/
theorem card_unionFlags (O : Ovoid4) : O.unionFlags.card = 6 * 4725 := by
  classical
  set C1 := allFlags4.filter fun p => p.1 ∈ O.setD ∧ p.2 ∈ O.setD
  set C2 := allFlags4.filter fun p => p.1 ∈ O.setD ∧ p.1 + p.2 ∈ O.setD
  set C3 := allFlags4.filter fun p => p.2 ∈ O.setD ∧ p.1 + p.2 ∈ O.setD
  have hsubU : O.unionFlags ⊆ allFlags4 := O.unionFlags_subset_allFlags4
  have hno3 : ∀ p ∈ allFlags4, ¬ (p.1 ∈ O.setD ∧ p.2 ∈ O.setD ∧ p.1 + p.2 ∈ O.setD) := by
    intro p hp ⟨h1, h2, h12⟩
    exact O.not_all_three_in_setD h1 h2 h12 (mem_allFlags4.mp hp).2.2.2
  have hpart : allFlags4 = O.unionFlags ∪ (C1 ∪ (C2 ∪ C3)) := by
    ext p
    simp only [mem_union, C1, C2, C3, mem_filter]
    constructor
    · intro hp
      by_cases hU : p ∈ O.unionFlags
      · exact Or.inl hU
      · rw [O.mem_unionFlags_iff hp] at hU
        tauto
    · rintro (hU | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
      · exact hsubU hU
      · exact hp
      · exact hp
      · exact hp
  have hd23 : Disjoint C2 C3 := by
    rw [Finset.disjoint_left]; intro p h2 h3
    exact hno3 p (mem_filter.mp h2).1 ⟨(mem_filter.mp h2).2.1, (mem_filter.mp h3).2.1, (mem_filter.mp h2).2.2⟩
  have hd123 : Disjoint C1 (C2 ∪ C3) := by
    rw [Finset.disjoint_left]; intro p h1 h23
    rcases mem_union.mp h23 with h2 | h3
    · exact hno3 p (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
    · exact hno3 p (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h3).2.2⟩
  have hd0 : Disjoint O.unionFlags (C1 ∪ (C2 ∪ C3)) := by
    rw [Finset.disjoint_left]; intro p hU hC
    have hnot := (O.mem_unionFlags_iff (hsubU hU)).mp hU
    rcases mem_union.mp hC with h1 | h23
    · exact hnot.1 (mem_filter.mp h1).2
    · rcases mem_union.mp h23 with h2 | h3
      · exact hnot.2.1 (mem_filter.mp h2).2
      · exact hnot.2.2 (mem_filter.mp h3).2
  have hC12 : C1.card = C2.card := by
    refine Finset.card_nbij' (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.1 + p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huD, hvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvD hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, huD, by rwa [huuv]⟩
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huD, huvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD huvD hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, huD, huvD⟩
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by dsimp only; rw [← add_assoc, pt_add_self, zero_add])
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by dsimp only; rw [← add_assoc, pt_add_self, zero_add])
  have hC13 : C1.card = C3.card := by
    refine Finset.card_nbij' (fun p => (p.1 + p.2, p.2)) (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huD, hvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvD hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, hvD, by rwa [huvv]⟩
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, hvD, huvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at hvD huvD hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, huvD, hvD⟩
    · intro ⟨u, v⟩ _; exact Prod.ext (by dsimp only; rw [add_assoc, pt_add_self, add_zero]) rfl
    · intro ⟨u, v⟩ _; exact Prod.ext (by dsimp only; rw [add_assoc, pt_add_self, add_zero]) rfl
  have hC1_card : C1.card = 1260 := by
    let Dsub : Finset (Finset (Fin 8)) :=
      univ.filter fun S => S.card = 1 ∨ S.card = 2 ∨ S.card = 7 ∨ S.card = 8
    let Psub : Finset (Finset (Fin 8) × Finset (Fin 8)) :=
      (Dsub ×ˢ Dsub).filter fun q => q.1 ≠ q.2 ∧ (q.1.card * q.2.card - (q.1 ∩ q.2).card) % 2 = 0
    have hDsub_card : Dsub.card = 45 := by decide
    have hdeg28 : ∀ S ∈ Dsub,
        (Dsub.filter fun T => S ≠ T ∧ (S.card * T.card - (S ∩ T).card) % 2 = 0).card = 28 := by
      intro S hS
      have hSc := (mem_filter.mp hS).2
      rcases hSc with h1 | h2 | h7 | h8
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        set E := (univ : Finset (Fin 8)).erase a
        have hE7 : E.card = 7 := by simp [E]
        have hEq : (Dsub.filter fun T => {a} ≠ T ∧ (({a} : Finset (Fin 8)).card * T.card - ({a} ∩ T).card) % 2 = 0) =
            E.powersetCard 2 ∪ (E.powersetCard 6).image (insert a) := by
          ext T
          simp only [Dsub, mem_filter, mem_univ, true_and, mem_union, Finset.mem_powersetCard,
            mem_image, Finset.card_singleton, one_mul]
          have ha_not_E : a ∉ E := Finset.notMem_erase a univ
          constructor
          · rintro ⟨hTc, hne, hcomm⟩
            by_cases haT : a ∈ T
            · have hinter : ({a} ∩ T).card = 1 := by
                rw [show ({a} : Finset (Fin 8)) ∩ T = {a} by ext x; simp [haT]]; simp
              rw [hinter] at hcomm
              rcases hTc with hT1 | hT2 | hT7 | hT8
              · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hT1
                exact absurd (by rw [mem_singleton.mp haT]) hne
              · rw [hT2] at hcomm; norm_num at hcomm
              · right; refine ⟨T.erase a, ⟨?_, by rw [Finset.card_erase_of_mem haT, hT7]⟩, Finset.insert_erase haT⟩
                intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
              · rw [hT8] at hcomm; norm_num at hcomm
            · have hinter : ({a} ∩ T).card = 0 := by
                rw [Finset.card_eq_zero]; ext x; simp; rintro rfl; exact haT
              rw [hinter, Nat.sub_zero] at hcomm
              have hsubE : T ⊆ E := fun x hx => mem_erase.mpr ⟨fun h => haT (h ▸ hx), mem_univ x⟩
              have hTle7 : T.card ≤ 7 := (Finset.card_le_card hsubE).trans (by rw [hE7])
              rcases hTc with hT1 | hT2 | hT7 | hT8
              · rw [hT1] at hcomm; norm_num at hcomm
              · exact Or.inl ⟨hsubE, hT2⟩
              · rw [hT7] at hcomm; norm_num at hcomm
              · omega
          · rintro (⟨hsubE, hT2⟩ | ⟨U, ⟨hsubE, hU6⟩, rfl⟩)
            · have haT : a ∉ T := fun h => ha_not_E (hsubE h)
              have hinter : ({a} ∩ T).card = 0 := by
                rw [Finset.card_eq_zero]; ext x; simp; rintro rfl; exact haT
              refine ⟨Or.inr (Or.inl hT2), fun h => by rw [← h] at hT2; simp at hT2, ?_⟩
              rw [hinter, hT2]
            · have haU : a ∉ U := fun h => ha_not_E (hsubE h)
              have hT7 : (insert a U).card = 7 := by rw [Finset.card_insert_of_notMem haU, hU6]
              have hinter : ({a} ∩ insert a U).card = 1 := by
                rw [show ({a} : Finset (Fin 8)) ∩ insert a U = {a} by
                  ext x; simp only [mem_inter, mem_singleton, mem_insert]; tauto]
                simp
              refine ⟨Or.inr (Or.inr (Or.inl hT7)), fun h => by rw [← h] at hT7; simp at hT7, ?_⟩
              rw [hinter, hT7]
        have hdisj : Disjoint (E.powersetCard 2) ((E.powersetCard 6).image (insert a)) := by
          rw [Finset.disjoint_left]; intro T h1 h2
          obtain ⟨U, _, rfl⟩ := mem_image.mp h2
          exact (Finset.notMem_erase a univ) ((Finset.mem_powersetCard.mp h1).1 (mem_insert_self a U))
        have hinj : ∀ U ∈ E.powersetCard 6, ∀ V ∈ E.powersetCard 6, insert a U = insert a V → U = V := by
          intro U hU V hV heq
          have haU : a ∉ U := fun h => (Finset.notMem_erase a univ) ((Finset.mem_powersetCard.mp hU).1 h)
          have haV : a ∉ V := fun h => (Finset.notMem_erase a univ) ((Finset.mem_powersetCard.mp hV).1 h)
          have := congrArg (fun X => X.erase a) heq
          rwa [Finset.erase_insert haU, Finset.erase_insert haV] at this
        rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (fun U hU V hV h => hinj U hU V hV h),
          Finset.card_powersetCard, Finset.card_powersetCard, hE7]
        decide
      · set E := (univ : Finset (Fin 8)) \ S
        have hE6 : E.card = 6 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, h2]
        have hEq : (Dsub.filter fun T => S ≠ T ∧ (S.card * T.card - (S ∩ T).card) % 2 = 0) =
            (E.powersetCard 1 ∪ E.powersetCard 2) ∪ (((E.powersetCard 5).image (fun U => S ∪ U)) ∪ {univ}) := by
          ext T
          simp only [Dsub, mem_filter, mem_univ, true_and, mem_union, Finset.mem_powersetCard,
            mem_image, mem_singleton, h2]
          constructor
          · rintro ⟨hTc, hne, hcomm⟩
            have hi_le : (S ∩ T).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (by rw [h2])
            have hi_even : (S ∩ T).card = 0 ∨ (S ∩ T).card = 2 := by omega
            rcases hi_even with hi0 | hi2
            · have hsubE : T ⊆ E := by
                intro x hx; refine mem_sdiff.mpr ⟨mem_univ x, fun hxS => ?_⟩
                have : x ∈ S ∩ T := mem_inter.mpr ⟨hxS, hx⟩
                rw [Finset.card_eq_zero.mp hi0] at this; exact notMem_empty x this
              have hTle6 : T.card ≤ 6 := (Finset.card_le_card hsubE).trans (by rw [hE6])
              rcases hTc with hT1 | hT2 | hT7 | hT8
              · exact Or.inl (Or.inl ⟨hsubE, hT1⟩)
              · exact Or.inl (Or.inr ⟨hsubE, hT2⟩)
              · omega
              · omega
            · have hSTsub : S ⊆ T := by
                have hSeq : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, hi2])
                rw [← hSeq]; exact Finset.inter_subset_right
              rcases hTc with hT1 | hT2 | hT7 | hT8
              · have := Finset.card_le_card hSTsub; omega
              · exact absurd (Finset.eq_of_subset_of_card_le hSTsub (by rw [h2, hT2])) hne
              · right; left; refine ⟨T \ S, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hSTsub⟩
                · intro x hx; exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
                · rw [Finset.card_sdiff_of_subset hSTsub, hT7, h2]
              · right; right; exact Finset.eq_univ_of_card T (by simpa using hT8)
          · rintro ((⟨hsubE, hT1⟩ | ⟨hsubE, hT2⟩) | (⟨U, ⟨hsubE, hU5⟩, rfl⟩ | rfl))
            · have hi0 : (S ∩ T).card = 0 := by
                rw [Finset.card_eq_zero]; ext x; simp; intro hxS hxT; exact (mem_sdiff.mp (hsubE hxT)).2 hxS
              refine ⟨Or.inl hT1, fun h => by rw [← h] at hT1; omega, ?_⟩; rw [hi0, hT1]
            · have hi0 : (S ∩ T).card = 0 := by
                rw [Finset.card_eq_zero]; ext x; simp; intro hxS hxT; exact (mem_sdiff.mp (hsubE hxT)).2 hxS
              refine ⟨Or.inr (Or.inl hT2), fun h => by rw [h, Finset.inter_self, hT2] at hi0; omega, ?_⟩
              rw [hi0, hT2]
            · have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU => (mem_sdiff.mp (hsubE hxU)).2 hxS
              have hT7 : (S ∪ U).card = 7 := by rw [Finset.card_union_of_disjoint hdisj, h2, hU5]
              have hi2 : (S ∩ (S ∪ U)).card = 2 := by rw [Finset.inter_eq_left.mpr Finset.subset_union_left, h2]
              refine ⟨Or.inr (Or.inr (Or.inl hT7)), fun h => by rw [← h] at hT7; omega, ?_⟩
              rw [hi2, hT7]
            · have hi2 : (S ∩ univ).card = 2 := by rw [Finset.inter_univ, h2]
              have hu8 : (univ : Finset (Fin 8)).card = 8 := by simp
              refine ⟨Or.inr (Or.inr (Or.inr hu8)), fun h => by rw [← h] at hu8; omega, ?_⟩
              rw [hi2, hu8]
        have hd12 : Disjoint (E.powersetCard 1) (E.powersetCard 2) := by
          rw [Finset.disjoint_left]; intro T h1 h2; have := (Finset.mem_powersetCard.mp h1).2
          have := (Finset.mem_powersetCard.mp h2).2; omega
        have hd34 : Disjoint ((E.powersetCard 5).image (fun U => S ∪ U)) {univ} := by
          rw [Finset.disjoint_singleton_right]; intro hmem
          obtain ⟨U, hU, heq⟩ := mem_image.mp hmem
          have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
            (mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 hxU)).2 hxS
          have h7 : (S ∪ U).card = 7 := by rw [Finset.card_union_of_disjoint hdisj, h2, (Finset.mem_powersetCard.mp hU).2]
          rw [heq] at h7; simp at h7
        have hd_lr : Disjoint (E.powersetCard 1 ∪ E.powersetCard 2)
            (((E.powersetCard 5).image (fun U => S ∪ U)) ∪ {univ}) := by
          rw [Finset.disjoint_left]; intro T hL hR
          have hTle2 : T.card ≤ 2 := by
            rcases mem_union.mp hL with h | h <;> have := (Finset.mem_powersetCard.mp h).2 <;> omega
          rcases mem_union.mp hR with h | h
          · obtain ⟨U, hU, rfl⟩ := mem_image.mp h
            have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
              (mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 hxU)).2 hxS
            have := Finset.card_union_of_disjoint hdisj
            have := (Finset.mem_powersetCard.mp hU).2; omega
          · rw [mem_singleton.mp h] at hTle2; simp at hTle2
        have hinj : Set.InjOn (fun U => S ∪ U) ↑(E.powersetCard 5) := by
          intro U hU V hV heq
          have hdU : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
            (mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 hxU)).2 hxS
          have hdV : Disjoint S V := Finset.disjoint_left.mpr fun x hxS hxV =>
            (mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV)).1 hxV)).2 hxS
          have := congrArg (fun X => X \ S) heq
          rwa [Finset.union_sdiff_cancel_left hdU, Finset.union_sdiff_cancel_left hdV] at this
        rw [hEq, Finset.card_union_of_disjoint hd_lr, Finset.card_union_of_disjoint hd12,
          Finset.card_union_of_disjoint hd34, Finset.card_image_of_injOn hinj,
          Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_singleton, hE6]
        decide
      · have hcomp1 : (univ \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, h7]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcomp1
        have hSe : S = univ.erase a := by
          ext x
          have hx : x ∈ univ \ S ↔ x = a := by rw [ha, mem_singleton]
          simp only [mem_sdiff, mem_univ, true_and, mem_erase, and_true] at hx ⊢
          tauto
        set E := (univ : Finset (Fin 8)).erase a
        have hE7 : E.card = 7 := by simp [E]
        have hEq : (Dsub.filter fun T => S ≠ T ∧ (S.card * T.card - (S ∩ T).card) % 2 = 0) =
            E.powersetCard 1 ∪ E.powersetCard 2 := by
          ext T
          simp only [Dsub, mem_filter, mem_univ, true_and, mem_union, Finset.mem_powersetCard, h7]
          have hinter_eq : S ∩ T = T.erase a := by ext x; rw [hSe]; simp [E]
          constructor
          · rintro ⟨hTc, hne, hcomm⟩
            have haT : a ∉ T := by
              intro haT
              have hic : (S ∩ T).card = T.card - 1 := by rw [hinter_eq, Finset.card_erase_of_mem haT]
              have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, haT⟩
              rw [hic] at hcomm; omega
            have hsubE : T ⊆ E := fun x hx => mem_erase.mpr ⟨fun h => haT (h ▸ hx), mem_univ x⟩
            have hTle7 : T.card ≤ 7 := (Finset.card_le_card hsubE).trans (by rw [hE7])
            rcases hTc with hT1 | hT2 | hT7 | hT8
            · exact Or.inl ⟨hsubE, hT1⟩
            · exact Or.inr ⟨hsubE, hT2⟩
            · exact absurd (Finset.eq_of_subset_of_card_le hsubE (by rw [hE7, hT7])).symm (by rwa [hSe] at hne)
            · omega
          · rintro (⟨hsubE, hT1⟩ | ⟨hsubE, hT2⟩)
            · have haT : a ∉ T := fun h => (Finset.notMem_erase a univ) (hsubE h)
              have hic : (S ∩ T).card = T.card := by rw [hinter_eq, Finset.erase_eq_of_notMem haT]
              refine ⟨Or.inl hT1, fun h => by rw [← h] at hT1; omega, ?_⟩; rw [hic, hT1]
            · have haT : a ∉ T := fun h => (Finset.notMem_erase a univ) (hsubE h)
              have hic : (S ∩ T).card = T.card := by rw [hinter_eq, Finset.erase_eq_of_notMem haT]
              refine ⟨Or.inr (Or.inl hT2), fun h => by rw [← h] at hT2; omega, ?_⟩; rw [hic, hT2]
        have hdisj : Disjoint (E.powersetCard 1) (E.powersetCard 2) := by
          rw [Finset.disjoint_left]; intro T h1 h2; have := (Finset.mem_powersetCard.mp h1).2
          have := (Finset.mem_powersetCard.mp h2).2; omega
        rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard, hE7]
        decide
      · have hSu : S = univ := Finset.eq_univ_of_card S (by simpa using h8)
        subst hSu
        have hEq : (Dsub.filter fun T => univ ≠ T ∧ ((univ : Finset (Fin 8)).card * T.card - (univ ∩ T).card) % 2 = 0) =
            (univ : Finset (Fin 8)).powersetCard 2 := by
          ext T
          simp only [Dsub, mem_filter, mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ,
            Finset.card_univ, Fintype.card_fin, Finset.univ_inter]
          constructor
          · rintro ⟨hTc, hne, hcomm⟩
            rcases hTc with hT1 | hT2 | hT7 | hT8
            · rw [hT1] at hcomm; norm_num at hcomm
            · exact hT2
            · rw [hT7] at hcomm; norm_num at hcomm
            · exact absurd (Finset.eq_univ_of_card T (by simpa using hT8)).symm hne
          · intro hT2
            refine ⟨Or.inr (Or.inl hT2), fun h => by rw [← h] at hT2; simp at hT2, ?_⟩
            rw [hT2]
        rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        decide
    have hPsub : Psub.card = 1260 := by
      have hfib : Psub.card = ∑ S ∈ Dsub, (Dsub.filter fun T => S ≠ T ∧ (S.card * T.card - (S ∩ T).card) % 2 = 0).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.card_filter]
      rw [hfib, Finset.sum_congr rfl hdeg28, Finset.sum_const, hDsub_card]
      norm_num
    rw [← hPsub]
    refine Finset.card_nbij' (fun p => (Classical.choose (O.sumSub8_surj p.1),
        Classical.choose (O.sumSub8_surj p.2)))
      (fun q => (O.sumSub8 q.1, O.sumSub8 q.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huD, hvD⟩ := mem_filter.mp hp
      obtain ⟨_, _, huv0, hs⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvD huv0 hs
      set S := Classical.choose (O.sumSub8_surj u)
      set T := Classical.choose (O.sumSub8_surj v)
      have hSu : O.sumSub8 S = u := Classical.choose_spec (O.sumSub8_surj u)
      have hTv : O.sumSub8 T = v := Classical.choose_spec (O.sumSub8_surj v)
      rw [← hSu] at huD hs huv0; rw [← hTv] at hvD hs huv0
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (O.mem_setD_iff_card S).mp huD⟩,
        mem_filter.mpr ⟨mem_univ _, (O.mem_setD_iff_card T).mp hvD⟩⟩, ?_, ?_⟩
      · intro h; exact huv0 (by rw [show S = T from h, pt_add_self])
      · rw [O.symp_sumSub8 S T, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at hs; exact hs
    · intro ⟨S, T⟩ hq
      obtain ⟨hqP, hne, hcomm⟩ := mem_filter.mp hq
      obtain ⟨hSD, hTD⟩ := mem_product.mp hqP
      have huD : O.sumSub8 S ∈ O.setD := (O.mem_setD_iff_card S).mpr (mem_filter.mp hSD).2
      have hvD : O.sumSub8 T ∈ O.setD := (O.mem_setD_iff_card T).mpr (mem_filter.mp hTD).2
      have huv0 : O.sumSub8 S + O.sumSub8 T ≠ 0 := fun h => hne (O.sumSub8_inj (pt_eq_of_add_eq_zero h))
      have hs : symp (O.sumSub8 S) (O.sumSub8 T) = 0 := by
        rw [O.symp_sumSub8 S T, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]; exact hcomm
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨mem_allPts4.mp (O.setD_subset_allPts4 huD),
        mem_allPts4.mp (O.setD_subset_allPts4 hvD), huv0, hs⟩, huD, hvD⟩
    · intro ⟨u, v⟩ _; exact Prod.ext (Classical.choose_spec (O.sumSub8_surj u))
        (Classical.choose_spec (O.sumSub8_surj v))
    · intro ⟨S, T⟩ _; exact Prod.ext (O.sumSub8_inj (Classical.choose_spec (O.sumSub8_surj (O.sumSub8 S))))
        (O.sumSub8_inj (Classical.choose_spec (O.sumSub8_surj (O.sumSub8 T))))
  have htot : allFlags4.card = O.unionFlags.card + (C1.card + (C2.card + C3.card)) := by
    rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd23]
  have hFA : allFlags4.card = 32130 := card_allFlags4
  omega

/-- Exact bipartite cubic trace identity for `ℒ_{9Q}(O)`. -/
theorem trace_bipartite_eq_unionFlags (O : Ovoid4) (f : Pt 4 → ℝ) :
    (opA O.setU f ^ 3 + 3 * opA O.setU f ^ 2 * opA O.setD f).trace =
      ((16 : ℝ) : ℂ) * ∑ p ∈ O.unionFlags,
        ((f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 : ℝ) : ℂ) := by
  classical
  set G : Pt 4 × Pt 4 → ℂ := fun p =>
    ((f p.1 : ℝ) : ℂ) * ((f p.2 : ℝ) : ℂ) * ((f (p.1 + p.2) : ℝ) : ℂ) * tau p.1 p.2
  have hU2D : (opA O.setU f ^ 2 * opA O.setD f).trace =
      (16 : ℂ) * ∑ p ∈ (O.setU ×ˢ O.setU).filter (fun p => p.1 + p.2 ∈ O.setD ∧ symp p.1 p.2 = 0), G p := by
    have h1 : (opA O.setU f ^ 2 * opA O.setD f).trace =
        (2 : ℂ) ^ 4 * ∑ p ∈ (O.setU ×ˢ O.setU).filter (fun p => p.1 + p.2 ∈ O.setD), G p := by
      rw [pow_two, opA_mul_opA, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum,
        Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul_opA, smul_eq_mul]
      by_cases hmem : u + v ∈ O.setD
      · simp only [hmem, ↓reduceIte, G]; ring
      · simp [hmem]
    have h2 : ∑ p ∈ ((O.setU ×ˢ O.setU).filter (fun p => p.1 + p.2 ∈ O.setD)).filter
        (fun p => ¬ symp p.1 p.2 = 0), G p = 0 := by
      refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hs : symp p.1 p.2 = 1 := (zmod2_cases _).resolve_left (mem_filter.mp hp).2
        simp only [G]; rw [tau_swap p.1 p.2, hs, eps_one, add_comm p.2 p.1]; ring
      · intro p hp _ hfix
        have hs : ¬ symp p.1 p.2 = 0 := (mem_filter.mp hp).2
        have h12 : p.2 = p.1 := congrArg Prod.fst hfix
        exact hs (by rw [h12, symp_self])
      · intro p hp
        rcases mem_filter.mp hp with ⟨hp1, hs⟩
        rcases mem_filter.mp hp1 with ⟨hp2, hsum⟩
        rcases mem_product.mp hp2 with ⟨ha, hb⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, by simpa [add_comm] using hsum⟩,
          by simpa [symp_comm] using hs⟩
      · intro _ _; rfl
    rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun p : Pt 4 × Pt 4 => symp p.1 p.2 = 0),
      h2, add_zero, Finset.filter_filter]
    norm_num
  set F30 := flags O.setU
  set F21c := allFlags4.filter fun p => p.1 ∈ O.setU ∧ p.2 ∈ O.setU ∧ p.1 + p.2 ∈ O.setD
  set F21a := allFlags4.filter fun p => p.1 ∈ O.setD ∧ p.2 ∈ O.setU ∧ p.1 + p.2 ∈ O.setU
  set F21b := allFlags4.filter fun p => p.1 ∈ O.setU ∧ p.2 ∈ O.setD ∧ p.1 + p.2 ∈ O.setU
  have hF21c_eq : F21c = (O.setU ×ˢ O.setU).filter fun p => p.1 + p.2 ∈ O.setD ∧ symp p.1 p.2 = 0 := by
    ext ⟨u, v⟩
    simp only [F21c, mem_filter, mem_product, mem_allFlags4]
    constructor
    · rintro ⟨⟨_, _, _, hs⟩, hu, hv, huv⟩; exact ⟨⟨hu, hv⟩, huv, hs⟩
    · rintro ⟨⟨hu, hv⟩, huv, hs⟩
      exact ⟨⟨mem_allPts4.mp (mem_sdiff.mp hu).1, mem_allPts4.mp (mem_sdiff.mp hv).1,
        mem_allPts4.mp (O.setD_subset_allPts4 huv), hs⟩, hu, hv, huv⟩
  have hG_line : ∀ p : Pt 4 × Pt 4, symp p.1 p.2 = 0 →
      G p = ((f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 : ℝ) : ℂ) := by
    intro p hs; simp only [G, tau_eq_lineSign hs]; push_cast; ring
  have hG_sym1 : ∀ u v : Pt 4, symp u v = 0 → G (u + v, v) = G (u, v) := by
    intro u v hs
    have h1 : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
    have htau : tau (u + v) v = tau u v := by
      have hmul : pauli (u + v) * pauli v = tau u v • pauli u := by
        have h2 := congrArg (fun M => M * pauli v) (pauli_mul u v)
        rw [Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, Matrix.smul_mul] at h2
        have hinv : tau u v * tau u v = 1 := by rw [← sq, tau_sq, hs, eps_zero]
        have h3 := congrArg (fun M => tau u v • M) h2
        rw [smul_smul, hinv, one_smul] at h3
        exact h3.symm
      rw [pauli_mul, h1] at hmul
      have htr := congrArg (fun M => (M * pauli u).trace) hmul
      simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul, ↓reduceIte, smul_eq_mul] at htr
      exact mul_right_cancel₀ (pow_ne_zero 4 (by norm_num)) htr
    simp only [G, h1, htau]; ring
  have hG_sym2 : ∀ u v : Pt 4, symp u v = 0 → G (u, u + v) = G (u, v) := by
    intro u v hs
    have h1 : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
    have htau : tau u (u + v) = tau u v := by
      have hmul : pauli u * pauli (u + v) = tau u v • pauli v := by
        have h2 := congrArg (fun M => pauli u * M) (pauli_mul u v)
        rw [← Matrix.mul_assoc, pauli_mul_self, Matrix.one_mul, Matrix.mul_smul] at h2
        have hinv : tau u v * tau u v = 1 := by rw [← sq, tau_sq, hs, eps_zero]
        have h3 := congrArg (fun M => tau u v • M) h2
        rw [smul_smul, hinv, one_smul] at h3
        exact h3.symm
      rw [pauli_mul, h1] at hmul
      have htr := congrArg (fun M => (M * pauli v).trace) hmul
      simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul, ↓reduceIte, smul_eq_mul] at htr
      exact mul_right_cancel₀ (pow_ne_zero 4 (by norm_num)) htr
    simp only [G, h1, htau]; ring
  have hsum_a : ∑ p ∈ F21a, G p = ∑ p ∈ F21c, G p := by
    refine Finset.sum_nbij' (fun p => (p.1 + p.2, p.2)) (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huD, hvU, huvU⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvU huvU hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, huvU, hvU, by rwa [huvv]⟩
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huU, hvU, huvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huU hvU huvD hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, huvD, hvU, by rwa [huvv]⟩
    · intro ⟨u, v⟩ _; exact Prod.ext (by rw [add_assoc, pt_add_self, add_zero]) rfl
    · intro ⟨u, v⟩ _; exact Prod.ext (by rw [add_assoc, pt_add_self, add_zero]) rfl
    · intro ⟨u, v⟩ hp; exact (hG_sym1 u v (mem_allFlags4.mp (mem_filter.mp hp).1).2.2.2).symm
  have hsum_b : ∑ p ∈ F21b, G p = ∑ p ∈ F21c, G p := by
    refine Finset.sum_nbij' (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.1 + p.2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huU, hvD, huvU⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huU hvD huvU hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, huU, huvU, by rwa [huuv]⟩
    · intro ⟨u, v⟩ hp
      obtain ⟨hpF, huU, hvU, huvD⟩ := mem_filter.mp hp
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huU hvU huvD hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      exact mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, huU, huvD, by rwa [huuv]⟩
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by rw [← add_assoc, pt_add_self, zero_add])
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by rw [← add_assoc, pt_add_self, zero_add])
    · intro ⟨u, v⟩ hp; exact (hG_sym2 u v (mem_allFlags4.mp (mem_filter.mp hp).1).2.2.2).symm
  have hpartU : O.unionFlags = F30 ∪ (F21c ∪ (F21a ∪ F21b)) := by
    ext p
    constructor
    · intro hp
      have hpA := O.unionFlags_subset_allFlags4 hp
      obtain ⟨h10, h20, h120, hs⟩ := mem_allFlags4.mp hpA
      have h1 : p.1 ∈ allPts4 := mem_allPts4.mpr h10
      have h2 : p.2 ∈ allPts4 := mem_allPts4.mpr h20
      have h12 : p.1 + p.2 ∈ allPts4 := mem_allPts4.mpr h120
      obtain ⟨hn12, hn13, hn23⟩ := (O.mem_unionFlags_iff hpA).mp hp
      by_cases d1 : p.1 ∈ O.setD
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
          (mem_filter.mpr ⟨hpA, d1, mem_sdiff.mpr ⟨h2, fun h => hn12 ⟨d1, h⟩⟩,
            mem_sdiff.mpr ⟨h12, fun h => hn13 ⟨d1, h⟩⟩⟩))))))
      · by_cases d2 : p.2 ∈ O.setD
        · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
            (mem_filter.mpr ⟨hpA, mem_sdiff.mpr ⟨h1, d1⟩, d2,
              mem_sdiff.mpr ⟨h12, fun h => hn23 ⟨d2, h⟩⟩⟩))))))
        · by_cases d12 : p.1 + p.2 ∈ O.setD
          · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
              (mem_filter.mpr ⟨hpA, mem_sdiff.mpr ⟨h1, d1⟩, mem_sdiff.mpr ⟨h2, d2⟩, d12⟩))))
          · exact mem_union.mpr (Or.inl (mem_flags.mpr ⟨mem_sdiff.mpr ⟨h1, d1⟩,
              mem_sdiff.mpr ⟨h2, d2⟩, mem_sdiff.mpr ⟨h12, d12⟩, hs⟩))
    · intro hp
      have hpA : p ∈ allFlags4 := by
        rcases mem_union.mp hp with h0 | h123
        · obtain ⟨h1, h2, h12, hs⟩ := mem_flags.mp h0
          exact mem_allFlags4.mpr ⟨mem_allPts4.mp (mem_sdiff.mp h1).1,
            mem_allPts4.mp (mem_sdiff.mp h2).1, mem_allPts4.mp (mem_sdiff.mp h12).1, hs⟩
        · rcases mem_union.mp h123 with hc | hab
          · exact (mem_filter.mp hc).1
          · rcases mem_union.mp hab with ha | hb
            · exact (mem_filter.mp ha).1
            · exact (mem_filter.mp hb).1
      rw [O.mem_unionFlags_iff hpA]
      rcases mem_union.mp hp with h0 | h123
      · obtain ⟨h1, h2, h12, _⟩ := mem_flags.mp h0
        exact ⟨fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h2).2 h.1⟩
      · rcases mem_union.mp h123 with hc | hab
        · obtain ⟨_, h1, h2, _⟩ := mem_filter.mp hc
          exact ⟨fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h2).2 h.1⟩
        · rcases mem_union.mp hab with ha | hb
          · obtain ⟨_, _, h2, h12⟩ := mem_filter.mp ha
            exact ⟨fun h => (mem_sdiff.mp h2).2 h.2, fun h => (mem_sdiff.mp h12).2 h.2, fun h => (mem_sdiff.mp h2).2 h.1⟩
          · obtain ⟨_, h1, _, h12⟩ := mem_filter.mp hb
            exact ⟨fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h1).2 h.1, fun h => (mem_sdiff.mp h12).2 h.2⟩
  have hd_ab : Disjoint F21a F21b := by
    rw [Finset.disjoint_left]; intro p ha hb; exact (mem_sdiff.mp (mem_filter.mp hb).2.1).2 (mem_filter.mp ha).2.1
  have hd_cab : Disjoint F21c (F21a ∪ F21b) := by
    rw [Finset.disjoint_left]; intro p hc hab
    rcases mem_union.mp hab with ha | hb
    · exact (mem_sdiff.mp (mem_filter.mp ha).2.2.2).2 (mem_filter.mp hc).2.2.2
    · exact (mem_sdiff.mp (mem_filter.mp hb).2.2.2).2 (mem_filter.mp hc).2.2.2
  have hd_0 : Disjoint F30 (F21c ∪ (F21a ∪ F21b)) := by
    rw [Finset.disjoint_left]; intro p h0 h123
    obtain ⟨h1, h2, h12, _⟩ := mem_flags.mp h0
    rcases mem_union.mp h123 with hc | hab
    · exact (mem_sdiff.mp h12).2 (mem_filter.mp hc).2.2.2
    · rcases mem_union.mp hab with ha | hb
      · exact (mem_sdiff.mp h1).2 (mem_filter.mp ha).2.1
      · exact (mem_sdiff.mp h2).2 (mem_filter.mp hb).2.2.1
  have htr_U3 : (opA O.setU f ^ 3).trace = (16 : ℂ) * ∑ p ∈ F30, G p := by
    rw [trace_opA_cube, beta6, Complex.ofReal_mul, Complex.ofReal_sum]
    have h16 : (((2 : ℝ) ^ 4 : ℝ) : ℂ) = 16 := by norm_num
    rw [h16]
    exact congrArg ((16 : ℂ) * ·)
      (Finset.sum_congr rfl fun p hp => (hG_line p ((mem_flags (S := O.setU)).mp hp).2.2.2).symm)
  have h3mul : (3 : Matrix (Vec 4) (Vec 4) ℂ) * opA O.setU f ^ 2 * opA O.setD f =
      (3 : ℂ) • (opA O.setU f ^ 2 * opA O.setD f) := by
    have h3 : (3 : Matrix (Vec 4) (Vec 4) ℂ) = (3 : ℂ) • (1 : Matrix (Vec 4) (Vec 4) ℂ) := by
      rw [show (3 : Matrix (Vec 4) (Vec 4) ℂ) = 1 + 1 + 1 by norm_num,
        show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [Matrix.trace_add, h3mul, Matrix.trace_smul, smul_eq_mul, htr_U3, hU2D, ← hF21c_eq]
  have hsumU : ∑ p ∈ O.unionFlags, ((f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 : ℝ) : ℂ) =
      ∑ p ∈ O.unionFlags, G p := by
    refine Finset.sum_congr rfl fun p hp =>
      (hG_line p (mem_allFlags4.mp (O.unionFlags_subset_allFlags4 hp)).2.2.2).symm
  rw [hsumU, hpartU, Finset.sum_union hd_0, Finset.sum_union hd_cab, Finset.sum_union hd_ab,
    hsum_a, hsum_b]
  push_cast; ring

/-- Every line in `unionFlags O` contributes 6 flags, so `|unionViolated O f| = 6 * |unionViolatedLines O f|`. -/
lemma card_unionViolated_eq_six (O : Ovoid4) (f : Pt 4 → ℝ) :
    (O.unionViolated f).card = 6 * (O.unionViolatedLines f).card := by
  classical
  have hsubA : O.unionFlags ⊆ allFlags4 := O.unionFlags_subset_allFlags4
  have hswap : ∀ a b : Pt 4, symp a b = 0 → lineSign b a = lineSign a b := fun a b h => by
    unfold lineSign; rw [tau_swap, h, eps_zero, one_mul]
  have hrot1 : ∀ a b : Pt 4, symp a b = 0 → lineSign (a + b) b = lineSign a b := fun a b h => by
    unfold lineSign
    have hmul : pauli (a + b) * pauli b = tau a b • pauli a := by
      have h2 := congrArg (fun M => M * pauli b) (pauli_mul a b)
      rw [Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, Matrix.smul_mul] at h2
      have hinv : tau a b * tau a b = 1 := by rw [← sq, tau_sq, h, eps_zero]
      have h3 := congrArg (fun M => tau a b • M) h2
      rw [smul_smul, hinv, one_smul] at h3; exact h3.symm
    rw [pauli_mul, add_assoc, pt_add_self, add_zero] at hmul
    have htr := congrArg (fun M => (M * pauli a).trace) hmul
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul, ↓reduceIte, smul_eq_mul] at htr
    rw [mul_right_cancel₀ (pow_ne_zero 4 (by norm_num)) htr]
  have hrot2 : ∀ a b : Pt 4, symp a b = 0 → lineSign a (a + b) = lineSign a b := fun a b h => by
    rw [← hswap a (a + b) (by rw [symp_add_right, symp_self, h, zero_add]), add_comm a b,
      hrot1 b a (by rwa [symp_comm]), hswap b a (by rwa [symp_comm])]
  have hclosed : ∀ p ∈ O.unionViolated f, ∀ q ∈ allFlags4, lineOf q = lineOf p → q ∈ O.unionViolated f := by
    intro p hp q hq hline
    obtain ⟨hpU, hpV⟩ := mem_filter.mp hp
    have hsame : ({q.1, q.2, q.1 + q.2} : Finset (Pt 4)) = {p.1, p.2, p.1 + p.2} := hline
    have hqU : q ∈ O.unionFlags := by
      rw [O.mem_unionFlags_iff hq]
      have hcardD_p : (lineOf p ∩ O.setD).card ≤ 1 := by
        obtain ⟨hn12, hn13, hn23⟩ := (O.mem_unionFlags_iff (hsubA hpU)).mp hpU
        by_cases d1 : p.1 ∈ O.setD
        · have hsub : lineOf p ∩ O.setD ⊆ {p.1} := by
            intro x hx; obtain ⟨hxL, hxD⟩ := mem_inter.mp hx
            simp only [lineOf, mem_insert, mem_singleton] at hxL ⊢
            rcases hxL with rfl | rfl | rfl
            · rfl
            · exact (hn12 ⟨d1, hxD⟩).elim
            · exact (hn13 ⟨d1, hxD⟩).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        · by_cases d2 : p.2 ∈ O.setD
          · have hsub : lineOf p ∩ O.setD ⊆ {p.2} := by
              intro x hx; obtain ⟨hxL, hxD⟩ := mem_inter.mp hx
              simp only [lineOf, mem_insert, mem_singleton] at hxL ⊢
              rcases hxL with rfl | rfl | rfl
              · exact (d1 hxD).elim
              · rfl
              · exact (hn23 ⟨d2, hxD⟩).elim
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hsub : lineOf p ∩ O.setD ⊆ {p.1 + p.2} := by
              intro x hx; obtain ⟨hxL, hxD⟩ := mem_inter.mp hx
              simp only [lineOf, mem_insert, mem_singleton] at hxL ⊢
              rcases hxL with rfl | rfl | rfl
              · exact (d1 hxD).elim
              · exact (d2 hxD).elim
              · rfl
            exact (Finset.card_le_card hsub).trans (by simp)
      rw [← hline] at hcardD_p
      obtain ⟨hq10, hq20, hq120, _⟩ := mem_allFlags4.mp hq
      have hpair_no : ∀ a b, a ∈ lineOf q → b ∈ lineOf q → a ≠ b → ¬ (a ∈ O.setD ∧ b ∈ O.setD) := by
        intro a b ha hb hab ⟨haD, hbD⟩
        have hsub : ({a, b} : Finset (Pt 4)) ⊆ lineOf q ∩ O.setD := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨ha, haD⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hb, hbD⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at h2; omega
      refine ⟨hpair_no q.1 q.2 (by simp [lineOf]) (by simp [lineOf]) (fun h => hq120 (by rw [h, pt_add_self])),
        hpair_no q.1 (q.1 + q.2) (by simp [lineOf]) (by simp [lineOf]) (fun h => hq20 (by
          calc q.2 = q.1 + (q.1 + q.2) := by rw [← add_assoc, pt_add_self, zero_add]
            _ = q.1 + q.1 := by rw [← h]
            _ = 0 := pt_add_self _)),
        hpair_no q.2 (q.1 + q.2) (by simp [lineOf]) (by simp [lineOf]) (fun h => hq10 (by
          calc q.1 = (q.1 + q.2) + q.2 := by rw [add_assoc, pt_add_self, add_zero]
            _ = q.2 + q.2 := by rw [← h]
            _ = 0 := pt_add_self _))⟩
    refine mem_filter.mpr ⟨hqU, ?_⟩
    have hq1m : q.1 ∈ ({p.1, p.2, p.1 + p.2} : Finset (Pt 4)) := hsame ▸ by simp
    have hq2m : q.2 ∈ ({p.1, p.2, p.1 + p.2} : Finset (Pt 4)) := hsame ▸ by simp
    have hqne : q.1 ≠ q.2 := fun h => (mem_allFlags4.mp hq).2.2.1 (by rw [h, pt_add_self])
    have hsp : symp p.1 p.2 = 0 := (mem_allFlags4.mp (hsubA hpU)).2.2.2
    simp only [mem_insert, mem_singleton] at hq1m hq2m
    rcases hq1m with h1 | h1 | h1 <;> rcases hq2m with h2 | h2 | h2
    · exact (hqne (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact hpV
    · rw [h1, h2, hrot2 p.1 p.2 hsp, show p.1 + (p.1 + p.2) = p.2 by rw [← add_assoc, pt_add_self, zero_add]]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpV
    · rw [h1, h2, hswap p.1 p.2 hsp, add_comm p.2 p.1]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpV
    · exact (hqne (h1.trans h2.symm)).elim
    · rw [h1, h2, add_comm p.1 p.2, hrot2 p.2 p.1 (by rwa [symp_comm]), hswap p.1 p.2 hsp,
        show p.2 + (p.2 + p.1) = p.1 by rw [← add_assoc, pt_add_self, zero_add], add_comm p.2 p.1]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpV
    · rw [h1, h2, add_comm p.1 p.2, hrot1 p.2 p.1 (by rwa [symp_comm]), hswap p.1 p.2 hsp,
        show p.2 + p.1 + p.1 = p.2 by rw [add_assoc, pt_add_self, add_zero], add_comm p.2 p.1]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpV
    · rw [h1, h2, hrot1 p.1 p.2 hsp, show p.1 + p.2 + p.2 = p.1 by rw [add_assoc, pt_add_self, add_zero]]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hpV
    · exact (hqne (h1.trans h2.symm)).elim
  have hfib : ∀ l ∈ O.unionViolatedLines f, ((O.unionViolated f).filter fun q => lineOf q = l).card = 6 := by
    intro l hl
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hl
    have heq : (O.unionViolated f).filter (fun q => lineOf q = lineOf (u, v)) =
        allFlags4.filter (fun q => lineOf q = lineOf (u, v)) := by
      ext q
      simp only [mem_filter]
      exact ⟨fun ⟨hqV, hqL⟩ => ⟨hsubA (mem_filter.mp hqV).1, hqL⟩,
        fun ⟨hqF, hqL⟩ => ⟨hclosed (u, v) hp q hqF hqL, hqL⟩⟩
    rw [heq]
    obtain ⟨hu0, hv0, huv0, hsp⟩ := mem_allFlags4.mp (hsubA (mem_filter.mp hp).1)
    dsimp only at hu0 hv0 huv0 hsp
    have huv : u ≠ v := fun h => huv0 (by rw [h, pt_add_self])
    have huw : u ≠ u + v := fun h => hv0 (by
      calc v = u + (u + v) := by rw [← add_assoc, pt_add_self, zero_add]
        _ = u + u := by rw [← h]
        _ = 0 := pt_add_self _)
    have hvw : v ≠ u + v := fun h => hu0 (by
      calc u = (u + v) + v := by rw [add_assoc, pt_add_self, add_zero]
        _ = v + v := by rw [← h]
        _ = 0 := pt_add_self _)
    have hset : allFlags4.filter (fun q => lineOf q = lineOf (u, v)) =
        {(u, v), (v, u), (u, u + v), (u + v, u), (v, u + v), (u + v, v)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_allFlags4, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, hab0, _⟩, hL⟩
        have ham : a ∈ ({u, v, u + v} : Finset (Pt 4)) := by
          have : a ∈ lineOf (a, b) := by simp [lineOf]
          rw [hL] at this; exact this
        have hbm : b ∈ ({u, v, u + v} : Finset (Pt 4)) := by
          have : b ∈ lineOf (a, b) := by simp [lineOf]
          rw [hL] at this; exact this
        have hab : a ≠ b := fun h => hab0 (by rw [h, pt_add_self])
        simp only [mem_insert, mem_singleton] at ham hbm
        rcases ham with rfl | rfl | rfl <;> rcases hbm with rfl | rfl | rfl <;> tauto
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
        · exact ⟨⟨hu0, hv0, huv0, hsp⟩, rfl⟩
        · refine ⟨⟨hv0, hu0, by rwa [add_comm], by rwa [symp_comm]⟩, ?_⟩
          simp only [lineOf, add_comm v u]; rw [Finset.insert_comm]
        · have h1 : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
          refine ⟨⟨hu0, huv0, by rwa [h1], by rw [symp_add_right, symp_self, hsp, zero_add]⟩, ?_⟩
          simp only [lineOf, h1]; rw [Finset.pair_comm]
        · have h1 : (u + v) + u = v := by rw [add_comm u v, add_assoc, pt_add_self, add_zero]
          refine ⟨⟨huv0, hu0, by rwa [h1], by rw [ExactDegreesN4N5.symp_add_left, symp_self, symp_comm v u, hsp, zero_add]⟩, ?_⟩
          simp only [lineOf, h1]; rw [Finset.insert_comm, Finset.pair_comm]
        · have h1 : v + (u + v) = u := by rw [add_comm u v, ← add_assoc, pt_add_self, zero_add]
          refine ⟨⟨hv0, huv0, by rwa [h1], by rw [symp_add_right, symp_comm v u, hsp, symp_self, add_zero]⟩, ?_⟩
          simp only [lineOf, h1]; rw [Finset.pair_comm, Finset.insert_comm]
        · have h1 : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
          refine ⟨⟨huv0, hv0, by rwa [h1], by rw [ExactDegreesN4N5.symp_add_left, hsp, symp_self, add_zero]⟩, ?_⟩
          simp only [lineOf, h1]; rw [Finset.insert_comm, Finset.pair_comm, Finset.insert_comm]
    rw [hset]
    repeat rw [Finset.card_insert_of_notMem (by simp [huv, huw, hvw, huv.symm, huw.symm, hvw.symm])]
    simp
  have hpart := Finset.card_eq_sum_card_fiberwise (f := lineOf) (s := O.unionViolated f)
    (t := O.unionViolatedLines f) (fun p hp => mem_image_of_mem lineOf hp)
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem 26(b) — Universal Lower Bound `1,123 ≤ d(ℒ_{9Q}(O))` for EVERY 9-Point Ovoid `O ⊂ Q⁺(7,2)`:**
Combines the exact `(U, D)` bipartite trace identity (`210 + 45 = 255`), the universal `Cl_9`
Clifford norm bound `‖A_D‖_op ≤ 15`, and the exact rational two-case bipartite spectral certificate. -/
theorem nine_ovoid_quadrics_ge_1123 (O : Ovoid4) (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ allPoints 4, f u = 1 ∨ f u = -1) :
    1123 ≤ (O.unionViolatedLines f).card := by
  classical
  have hf4 : ∀ u ∈ allPts4, f u = 1 ∨ f u = -1 := fun u hu => hf u (allPts4_eq ▸ hu)
  set AU : Matrix (Vec 4) (Vec 4) ℂ := opA O.setU f
  set AD : Matrix (Vec 4) (Vec 4) ℂ := opA O.setD f
  have hAU : AU.IsHermitian := opA_isHermitian O.setU f
  have hAD : AD.IsHermitian := opA_isHermitian O.setD f
  let e16 : Fin 16 ≃ Vec 4 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_vec]; norm_num)
  let U : Matrix (Vec 4) (Vec 4) ℂ := hAU.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hAU.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hAU.eigenvectorUnitary
  have hU_spec : AU = U * diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * Uᴴ := by
    have hs := hAU.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let D' : Matrix (Vec 4) (Vec 4) ℂ := Uᴴ * AD * U
  have hD'_herm : D'.IsHermitian := by
    unfold Matrix.IsHermitian D'
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hAD.eq, Matrix.mul_assoc]
  let L : Fin 16 → ℝ := fun i => hAU.eigenvalues (e16 i)
  let d : Fin 16 → ℝ := fun i => (D' (e16 i) (e16 i)).re
  have hD'_diag_im : ∀ x : Vec 4, (D' x x).im = 0 := fun x => by
    have h := congrFun (congrFun hD'_herm.eq x) x
    exact Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using h)
  have hD'_diag_eq : ∀ x : Vec 4, D' x x = (((D' x x).re : ℝ) : ℂ) := fun x =>
    Complex.ext rfl (by simp [hD'_diag_im x])
  have hL1 : ∑ i : Fin 16, L i = 0 := by
    rw [Equiv.sum_comp e16 hAU.eigenvalues]
    have h := hAU.trace_eq_sum_eigenvalues
    rw [trace_opA O.setU f O.zero_not_mem_setU] at h
    exact RCLike.ofReal_eq_zero.mp (by exact_mod_cast h.symm)
  have hL2 : ∑ i : Fin 16, L i ^ 2 = 3360 := by
    rw [Equiv.sum_comp e16 (fun x => hAU.eigenvalues x ^ 2)]
    have h := trace_pow_eq_sum_eigenvalues_pow hAU 2
    rw [trace_opA_sq O.setU f (fun u hu => hf4 u (mem_sdiff.mp hu).1), O.card_setU] at h
    have : ∑ x : Vec 4, hAU.eigenvalues x ^ 2 = (2 : ℝ) ^ 4 * (210 : ℕ) := by exact_mod_cast h.symm
    norm_num at this; exact this
  have hD'_tr : D'.trace = 0 := by
    rw [show D' = Uᴴ * AD * U from rfl, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]
    exact trace_opA O.setD f O.zero_not_mem_setD
  have hd1 : ∑ i : Fin 16, d i = 0 := by
    rw [Equiv.sum_comp e16 (fun x => (D' x x).re)]
    have htr : D'.trace = ∑ x : Vec 4, D' x x := rfl
    rw [hD'_tr] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.zero_re, Complex.re_sum] at hre
    exact hre.symm
  have hAUD_tr : (AU * AD).trace = 0 := by
    rw [show AU = opA O.setU f from rfl, show AD = opA O.setD f from rfl, opA,
      Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul_opA,
      ite_eq_right (Finset.disjoint_left.mp O.disjoint_setU_setD hu), smul_zero]
  have hLd : ∑ i : Fin 16, L i * d i = 0 := by
    rw [Equiv.sum_comp e16 (fun x => hAU.eigenvalues x * (D' x x).re)]
    have h1 : (AU * AD).trace = (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * D').trace := by
      calc (AU * AD).trace
          = (U * diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * Uᴴ * AD).trace := by
              conv_lhs => rw [hU_spec]
        _ = (U * (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * (Uᴴ * AD))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * (Uᴴ * AD) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * D').trace := by
              simp only [D', Matrix.mul_assoc]
    rw [hAUD_tr] at h1
    have h2 : (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * D').trace =
        ∑ x : Vec 4, ((hAU.eigenvalues x : ℝ) : ℂ) * D' x x := by
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [h2] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    exact hre.symm
  have hd2 : ∑ i : Fin 16, d i ^ 2 ≤ 720 := by
    rw [Equiv.sum_comp e16 (fun x => (D' x x).re ^ 2)]
    have htr2 : (D' * D').trace = (AD ^ 2).trace := by
      calc (D' * D').trace
          = (Uᴴ * AD * (U * Uᴴ) * AD * U).trace := by simp only [D', Matrix.mul_assoc]
        _ = (Uᴴ * (AD * AD) * U).trace := by simp only [hU_mul', Matrix.mul_one, Matrix.mul_assoc]
        _ = (U * (Uᴴ * (AD * AD))).trace := Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * (AD * AD)).trace := by simp only [Matrix.mul_assoc]
        _ = (AD ^ 2).trace := by rw [hU_mul', Matrix.one_mul, pow_two]
    have htr2_val : ((D' * D').trace).re = 720 := by
      rw [htr2, trace_opA_sq O.setD f (fun u hu => hf4 u (O.setD_subset_allPts4 hu)), O.card_setD]
      norm_num
    have htr2_sum : ((D' * D').trace).re = ∑ x : Vec 4, ∑ y : Vec 4, Complex.normSq (D' x y) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hyx : D' y x = star (D' x y) := by
        have := congrFun (congrFun hD'_herm.eq y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hyx, mul_comm, star_mul_self_eq_normSq, Complex.ofReal_re]
    rw [← htr2_val, htr2_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hterm : (D' x x).re ^ 2 = Complex.normSq (D' x x) := by
      rw [Complex.normSq_apply, hD'_diag_im x]; ring
    rw [hterm]
    exact Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (D' x y)) (mem_univ x)
  have hdbox : ∀ i : Fin 16, |d i| ≤ 15 := by
    intro i
    let x := e16 i
    let v : Vec 4 → ℂ := fun y => U y x
    have hv : ∑ y : Vec 4, Complex.normSq (v y) = 1 := by
      have hcol := congrFun (congrFun hU_mul x) x
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hcol
      rw [Finset.sum_congr rfl (fun y _ => star_mul_self_eq_normSq (v y)), ← Complex.ofReal_sum] at hcol
      exact Complex.ofReal_injective hcol
    have hd_eq : d i = (quadFormC AD v).re := by
      change (D' x x).re = (quadFormC AD v).re
      congr 1
      simp only [D', quadFormC, Matrix.mul_apply, Matrix.conjTranspose_apply, mulVec, dotProduct, v]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    have hAD_decomp : AD =
        (∑ j : Fin 9, ((f (O.pts j) : ℝ) : ℂ) • pauli (O.pts j)) +
        (∑ p ∈ (univ : Finset (Fin 9 × Fin 9)).filter (fun p => p.1 < p.2),
          ((f (O.pts p.1 + O.pts p.2) : ℝ) : ℂ) • pauli (O.pts p.1 + O.pts p.2)) := by
      set S1 := (univ : Finset (Fin 9)).image O.pts
      set S2 := ((univ : Finset (Fin 9 × Fin 9)).filter fun p => p.1 < p.2).image fun p => O.pts p.1 + O.pts p.2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        obtain ⟨a, _, rfl⟩ := mem_image.mp hu1
        obtain ⟨⟨b, c⟩, hbc, heq⟩ := mem_image.mp hu2
        have hq0 := O.on_q7p a
        have hq1 : qform (O.pts b + O.pts c) = 1 := by
          rw [qform_add, O.on_q7p b, O.on_q7p c, O.anticomm b c (mem_filter.mp hbc).2.ne]; simp
        rw [heq, hq0] at hq1; exact absurd hq1 (by decide)
      have hinj1 : Function.Injective O.pts := by
        intro a b hab
        by_contra hne
        have h := O.anticomm a b hne
        rw [hab, symp_self] at h; exact absurd h (by decide)
      have hinj2 : Set.InjOn (fun p : Fin 9 × Fin 9 => O.pts p.1 + O.pts p.2)
          ↑((univ : Finset (Fin 9 × Fin 9)).filter fun p => p.1 < p.2) := by
        intro ⟨a, b⟩ hab ⟨c, d'⟩ hcd heq
        have hlt1 : a < b := (mem_filter.mp (Finset.mem_coe.mp hab)).2
        have hlt2 : c < d' := (mem_filter.mp (Finset.mem_coe.mp hcd)).2
        have hchar : ∀ x y k : Fin 9, x ≠ y → (symp (O.pts k) (O.pts x + O.pts y) = 1 ↔ k = x ∨ k = y) := by
          intro x y k hxy
          rw [symp_add_right]
          by_cases hkx : k = x
          · subst hkx; simp [symp_self, O.anticomm k y hxy]
          · by_cases hky : k = y
            · subst hky; simp [symp_self, O.anticomm k x hkx]
            · simp [hkx, hky, O.anticomm k x hkx, O.anticomm k y hky]
        dsimp only at heq
        have ha1 : symp (O.pts a) (O.pts c + O.pts d') = 1 := by
          rw [← heq]; exact (hchar a b a hlt1.ne).mpr (Or.inl rfl)
        have hb1 : symp (O.pts b) (O.pts c + O.pts d') = 1 := by
          rw [← heq]; exact (hchar a b b hlt1.ne).mpr (Or.inr rfl)
        have hac : a = c ∨ a = d' := (hchar c d' a hlt2.ne).mp ha1
        have hbc : b = c ∨ b = d' := (hchar c d' b hlt2.ne).mp hb1
        rcases hac with rfl | rfl <;> rcases hbc with h | h <;> try exact Prod.ext rfl h
        · exact absurd hlt1 (by omega)
        · exact absurd hlt2 (by omega)
        · exact absurd hlt1 (by omega)
      change opA O.setD f = _
      rw [setD_def]
      unfold opA
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj1 h),
        Finset.sum_image hinj2]
    rw [hd_eq, hAD_decomp, quadFormC_add, Complex.add_re]
    have h1 := clifford_oneform_norm_le_3 O.pts O.anticomm f
      (fun j => hf4 (O.pts j) (O.setD_subset_allPts4
        (by rw [setD_def]; exact mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ j))))))
      v hv
    have h2 := clifford_twoform_norm_le_12 O.pts O.anticomm f
      (fun a b hab => hf4 (O.pts a + O.pts b) (O.setD_subset_allPts4
        (by rw [setD_def]; exact mem_union.mpr (Or.inr
          (mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩, rfl⟩)))))
      v hv
    calc |(quadFormC _ v).re + (quadFormC _ v).re|
        ≤ |(quadFormC _ v).re| + |(quadFormC _ v).re| := abs_add_le _ _
      _ ≤ 3 + 12 := add_le_add h1 h2
      _ = 15 := by norm_num
  have hbound := bipartite_cubic_bound_1123 L d hL1 hL2 hd1 hLd hd2 hdbox
  have htr_eq : ((AU ^ 3 + 3 * AU ^ 2 * AD).trace).re = ∑ i : Fin 16, (L i ^ 3 + 3 * L i ^ 2 * d i) := by
    rw [Equiv.sum_comp e16 (fun x => hAU.eigenvalues x ^ 3 + 3 * hAU.eigenvalues x ^ 2 * (D' x x).re),
      Finset.sum_add_distrib, Matrix.trace_add, Complex.add_re]
    congr 1
    · rw [trace_pow_eq_sum_eigenvalues_pow hAU 3, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : ((hAU.eigenvalues x : ℝ) : ℂ) ^ 3 = ((hAU.eigenvalues x ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    · have hAU2 : AU ^ 2 = U * diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * Uᴴ := by
        rw [pow_two]
        have hdiag_eq : (fun x => ((hAU.eigenvalues x : ℝ) : ℂ) * ((hAU.eigenvalues x : ℝ) : ℂ)) =
            (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) := funext fun x => by push_cast; ring
        calc AU * AU
            = (U * diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * Uᴴ) *
                (U * diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * Uᴴ) := by
                  conv_lhs => rw [hU_spec]
          _ = U * (diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ)) * (Uᴴ * U) *
                diagonal (fun x => ((hAU.eigenvalues x : ℝ) : ℂ))) * Uᴴ := by
                  simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hdiag_eq]
      have h3AU2 : (3 : Matrix (Vec 4) (Vec 4) ℂ) * AU ^ 2 * AD = (3 : ℂ) • (AU ^ 2 * AD) := by
        have h3 : (3 : Matrix (Vec 4) (Vec 4) ℂ) = (3 : ℂ) • (1 : Matrix (Vec 4) (Vec 4) ℂ) := by
          rw [show (3 : Matrix (Vec 4) (Vec 4) ℂ) = 1 + 1 + 1 by norm_num,
            show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        rw [h3, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      have htr : (3 * AU ^ 2 * AD).trace =
          (3 : ℂ) * ∑ x : Vec 4, ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ) * D' x x := by
        rw [h3AU2, Matrix.trace_smul, smul_eq_mul]
        congr 1
        calc (AU ^ 2 * AD).trace
            = (U * diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * Uᴴ * AD).trace := by
                conv_lhs => rw [hAU2]
          _ = (U * (diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * (Uᴴ * AD))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * (Uᴴ * AD) * U).trace :=
                Matrix.trace_mul_comm _ _
          _ = (diagonal (fun x => ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ)) * D').trace := by
                simp only [D', Matrix.mul_assoc]
          _ = ∑ x : Vec 4, ((hAU.eigenvalues x ^ 2 : ℝ) : ℂ) * D' x x := by
                simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      rw [htr, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hmul : (3 : ℂ) * (((hAU.eigenvalues x ^ 2 : ℝ) : ℂ) * D' x x) =
          ((3 * hAU.eigenvalues x ^ 2 * (D' x x).re : ℝ) : ℂ) := by
        conv_lhs => rw [hD'_diag_eq x]
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
  have hbeta : ∑ p ∈ O.unionFlags, f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 =
      (O.unionFlags.card : ℝ) - 2 * ((O.unionViolated f).card : ℝ) := by
    have hterm : ∀ p ∈ O.unionFlags,
        f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 =
        if p ∈ O.unionViolated f then -1 else 1 := by
      intro p hp
      obtain ⟨h10, h20, h120, hs⟩ := mem_allFlags4.mp (O.unionFlags_subset_allFlags4 hp)
      have hf1 := hf4 p.1 (mem_allPts4.mpr h10)
      have hf2 := hf4 p.2 (mem_allPts4.mpr h20)
      have hf12 := hf4 (p.1 + p.2) (mem_allPts4.mpr h120)
      have hls := lineSign_eq_one_or_neg_one hs
      have hmem : p ∈ O.unionViolated f ↔ f p.1 * f p.2 * f (p.1 + p.2) ≠ lineSign p.1 p.2 := by
        simp [unionViolated, hp]
      by_cases hv : p ∈ O.unionViolated f
      · rw [ite_eq_left hv]; have hne := hmem.mp hv
        rcases hf1 with h | h <;> rcases hf2 with h' | h' <;> rcases hf12 with h'' | h'' <;>
          rcases hls with hl | hl <;>
          (rw [h, h', h'', hl] at hne ⊢; try norm_num at hne; try norm_num)
      · rw [ite_eq_right hv]; have heq := not_not.mp (hmem.not.mp hv)
        rcases hls with hl | hl <;> rw [heq, hl] <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∀ p ∈ O.unionFlags, (if p ∈ O.unionViolated f then (-1 : ℝ) else 1) =
        1 - 2 * (if p ∈ O.unionViolated f then (1 : ℝ) else 0) := fun p _ => by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : O.unionFlags.filter (fun p => p ∈ O.unionViolated f) = O.unionViolated f := by
      ext p; simp [unionViolated]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htr_re := congrArg Complex.re (O.trace_bipartite_eq_unionFlags f)
  rw [htr_eq] at htr_re
  have hrhs_re : (((16 : ℝ) : ℂ) * ∑ p ∈ O.unionFlags,
      ((f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 : ℝ) : ℂ)).re =
      16 * ∑ p ∈ O.unionFlags, f p.1 * f p.2 * f (p.1 + p.2) * lineSign p.1 p.2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs_re, hbeta, O.card_unionFlags, O.card_unionViolated_eq_six f] at htr_re
  have h1123 : 16 * ((6 * 4725 : ℝ) - 2 * (6 * ((O.unionViolatedLines f).card : ℝ))) ≤ 238108 := by
    have h1 : ((6 * 4725 : ℕ) : ℝ) = 6 * 4725 := by norm_num
    have h2 : ((6 * (O.unionViolatedLines f).card : ℕ) : ℝ) = 6 * ((O.unionViolatedLines f).card : ℝ) := by push_cast; rfl
    rw [h1, h2] at htr_re
    linarith
  by_contra hlt
  push Not at hlt
  have hle : ((O.unionViolatedLines f).card : ℝ) ≤ 1122 := by exact_mod_cast Nat.le_of_lt_succ hlt
  linarith

end Ovoid4

/-! #### Concrete Instantiation: Metod Saniga's `ovoid-4Q.pdf` Ovoid `O*` & `1,358` Witness -/

/-- Codes of Metod Saniga's 9-point ovoid `O*` from `ovoid-4Q.pdf` Figure 1:
`IIIZ, IIIX, IIYY, IYZY, ZYXY, YZZY, YIXY, YXZY, XYXY`. -/
def metodOvoidCodes : Fin 9 → ℕ := ![16, 1, 51, 117, 215, 249, 155, 189, 95]

/-- Bitmask of `D(O*) = O* ∪ Pair(O*)` (`45` observables, line-free). -/
def metodDMask : ℕ := 0x0300421400c00590300021440c00590000301424c0009050000c444800030002

/-- Bitmask of `allPoints 4` (`255` observables). -/
def allPoints4Mask : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe

/-- Attaining `1,358`-violation witness (`1,596 - 238 = 1,358`) on `ℒ_{9Q}(O*)`. -/
def nineQuadricsOptNeg : ℕ := 0x0b1c12fa0fa5d02f0c30db6d27d0df778e8577fe0e415bfe4e825a7c01e0bfb10

/-- Metod Saniga's concrete `Ovoid4` from `ovoid-4Q.pdf`. -/
def metodOvoid : Ovoid4 where
  pts i := ptOfCode 4 (metodOvoidCodes i)
  on_q7p i := by
    fin_cases i <;> rw [qform_ptOfCode4_eq] <;> decide
  anticomm i j hij := by
    have hnot : commB 4 (metodOvoidCodes i) (metodOvoidCodes j) = false := by
      revert hij; fin_cases i <;> fin_cases j <;> decide
    rcases zmod2_cases (symp (ptOfCode 4 (metodOvoidCodes i)) (ptOfCode 4 (metodOvoidCodes j))) with h0 | h1
    · have hc := (symp_ptOfCode_eq_zero 4 (metodOvoidCodes i) (metodOvoidCodes j)).mp h0
      rw [hnot] at hc; exact absurd hc (by decide)
    · exact h1

lemma cfg_allPoints4Mask_eq : cfg 4 allPoints4Mask = allPts4 := by
  ext u
  rw [mem_allPts4]
  constructor
  · intro hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    obtain ⟨hzlt, hzbit⟩ := mem_codes.mp hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hzbit; exact absurd hzbit (by decide)
    exact fun h => hz0 (ptOfCode_inj hzlt (by norm_num) (h.trans (ptOfCode_zero 4).symm))
  · intro hu0
    obtain ⟨z, hzlt, rfl⟩ : ∃ z < 256, ptOfCode 4 z = u := by
      have h256 : 256 = 2 ^ (2 * 4) := by norm_num
      have hcard : ((Finset.range 256).image (ptOfCode 4)).card = Fintype.card (Pt 4) := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
            ptOfCode_inj (by rw [← h256]; exact mem_range.mp ha)
              (by rw [← h256]; exact mem_range.mp hb) hab),
          Finset.card_range, card_pt]; norm_num
      have huniv := Finset.eq_univ_of_card _ hcard
      obtain ⟨z, hz, hzu⟩ := mem_image.mp (by rw [huniv]; exact mem_univ u)
      exact ⟨z, mem_range.mp hz, hzu⟩
    have hz0 : z ≠ 0 := fun h => hu0 (by rw [h, ptOfCode_zero])
    have hzbit : allPoints4Mask.testBit z = true := by
      have hxor : allPoints4Mask = (2 ^ 256 - 1) ^^^ (2 ^ 0) := by decide
      rw [hxor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
      have hne0 : (0 = z) ↔ False := by simp [Ne.symm hz0]
      simp [hzlt, hne0]
    exact mem_image.mpr ⟨z, mem_codes.mpr ⟨hzlt, hzbit⟩, rfl⟩

lemma cfg_metodDMask_eq : cfg 4 metodDMask = metodOvoid.setD := by
  have hsub : metodOvoid.setD ⊆ cfg 4 metodDMask := by
    intro u hu
    rw [Ovoid4.setD_def] at hu
    rcases mem_union.mp hu with h1 | h2
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
      have hbit : metodOvoidCodes i < 256 ∧ metodDMask.testBit (metodOvoidCodes i) = true := by
        fin_cases i <;> decide
      exact mem_image.mpr ⟨metodOvoidCodes i, mem_codes.mpr hbit, rfl⟩
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp h2
      have hlt : i < j := (mem_filter.mp hij).2
      have hbit : (metodOvoidCodes i ^^^ metodOvoidCodes j) < 256 ∧
          metodDMask.testBit (metodOvoidCodes i ^^^ metodOvoidCodes j) = true := by
        revert hlt; fin_cases i <;> fin_cases j <;> decide
      exact mem_image.mpr ⟨metodOvoidCodes i ^^^ metodOvoidCodes j, mem_codes.mpr hbit,
        ptOfCode_xor 4 (metodOvoidCodes i) (metodOvoidCodes j)⟩
  have hcard1 : (cfg 4 metodDMask).card = 45 := by
    rw [cfg, Finset.card_image_of_injOn (fun a ha b hb hab =>
      ptOfCode_inj (mem_codes.mp ha).1 (mem_codes.mp hb).1 hab)]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, metodOvoid.card_setD])).symm

private lemma nineQ_full_vb :
    let r := fastViolRow 10 4 allPoints4Mask nineQuadricsOptNeg
    loop (fun j => r (0 * 16 + j)) 16 = 592 ∧
    loop (fun j => r (1 * 16 + j)) 16 = 572 ∧
    loop (fun j => r (2 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (3 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (4 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (5 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (6 * 16 + j)) 16 = 624 ∧
    loop (fun j => r (7 * 16 + j)) 16 = 572 ∧
    loop (fun j => r (8 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (9 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (10 * 16 + j)) 16 = 572 ∧
    loop (fun j => r (11 * 16 + j)) 16 = 572 ∧
    loop (fun j => r (12 * 16 + j)) 16 = 572 ∧
    loop (fun j => r (13 * 16 + j)) 16 = 540 ∧
    loop (fun j => r (14 * 16 + j)) 16 = 620 ∧
    loop (fun j => r (15 * 16 + j)) 16 = 620 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact complement violated-pair predicate on `D(O*)`. -/
def compViolPairB (z w : ℕ) : Bool :=
  metodDMask.testBit z && (metodDMask.testBit w && violB 4 allPoints4Mask nineQuadricsOptNeg z w)

private def compViolRow (z : ℕ) : ℕ :=
  if metodDMask.testBit z then
    loop256 (fun w => if compViolPairB z w = true then 1 else 0)
  else 0

private lemma nineQ_comp_blocks :
    loop (fun j => compViolRow (0 * 16 + j)) 16 = 9 ∧
    loop (fun j => compViolRow (1 * 16 + j)) 16 = 24 ∧
    loop (fun j => compViolRow (2 * 16 + j)) 16 = 46 ∧
    loop (fun j => compViolRow (3 * 16 + j)) 16 = 18 ∧
    loop (fun j => compViolRow (4 * 16 + j)) 16 = 46 ∧
    loop (fun j => compViolRow (5 * 16 + j)) 16 = 18 ∧
    loop (fun j => compViolRow (6 * 16 + j)) 16 = 59 ∧
    loop (fun j => compViolRow (7 * 16 + j)) 16 = 24 ∧
    loop (fun j => compViolRow (8 * 16 + j)) 16 = 46 ∧
    loop (fun j => compViolRow (9 * 16 + j)) 16 = 18 ∧
    loop (fun j => compViolRow (10 * 16 + j)) 16 = 30 ∧
    loop (fun j => compViolRow (11 * 16 + j)) 16 = 18 ∧
    loop (fun j => compViolRow (12 * 16 + j)) 16 = 30 ∧
    loop (fun j => compViolRow (13 * 16 + j)) 16 = 26 ∧
    loop (fun j => compViolRow (14 * 16 + j)) 16 = 46 ∧
    loop (fun j => compViolRow (15 * 16 + j)) 16 = 18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma nineQ_comp_viol_pairs :
    loop (fun z => if metodDMask.testBit z then
      loop (fun w => if compViolPairB z w = true then 1 else 0) 256 else 0) 256 = 2 * 238 := by
  have hrow : ∀ z, (if metodDMask.testBit z then
      loop (fun w => if compViolPairB z w = true then 1 else 0) 256 else 0) = compViolRow z := by
    intro z; unfold compViolRow; split_ifs
    · exact loop256_eq _
    · rfl
  rw [loop_congr fun z _ => hrow z, loop_blocks compViolRow 16 16, loop_sixteen]
  rcases nineQ_comp_blocks with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  dsimp [block]; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- **Theorem 26(b) — Sharp Bracket `1,123 ≤ d(ℒ_{9Q}(O*)) ≤ 1,358`:**
On the union of Metod Saniga's 9 ovoid-indexed hyperbolic quadrics `Q⁺(7,2)` in `W(7,2)`
(`255` observables, `4,725` contexts, automatically containing the 10th quadric `Q₀⁺(7,2)`),
every `±1` assignment violates at least `1,123` contexts, and `nineQuadricsOptNeg` attains
`1,358` violations (`1,596 - 238 = 1,358`). -/
theorem nine_ovoid_quadrics_bounds_1123_1358 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ allPoints 4, f u = 1 ∨ f u = -1) →
      1123 ≤ (metodOvoid.unionViolatedLines f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (metodOvoid.unionViolatedLines f).card = 1358) := by
  classical
  refine ⟨fun f hf => metodOvoid.nine_ovoid_quadrics_ge_1123 f hf, ?_⟩
  let f : Pt 4 → ℝ := fun u => ((sgnOf 4 nineQuadricsOptNeg u : ℤ) : ℝ)
  refine ⟨f, sgnOf_values 4 nineQuadricsOptNeg, ?_⟩
  set VA := allFlags4.filter fun p => f p.1 * f p.2 * f (p.1 + p.2) ≠ lineSign p.1 p.2
  have hVA_eq : VA = violated (cfg 4 allPoints4Mask) f := by
    ext p
    simp only [VA, violated, mem_filter, allFlags4_eq, cfg_allPoints4Mask_eq, allPts4_eq]
  have hfull : VA.card = 6 * 1596 := by
    rw [hVA_eq]
    have h := loop_blocks (fastViolRow 10 4 allPoints4Mask nineQuadricsOptNeg) 16 16
    rcases nineQ_full_vb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    rw [loop_sixteen] at h
    dsimp [block] at h
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at h
    have e : (2 : ℕ) ^ (2 * 4) = 16 * 16 := by norm_num
    rw [card_violated_cfg_fast (b := 10) (N := 4) (by norm_num) (by norm_num), e]
    exact h.trans (by norm_num)
  set V1 := VA.filter fun p => p.1 ∈ metodOvoid.setD ∧ p.2 ∈ metodOvoid.setD
  set V2 := VA.filter fun p => p.1 ∈ metodOvoid.setD ∧ p.1 + p.2 ∈ metodOvoid.setD
  set V3 := VA.filter fun p => p.2 ∈ metodOvoid.setD ∧ p.1 + p.2 ∈ metodOvoid.setD
  have hsubA : metodOvoid.unionFlags ⊆ allFlags4 := metodOvoid.unionFlags_subset_allFlags4
  have hno3 : ∀ p ∈ allFlags4, ¬ (p.1 ∈ metodOvoid.setD ∧ p.2 ∈ metodOvoid.setD ∧ p.1 + p.2 ∈ metodOvoid.setD) := by
    intro p hp ⟨h1, h2, h12⟩
    exact metodOvoid.not_all_three_in_setD h1 h2 h12 (mem_allFlags4.mp hp).2.2.2
  have hpartV : VA = metodOvoid.unionViolated f ∪ (V1 ∪ (V2 ∪ V3)) := by
    ext p
    simp only [VA, Ovoid4.unionViolated, V1, V2, V3, mem_union, mem_filter]
    constructor
    · rintro ⟨hpF, hpV⟩
      by_cases hU : p ∈ metodOvoid.unionFlags
      · exact Or.inl ⟨hU, hpV⟩
      · rw [metodOvoid.mem_unionFlags_iff hpF] at hU
        by_cases h1 : p.1 ∈ metodOvoid.setD ∧ p.2 ∈ metodOvoid.setD
        · exact Or.inr (Or.inl ⟨⟨hpF, hpV⟩, h1⟩)
        · by_cases h2 : p.1 ∈ metodOvoid.setD ∧ p.1 + p.2 ∈ metodOvoid.setD
          · exact Or.inr (Or.inr (Or.inl ⟨⟨hpF, hpV⟩, h2⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨⟨hpF, hpV⟩, ?_⟩))
            by_contra h3
            exact hU ⟨h1, h2, h3⟩
    · rintro (⟨hU, hpV⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨hsubA hU, hpV⟩
      · exact h
      · exact h
      · exact h
  have hd23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]; intro p h2 h3
    exact hno3 p (mem_filter.mp (mem_filter.mp h2).1).1 ⟨(mem_filter.mp h2).2.1, (mem_filter.mp h3).2.1, (mem_filter.mp h2).2.2⟩
  have hd123 : Disjoint V1 (V2 ∪ V3) := by
    rw [Finset.disjoint_left]; intro p h1 h23
    rcases mem_union.mp h23 with h2 | h3
    · exact hno3 p (mem_filter.mp (mem_filter.mp h1).1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
    · exact hno3 p (mem_filter.mp (mem_filter.mp h1).1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h3).2.2⟩
  have hd0 : Disjoint (metodOvoid.unionViolated f) (V1 ∪ (V2 ∪ V3)) := by
    rw [Finset.disjoint_left]; intro p hU hV
    have hnot := (metodOvoid.mem_unionFlags_iff (hsubA (mem_filter.mp hU).1)).mp (mem_filter.mp hU).1
    rcases mem_union.mp hV with h1 | h23
    · exact hnot.1 (mem_filter.mp h1).2
    · rcases mem_union.mp h23 with h2 | h3
      · exact hnot.2.1 (mem_filter.mp h2).2
      · exact hnot.2.2 (mem_filter.mp h3).2
  have hrot1 : ∀ u v : Pt 4, symp u v = 0 → lineSign (u + v) v = lineSign u v := fun u v h => by
    unfold lineSign
    have hmul : pauli (u + v) * pauli v = tau u v • pauli u := by
      have h2 := congrArg (fun M => M * pauli v) (pauli_mul u v)
      rw [Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, Matrix.smul_mul] at h2
      have hinv : tau u v * tau u v = 1 := by rw [← sq, tau_sq, h, eps_zero]
      have h3 := congrArg (fun M => tau u v • M) h2
      rw [smul_smul, hinv, one_smul] at h3; exact h3.symm
    rw [pauli_mul, add_assoc, pt_add_self, add_zero] at hmul
    have htr := congrArg (fun M => (M * pauli u).trace) hmul
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul, ↓reduceIte, smul_eq_mul] at htr
    rw [mul_right_cancel₀ (pow_ne_zero 4 (by norm_num)) htr]
  have hrot2 : ∀ u v : Pt 4, symp u v = 0 → lineSign u (u + v) = lineSign u v := fun u v h => by
    have hswap : ∀ a b : Pt 4, symp a b = 0 → lineSign b a = lineSign a b := fun a b hs => by
      unfold lineSign; rw [tau_swap, hs, eps_zero, one_mul]
    rw [← hswap u (u + v) (by rw [symp_add_right, symp_self, h, zero_add]), add_comm u v,
      hrot1 v u (by rwa [symp_comm]), hswap v u (by rwa [symp_comm])]
  have hV12 : V1.card = V2.card := by
    refine Finset.card_nbij' (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.1 + p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpV, huD, hvD⟩ := mem_filter.mp hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hpV
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvD hbad hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, ?_⟩, huD, by rwa [huuv]⟩
      dsimp only; rw [huuv, hrot2 u v huv]; simpa [mul_comm, mul_left_comm, mul_assoc] using hbad
    · intro ⟨u, v⟩ hp
      obtain ⟨hpV, huD, huvD⟩ := mem_filter.mp hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hpV
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD huvD hbad hu0 hv0 huv0 huv
      have huuv : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_allFlags4.mpr ⟨hu0, huv0, by rwa [huuv],
        by rw [symp_add_right, symp_self, huv, zero_add]⟩, ?_⟩, huD, huvD⟩
      dsimp only; rw [huuv, hrot2 u v huv]; simpa [mul_comm, mul_left_comm, mul_assoc] using hbad
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by dsimp only; rw [← add_assoc, pt_add_self, zero_add])
    · intro ⟨u, v⟩ _; exact Prod.ext rfl (by dsimp only; rw [← add_assoc, pt_add_self, zero_add])
  have hV13 : V1.card = V3.card := by
    refine Finset.card_nbij' (fun p => (p.1 + p.2, p.2)) (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨hpV, huD, hvD⟩ := mem_filter.mp hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hpV
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at huD hvD hbad hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, ?_⟩, hvD, by rwa [huvv]⟩
      dsimp only; rw [huvv, hrot1 u v huv]; simpa [mul_comm, mul_left_comm, mul_assoc] using hbad
    · intro ⟨u, v⟩ hp
      obtain ⟨hpV, hvD, huvD⟩ := mem_filter.mp hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hpV
      obtain ⟨hu0, hv0, huv0, huv⟩ := mem_allFlags4.mp hpF
      dsimp only at hvD huvD hbad hu0 hv0 huv0 huv
      have huvv : (u + v) + v = u := by rw [add_assoc, pt_add_self, add_zero]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_allFlags4.mpr ⟨huv0, hv0, by rwa [huvv],
        by rw [ExactDegreesN4N5.symp_add_left, huv, symp_self, add_zero]⟩, ?_⟩, huvD, hvD⟩
      dsimp only; rw [huvv, hrot1 u v huv]; simpa [mul_comm, mul_left_comm, mul_assoc] using hbad
    · intro ⟨u, v⟩ _; exact Prod.ext (by dsimp only; rw [add_assoc, pt_add_self, add_zero]) rfl
    · intro ⟨u, v⟩ _; exact Prod.ext (by dsimp only; rw [add_assoc, pt_add_self, add_zero]) rfl
  have hV1 : V1.card = 2 * 238 := by
    have hV1_eq : V1 = (((range 256) ×ˢ (range 256)).filter fun q =>
        compViolPairB q.1 q.2 = true).image (codePair 4) := by
      have h256 : 2 ^ (2 * 4) = 256 := by norm_num
      ext p
      simp only [V1, mem_filter]
      rw [hVA_eq, ← cfg_metodDMask_eq, violated_cfg, h256]
      simp only [mem_image, mem_filter, mem_product, mem_range]
      constructor
      · rintro ⟨⟨⟨z, w⟩, ⟨⟨hz, hw⟩, hviol⟩, rfl⟩, h1D, h2D⟩
        have hz' : z < 2 ^ (2 * 4) := by omega
        have hw' : w < 2 ^ (2 * 4) := by omega
        have hzD : metodDMask.testBit z = true := (ptOfCode_mem_cfg hz').mp h1D
        have hwD : metodDMask.testBit w = true := (ptOfCode_mem_cfg hw').mp h2D
        exact ⟨(z, w), ⟨⟨hz, hw⟩, by simp [compViolPairB, hzD, hwD, hviol]⟩, rfl⟩
      · rintro ⟨⟨z, w⟩, ⟨⟨hz, hw⟩, hcomp⟩, rfl⟩
        have hz' : z < 2 ^ (2 * 4) := by omega
        have hw' : w < 2 ^ (2 * 4) := by omega
        simp only [compViolPairB, Bool.and_eq_true] at hcomp
        exact ⟨⟨(z, w), ⟨⟨hz, hw⟩, hcomp.2.2⟩, rfl⟩,
          (ptOfCode_mem_cfg hz').mpr hcomp.1, (ptOfCode_mem_cfg hw').mpr hcomp.2.1⟩
    have h256 : 2 ^ (2 * 4) = 256 := by norm_num
    rw [hV1_eq, Finset.card_image_of_injOn
      ((codePair_injOn 4).mono (by rw [h256]; exact Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      card_pairs]
    have hloop_eq : loop (fun z => loop (fun w => if compViolPairB z w = true then 1 else 0) 256) 256 =
        loop (fun z => if metodDMask.testBit z then
          loop (fun w => if compViolPairB z w = true then 1 else 0) 256 else 0) 256 := by
      refine loop_congr fun z _ => ?_
      cases hz : metodDMask.testBit z
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hzero : loop (fun w => if compViolPairB z w = true then 1 else 0) 256 =
            loop (fun _ => 0) 256 := loop_congr fun w _ => by simp [compViolPairB, hz]
        rw [hzero, loop_zero]
      · simp
    rw [hloop_eq]
    exact nineQ_comp_viol_pairs
  have htotV : VA.card = (metodOvoid.unionViolated f).card + (V1.card + (V2.card + V3.card)) := by
    rw [hpartV, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd23]
  have h6 := metodOvoid.card_unionViolated_eq_six f
  omega

end HoggarBound.OctadOvoidQuadrics
