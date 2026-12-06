/-
Hoggar Bound Lab — Theorem 26(a) Upgraded: Universal Exact Contextuality Degree
`d(⋃_{i=1}^8 W_i(5,2)) = d(Q⁺(7,2) \ {p}) = 308`.

Completely closes the open `[303, 308]` bracket on Metod Saniga's octad of 8 quadratic `W(5,2)`
troilies (`octad-of-troilies2.pdf`, Plate 3) universally for ALL `135` points `p ∈ Q⁺(7,2)` and
EVERY off-quadric octad `O`, beating the Hoggar real spectral floor `303` by `+5` and matching the
certified `octadOptNeg` witness (`308`) with equality:

1. **Part 1 (`doily_ge_3`)**: Every `±1` assignment on `W(3,2)` (`allPoints 2`) violates at least
   `3` of its `15` contexts, proved via the `10` Mermin–Peres grids `grid2 w = transv w (Q⁺(3,2))`
   (`w : Pt 2, qform w = 0`), each having `≥ 1` violation (`mermin_peres` + `transv_violatedLines_eq`)
   and covering every flag of `W(3,2)` exactly `4` times (`4 · d ≥ 10 ⇒ d ≥ 3`).
2. **Part 2 (`q5plus_3q_ge_21`)**: Zero-gauge lift `lift2to3 : W(3,2) ≃ Q⁺(5,2) ∩ Y₀⊥` plus
   `realPolar_min_equiv` (`O⁺(6,2)` transitivity) shows every one of the `28` `Q(4,2)` doily sections
   in `Q⁺(5,2)` has `≥ 3` violations; covering every flag of `Q⁺(5,2)` `4` times (`card_odd_covering_flag`)
   gives `4 · d ≥ 28 · 3 = 84 ⇒ d(Q⁺(5,2)) ≥ 21`.
3. **Part 3 (`q5plus_section_ge_21`)**: Coordinate inclusion `embed3to4 : Q⁺(5,2) ≃ Q⁺(7,2) ∩ a₀⊥ ∩ b₀⊥`
   plus `O⁺(8,2)` transitivity on hyperbolic pairs `(a, b)` (`≤ 4` odd transvections `qform r = 1`,
   `transv_violatedLines_eq`) proves `21 ≤ d(Q⁺(7,2) ∩ a⊥ ∩ b⊥)` for EVERY anticommuting real pair
   `a, b ∈ Q⁺(7,2)`.
4. **Part 4 (`single_point_deletion_ge_308` & `octad_troilies_exact_308`)**:
   At the base point `p₀ = X₀`, the graph bijection `ψ : Pt 3 ≃ Q⁺(7,2) \ p₀⊥`,
   `ψ(x) = ((qform x, x.1), (1, x.2))` satisfies `symp (ψ x) (ψ y) = qform (x + y)` and yields
   `FamA` (`1,792` ordered pairs) and `FamB` (`64` pairs) of `Q⁺(5,2)` sections inside
   `Q⁺(7,2) \ {p₀}` with exact uniform weighted flag multiplicity `cA + 5 · cB = 144` across all
   `9,240` flags (`L_in`: `64 + 5 · 16 = 144`; `L_out`: `18 · 8 + 5 · 0 = 144`):
   `144 · d ≥ (1,792 + 5 · 64) · 21 = 44,352 = 144 · 308 ⇒ d ≥ 308`.
   Transporting from `p₀` to ANY `p ∈ Q⁺(7,2)` by `≤ 2` odd transvections gives
   `308 ≤ d(Q⁺(7,2) \ {p})` universally for all `135` points and every off-quadric octad,
   and combining with `octadOptNeg` establishes `d(⋃_{i=1}^8 W_i(5,2)) = 308` EXACTLY.

Zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import HoggarBound.TwoQubit
import HoggarBound.OctadOvoidQuadrics

open Finset HoggarBound ExactDegreesN4N5 OctadOvoidQuadrics
open scoped BigOperators

namespace HoggarBound.OctadExact308

/-! ### Part 0. Auxiliary Character-Sum Helpers -/

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private lemma mem_real {N : ℕ} {u : Pt N} : u ∈ realPoints N ↔ u ≠ 0 ∧ qform u = 0 := by
  simp [realPoints]

private lemma sum_eps_symp_left {N : ℕ} {a : Pt N} (ha : a ≠ 0) :
    ∑ w : Pt N, eps (symp w a) = 0 := by
  have h : ∀ w : Pt N, eps (symp w a) = eps (symp a w) := fun w => by rw [symp_comm]
  simp_rw [h]; exact sum_eps_symp ha

/-- Exact count of solutions to two independent linear symplectic equations on `Pt N`:
    for `u, v, u + v ≠ 0` and any `a, b : ZMod 2`,
    `4 * |{x : Pt N | symp u x = a ∧ symp v x = b}| = 4 ^ N`. -/
private lemma card_two_linear {N : ℕ} {u v : Pt N} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0)
    (a b : ZMod 2) :
    4 * (univ.filter fun x : Pt N => symp u x = a ∧ symp v x = b).card = 4 ^ N := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hind : ∀ x : Pt N,
      (if symp u x = a ∧ symp v x = b then (1 : ℂ) else 0) =
      (1 + eps a * eps (symp u x) + eps b * eps (symp v x) +
        eps (a + b) * eps (symp (u + v) x)) / 4 := by
    intro x
    have ha : (if symp u x = a then (1 : ℂ) else 0) = (1 + eps a * eps (symp u x)) / 2 := by
      rcases zmod2_cases (symp u x) with h1 | h1 <;> rcases zmod2_cases a with h2 | h2 <;>
        simp [h1, h2]
    have hb : (if symp v x = b then (1 : ℂ) else 0) = (1 + eps b * eps (symp v x)) / 2 := by
      rcases zmod2_cases (symp v x) with h1 | h1 <;> rcases zmod2_cases b with h2 | h2 <;>
        simp [h1, h2]
    have hm : (if symp u x = a ∧ symp v x = b then (1 : ℂ) else 0) =
        (if symp u x = a then (1 : ℂ) else 0) * (if symp v x = b then (1 : ℂ) else 0) := by
      by_cases c1 : symp u x = a <;> by_cases c2 : symp v x = b <;> simp [c1, c2]
    rw [hm, ha, hb, symp_add_left, eps_add, eps_add]; ring
  have hC : (((univ.filter fun x : Pt N => symp u x = a ∧ symp v x = b).card : ℕ) : ℂ) =
      ((4 : ℂ) ^ N) / 4 := by
    rw [Finset.card_filter]; push_cast
    simp_rw [hind, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_eps_symp hu, sum_eps_symp hv, sum_eps_symp huv, Finset.sum_const,
      Finset.card_univ, card_pt, nsmul_eq_mul, mul_one]
    push_cast; ring
  have h2 : ((4 * (univ.filter fun x : Pt N => symp u x = a ∧ symp v x = b).card : ℕ) : ℂ) =
      ((4 ^ N : ℕ) : ℂ) := by
    push_cast; rw [hC]; ring
  exact_mod_cast h2

open Classical in
private lemma six_mul_sum_violatedLines {N : ℕ} {γ : Type*}
    (T : Finset (Pt N)) (h0 : (0 : Pt N) ∉ T)
    (I : Finset γ) (S : γ → Finset (Pt N)) (hsub : ∀ x ∈ I, S x ⊆ T)
    (f : Pt N → ℝ) :
    6 * ∑ x ∈ I, (violatedLines (S x) f).card =
      ∑ p ∈ violated T f, (I.filter fun x => p ∈ flags (S x)).card := by
  have h6 : 6 * ∑ x ∈ I, (violatedLines (S x) f).card = ∑ x ∈ I, (violated (S x) f).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx =>
      (card_violated_eq_six (S x) (fun h => h0 (hsub x hx h)) f).symm
  have hfilt : ∀ x ∈ I, violated (S x) f = (violated T f).filter fun p => p ∈ flags (S x) := by
    intro x hx; ext p; simp only [violated, mem_filter]
    constructor
    · rintro ⟨hpS, hbad⟩
      obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hpS
      exact ⟨⟨mem_flags.mpr ⟨hsub x hx h1, hsub x hx h2, hsub x hx h3, hs⟩, hbad⟩, hpS⟩
    · rintro ⟨⟨_, hbad⟩, hpS⟩; exact ⟨hpS, hbad⟩
  rw [h6, Finset.sum_congr rfl fun x hx => congrArg Finset.card (hfilt x hx)]
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]

open Classical in
/-- Weighted two-family flag double-counting inequality:
    if every flag `p` of `T` has weighted coverage `cA(p) + kB * cB(p) ≤ C`, then
    `∑_{a ∈ IA} |violatedLines (SA a)| + kB * ∑_{b ∈ IB} |violatedLines (SB b)| ≤ C * |violatedLines T|`. -/
private lemma weighted_cover_le {N : ℕ} {α β : Type*}
    (T : Finset (Pt N)) (h0 : (0 : Pt N) ∉ T)
    (IA : Finset α) (SA : α → Finset (Pt N)) (hsubA : ∀ a ∈ IA, SA a ⊆ T)
    (IB : Finset β) (SB : β → Finset (Pt N)) (hsubB : ∀ b ∈ IB, SB b ⊆ T)
    (kB C : ℕ)
    (hcov : ∀ p ∈ flags T,
      (IA.filter fun a => p ∈ flags (SA a)).card +
        kB * (IB.filter fun b => p ∈ flags (SB b)).card ≤ C)
    (f : Pt N → ℝ) :
    (∑ a ∈ IA, (violatedLines (SA a) f).card) +
      kB * (∑ b ∈ IB, (violatedLines (SB b) f).card) ≤ C * (violatedLines T f).card := by
  have hA := six_mul_sum_violatedLines T h0 IA SA hsubA f
  have hB := six_mul_sum_violatedLines T h0 IB SB hsubB f
  have hT6 := card_violated_eq_six T h0 f
  have hsum :
      ∑ p ∈ violated T f,
        ((IA.filter fun a => p ∈ flags (SA a)).card +
          kB * (IB.filter fun b => p ∈ flags (SB b)).card) ≤
      C * (violated T f).card := by
    calc ∑ p ∈ violated T f, _
        ≤ ∑ _p ∈ violated T f, C := Finset.sum_le_sum fun p hp => hcov p (mem_filter.mp hp).1
      _ = (violated T f).card * C := by rw [Finset.sum_const, smul_eq_mul]
      _ = C * (violated T f).card := Nat.mul_comm _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hA, ← hB, hT6] at hsum
  have h6le :
      6 * ((∑ a ∈ IA, (violatedLines (SA a) f).card) +
        kB * (∑ b ∈ IB, (violatedLines (SB b) f).card)) ≤
      6 * (C * (violatedLines T f).card) := by
    calc 6 * ((∑ a ∈ IA, (violatedLines (SA a) f).card) +
          kB * (∑ b ∈ IB, (violatedLines (SB b) f).card))
        = 6 * (∑ a ∈ IA, (violatedLines (SA a) f).card) +
            kB * (6 * ∑ b ∈ IB, (violatedLines (SB b) f).card) := by ring
      _ ≤ C * (6 * (violatedLines T f).card) := hsum
      _ = 6 * (C * (violatedLines T f).card) := by ring
  omega

/-! ### Part 1. Exact Doily Lower Bound `d(W(3,2)) ≥ 3` -/

/-- The 10 Mermin–Peres grids `Q⁺(3,2)` inside `W(3,2)`, indexed by `w : Pt 2` with `qform w = 0`. -/
irreducible_def grid2 (w : Pt 2) : Finset (Pt 2) := (realPoints 2).image (transv w)

private lemma mem_grid2 {w u : Pt 2} (hw : qform w = 0) :
    u ∈ grid2 w ↔ u ≠ 0 ∧ qform u + symp w u = 0 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have hq : ∀ x : Pt 2, qform (transv w x) = qform x + symp w x := by
    intro x; unfold transv
    rcases zmod2_cases (symp w x) with hs | hs
    · simp [hs]
    · simp only [hs, h01, ↓reduceIte, qform_add, hw, symp_comm x w]; ring
  rw [grid2_def]
  simp only [mem_image, mem_real]
  constructor
  · rintro ⟨x, ⟨hx0, hqx⟩, rfl⟩
    refine ⟨fun h => hx0 (transv_injective w (h.trans (transv_zero w).symm)), ?_⟩
    have hsw : symp w (transv w x) = symp w x := by
      unfold transv
      rcases zmod2_cases (symp w x) with h | h <;> simp [h, symp_add_right, symp_self]
    rw [hq, hsw, hqx, zero_add]; exact zmod2_add_self _
  · rintro ⟨hu0, hqu⟩
    refine ⟨transv w u, ⟨fun h => hu0 (by rw [← transv_involutive w u, h, transv_zero]), ?_⟩,
      transv_involutive w u⟩
    rw [hq]; exact hqu

/-- **Stage 1 (`doily_ge_3`):** Every `±1` assignment on the two-qubit doily `W(3,2)` violates
at least `3` of its `15` contexts. -/
theorem doily_ge_3 (f : Pt 2 → ℝ) (hf : ∀ u ∈ allPoints 2, f u = 1 ∨ f u = -1) :
    3 ≤ (violatedLines (allPoints 2) f).card := by
  classical
  let I : Finset (Pt 2) := univ.filter fun w => qform w = 0
  have hI : I.card = 10 := by
    have hq := card_qzero (N := 2); norm_num at hq; dsimp [I]; omega
  have hsub : ∀ w ∈ I, grid2 w ⊆ allPoints 2 := by
    intro w hw u hu
    exact mem_erase.mpr ⟨((mem_grid2 (mem_filter.mp hw).2).mp hu).1, mem_univ _⟩
  have hcov : ∀ p ∈ flags (allPoints 2),
      (I.filter fun w => p ∈ flags (grid2 w)).card +
        0 * ((∅ : Finset Unit).filter fun _ => p ∈ flags ∅).card ≤ 4 := by
    intro p hp
    simp only [zero_mul, add_zero]
    obtain ⟨h1, h2, h3, _⟩ := mem_flags.mp hp
    have hp1 : p.1 ≠ 0 := (mem_erase.mp h1).1
    have hp2 : p.2 ≠ 0 := (mem_erase.mp h2).1
    have hp3 : p.1 + p.2 ≠ 0 := (mem_erase.mp h3).1
    have hle : (I.filter fun w => p ∈ flags (grid2 w)) ⊆
        univ.filter fun w : Pt 2 => symp p.1 w = qform p.1 ∧ symp p.2 w = qform p.2 := by
      intro w hw
      obtain ⟨hwI, hpG⟩ := mem_filter.mp hw
      have hqw : qform w = 0 := (mem_filter.mp hwI).2
      obtain ⟨g1, g2, _, _⟩ := mem_flags.mp hpG
      have e1 : symp p.1 w = qform p.1 := by
        rw [symp_comm]; exact (zmod2_eq_of_add_eq_zero ((mem_grid2 hqw).mp g1).2).symm
      have e2 : symp p.2 w = qform p.2 := by
        rw [symp_comm]; exact (zmod2_eq_of_add_eq_zero ((mem_grid2 hqw).mp g2).2).symm
      exact mem_filter.mpr ⟨mem_univ _, e1, e2⟩
    have hc4 : (univ.filter fun w : Pt 2 => symp p.1 w = qform p.1 ∧ symp p.2 w = qform p.2).card = 4 := by
      have := card_two_linear hp1 hp2 hp3 (qform p.1) (qform p.2); norm_num at this; omega
    exact (Finset.card_le_card hle).trans (le_of_eq hc4)
  have hsum := weighted_cover_le (allPoints 2) (by intro h; exact (mem_erase.mp h).1 rfl)
    I grid2 hsub (∅ : Finset Unit) (fun _ => ∅) (fun _ h => absurd h (notMem_empty _)) 0 4 hcov f
  simp only [zero_mul, add_zero] at hsum
  have hlow : I.card ≤ ∑ w ∈ I, (violatedLines (grid2 w) f).card := by
    calc I.card = ∑ _w ∈ I, 1 := by simp
      _ ≤ ∑ w ∈ I, (violatedLines (grid2 w) f).card := by
        refine Finset.sum_le_sum fun w hw => ?_
        have h0 : (0 : Pt 2) ∉ grid2 w := fun h => (mem_erase.mp (hsub w hw h)).1 rfl
        obtain ⟨g, hg, hcg⟩ := transv_violatedLines_eq w (grid2 w) h0 f
          (fun u hu => hf u (hsub w hw hu))
        have himg : (grid2 w).image (transv w) = realPoints 2 := by
          ext u; rw [grid2_def]; simp only [mem_image]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [transv_involutive]
          · intro hu; exact ⟨transv w u, ⟨u, hu, rfl⟩, transv_involutive w u⟩
        rw [himg] at hg hcg
        rw [← hcg]
        exact mermin_peres.1 g hg
  rw [hI] at hlow
  omega

/-! ### Part 2. Three-Qubit Hyperbolic Quadric `d(Q⁺(5,2)) ≥ 21` -/

/-- Zero-gauge symplectic & sign-preserving lift `W(3,2) ↪ Q⁺(5,2) ∩ Y₀⊥`. -/
private def lift2to3 (u : Pt 2) : Pt 3 :=
  (Fin.cons (qform u) u.1, Fin.cons (qform u) u.2)

private lemma lift2to3_injective : Function.Injective lift2to3 := by
  intro u v h
  exact Prod.ext
    (funext fun i => by simpa [lift2to3] using congrFun (congrArg Prod.fst h) i.succ)
    (funext fun i => by simpa [lift2to3] using congrFun (congrArg Prod.snd h) i.succ)

private lemma lift2to3_zero : lift2to3 0 = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift2to3, qform_zero]

private lemma lift2to3_qform (u : Pt 2) : qform (lift2to3 u) = 0 := by
  simp only [qform, lift2to3, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hsq : qform u * qform u = qform u := by rcases zmod2_cases (qform u) with h | h <;> simp [h]
  change qform u * qform u + qform u = 0
  rw [hsq, zmod2_add_self]

private lemma lift2to3_symp_Y0 (u : Pt 2) : symp (Y0 3 (by norm_num)) (lift2to3 u) = 0 := by
  simp [symp, Y0, lift2to3, single_dotProduct, dotProduct_single, zmod2_add_self]

private lemma lift2to3_symp (u v : Pt 2) : symp (lift2to3 u) (lift2to3 v) = symp u v := by
  simp only [symp, lift2to3, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h2 : qform u * qform v + qform v * qform u = 0 := by
    rw [mul_comm (qform v) (qform u), zmod2_add_self]
  calc qform u * qform v + ∑ i : Fin 2, u.2 i * v.1 i +
        (qform v * qform u + ∑ i : Fin 2, v.2 i * u.1 i)
      = (qform u * qform v + qform v * qform u) +
        (∑ i : Fin 2, u.2 i * v.1 i + ∑ i : Fin 2, v.2 i * u.1 i) := by ring
    _ = ∑ i : Fin 2, u.2 i * v.1 i + ∑ i : Fin 2, v.2 i * u.1 i := by rw [h2, zero_add]

private lemma lift2to3_add {u v : Pt 2} (hs : symp u v = 0) :
    lift2to3 (u + v) = lift2to3 u + lift2to3 v := by
  have hq : qform (u + v) = qform u + qform v := by rw [qform_add, hs, add_zero]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [lift2to3, hq]

private lemma ycount_lift2to3 (u : Pt 2) :
    ycount (lift2to3 u) = ycount u + if qform u = 1 then 1 else 0 := by
  unfold ycount
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  simp only [lift2to3, Fin.cons_zero, Fin.cons_succ, and_self]; ring

private lemma lineSign_lift2to3 {u v : Pt 2} (hs : symp u v = 0) :
    lineSign (lift2to3 u) (lift2to3 v) = lineSign u v := by
  unfold lineSign
  congr 1
  rw [tau, tau, ← lift2to3_add hs]
  have hq : qform (u + v) = qform u + qform v := by rw [qform_add, hs, add_zero]
  have hdot : (lift2to3 u).2 ⬝ᵥ (lift2to3 v).1 = qform u * qform v + u.2 ⬝ᵥ v.1 := by
    simp [lift2to3, dotProduct, Fin.sum_univ_succ]
  rw [ycount_lift2to3 u, ycount_lift2to3 v, ycount_lift2to3 (u + v), chi, hdot, eps_add, hq]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (qform u) with hu | hu <;> rcases zmod2_cases (qform v) with hv | hv
  · simp [hu, hv, chi]
  · simp only [hu, hv, zero_add, zero_mul, eps_zero, one_mul, ↓reduceIte, h01, add_zero, chi]
    rw [show ycount u + (ycount v + 1) + 3 * (ycount (u + v) + 1) =
        (ycount u + ycount v + 3 * ycount (u + v)) + 4 by ring,
      pow_add, Complex.I_pow_four, mul_one]
  · simp only [hu, hv, add_zero, mul_zero, eps_zero, one_mul, ↓reduceIte, h01, chi]
    rw [show ycount u + 1 + ycount v + 3 * (ycount (u + v) + 1) =
        (ycount u + ycount v + 3 * ycount (u + v)) + 4 by ring,
      pow_add, Complex.I_pow_four, mul_one]
  · simp only [hu, hv, h11, h01, mul_one, eps_one, ↓reduceIte, add_zero, chi]
    rw [show ycount u + 1 + (ycount v + 1) + 3 * ycount (u + v) =
        (ycount u + ycount v + 3 * ycount (u + v)) + 2 by ring,
      pow_add, Complex.I_sq]; ring

private lemma image_lift2to3_allPoints :
    (allPoints 2).image lift2to3 = realPolar 3 (Y0 3 (by norm_num)) := by
  ext x
  simp only [mem_image, allPoints, mem_erase, mem_univ, and_true, realPolar, realPoints,
    mem_filter, true_and]
  constructor
  · rintro ⟨u, hu0, rfl⟩
    exact ⟨⟨fun h0 => hu0 (lift2to3_injective (h0.trans lift2to3_zero.symm)),
      lift2to3_qform u⟩, lift2to3_symp_Y0 u⟩
  · rintro ⟨⟨hx0, hqx⟩, hsy⟩
    let u : Pt 2 := (fun i => x.1 i.succ, fun i => x.2 i.succ)
    have h0eq : x.1 0 = x.2 0 := by
      simp only [symp, Y0, single_dotProduct, dotProduct_single, one_mul, mul_one] at hsy
      exact zmod2_eq_of_add_eq_zero hsy
    have hq0 : x.2 0 = qform u := by
      simp only [qform, dotProduct, Fin.sum_univ_succ] at hqx
      rw [← h0eq] at hqx
      have hsq : x.1 0 * x.1 0 = x.1 0 := by rcases zmod2_cases (x.1 0) with h | h <;> simp [h]
      change x.1 0 * x.1 0 + qform u = 0 at hqx
      rw [hsq] at hqx; rw [← h0eq]; exact zmod2_eq_of_add_eq_zero hqx
    have hxu : lift2to3 u = x := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        refine Fin.cases ?_ (fun j => rfl) i <;> simp [lift2to3, ← hq0, h0eq]
    have hu0 : u ≠ 0 := fun hu => hx0 (by rw [← hxu, hu, lift2to3_zero])
    exact ⟨u, hu0, hxu⟩

private lemma realPolar3_Y0_ge_3 (f : Pt 3 → ℝ)
    (hf : ∀ u ∈ realPolar 3 (Y0 3 (by norm_num)), f u = 1 ∨ f u = -1) :
    3 ≤ (violatedLines (realPolar 3 (Y0 3 (by norm_num))) f).card := by
  have h0_2 : (0 : Pt 2) ∉ allPoints 2 := by simp [allPoints]
  have h0_3 : (0 : Pt 3) ∉ realPolar 3 (Y0 3 (by norm_num)) := by simp [realPolar, realPoints]
  have hcard : (violated (allPoints 2) (f ∘ lift2to3)).card =
      (violated (realPolar 3 (Y0 3 (by norm_num))) f).card := by
    rw [← image_lift2to3_allPoints]
    refine Finset.card_bij (fun p _ => (lift2to3 p.1, lift2to3 p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hp
      obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hpF
      refine mem_filter.mpr ⟨mem_flags.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2,
        by rw [← lift2to3_add hs]; exact mem_image_of_mem _ h3, by rw [lift2to3_symp, hs]⟩, ?_⟩
      rw [← lift2to3_add hs, lineSign_lift2to3 hs]; exact hbad
    · intro p1 _ p2 _ heq
      exact Prod.ext (lift2to3_injective (congrArg Prod.fst heq))
        (lift2to3_injective (congrArg Prod.snd heq))
    · intro q hq
      rcases q with ⟨q1, q2⟩
      obtain ⟨hqF, hbad⟩ := mem_filter.mp hq
      obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hqF
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h2
      have hsu : symp u v = 0 := by rw [← lift2to3_symp]; exact hs
      have huv : u + v ∈ allPoints 2 := by
        obtain ⟨w, hw, hweq⟩ := mem_image.mp h3
        rw [← lift2to3_add hsu] at hweq
        exact (lift2to3_injective hweq) ▸ hw
      refine ⟨(u, v), mem_filter.mpr ⟨mem_flags.mpr ⟨hu, hv, huv, hsu⟩, ?_⟩, rfl⟩
      dsimp [Function.comp]
      rw [← lineSign_lift2to3 hsu, lift2to3_add hsu]; exact hbad
  have h6_2 := card_violated_eq_six (allPoints 2) h0_2 (f ∘ lift2to3)
  have h6_3 := card_violated_eq_six (realPolar 3 (Y0 3 (by norm_num))) h0_3 f
  have hd := doily_ge_3 (f ∘ lift2to3) (fun u hu =>
    hf (lift2to3 u) (image_lift2to3_allPoints ▸ mem_image_of_mem _ hu))
  omega

/-- **Stage 2a (`q5plus_3q_ge_21`):** Every `±1` assignment on the three-qubit hyperbolic quadric
`Q⁺(5,2) = realPoints 3` (`35` observables, `105` contexts) violates at least `21` contexts. -/
theorem q5plus_3q_ge_21 (f : Pt 3 → ℝ) (hf : ∀ u ∈ realPoints 3, f u = 1 ∨ f u = -1) :
    21 ≤ (violatedLines (realPoints 3) f).card := by
  let I : Finset (Pt 3) := univ.filter fun w => qform w = 1
  have hI : I.card = 28 := by
    have := card_qform_one 3; norm_num at this; dsimp [I]; omega
  have hsub : ∀ w ∈ I, realPolar 3 w ⊆ realPoints 3 := fun w _ u hu => (mem_filter.mp hu).1
  have hcov : ∀ p ∈ flags (realPoints 3), (I.filter fun w => p ∈ flags (realPolar 3 w)).card ≤ 4 := by
    intro p hp
    obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hp
    obtain ⟨hu0, hqu⟩ := mem_real.mp h1
    obtain ⟨hv0, hqv⟩ := mem_real.mp h2
    obtain ⟨huv0, _⟩ := mem_real.mp h3
    have hle : I.filter (fun w => p ∈ flags (realPolar 3 w)) ⊆
        univ.filter fun w : Pt 3 => qform w = 1 ∧ symp w p.1 = qform p.1 ∧ symp w p.2 = qform p.2 := by
      intro w hw
      obtain ⟨hwI, hpR⟩ := mem_filter.mp hw
      obtain ⟨r1, r2, _, _⟩ := mem_flags.mp hpR
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hwI).2,
        by rw [(mem_filter.mp r1).2, hqu], by rw [(mem_filter.mp r2).2, hqv]⟩
    have hc := card_odd_covering_flag hu0 hv0 huv0 hs
    have hle_c := Finset.card_le_card hle
    norm_num at hc; omega
  have hsum := sum_violatedLines_le_of_cover (realPoints 3) (by simp [realPoints]) I
    (realPolar 3) hsub 4 hcov f
  have hlow : I.card * 3 ≤ ∑ w ∈ I, (violatedLines (realPolar 3 w) f).card := by
    calc I.card * 3 = ∑ _w ∈ I, 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ I, (violatedLines (realPolar 3 w) f).card := by
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨g, hg, hcg⟩ := realPolar_min_equiv (by norm_num) (qform_Y0 3 (by norm_num))
          (mem_filter.mp hw).2 f (fun u hu => hf u (hsub w hw hu))
        rw [← hcg]; exact realPolar3_Y0_ge_3 g hg
  rw [hI] at hlow
  omega

/-! ### Part 3. Every `Q⁺(5,2)` Hyperbolic Section Inside `Q⁺(7,2)` Has `d ≥ 21` -/

/-- The hyperbolic `Q⁺(5,2)` section `Q⁺(7,2) ∩ a⊥ ∩ b⊥` for an anticommuting real pair `(a, b)`. -/
irreducible_def q5Section (a b : Pt 4) : Finset (Pt 4) :=
  (realPoints 4).filter fun u => symp a u = 0 ∧ symp b u = 0

lemma mem_q5Section {a b u : Pt 4} :
    u ∈ q5Section a b ↔ u ∈ realPoints 4 ∧ symp a u = 0 ∧ symp b u = 0 := by
  rw [q5Section_def]; simp only [mem_filter]

private lemma image_transv_q5Section {r : Pt 4} (hr : qform r = 1) (a b : Pt 4) :
    (q5Section a b).image (transv r) = q5Section (transv r a) (transv r b) := by
  ext x
  simp only [mem_image, mem_q5Section, mem_real]
  constructor
  · rintro ⟨u, ⟨⟨hu0, hqu⟩, hsa, hsb⟩, rfl⟩
    exact ⟨⟨fun h => hu0 (transv_injective r (h.trans (transv_zero r).symm)),
      by rw [qform_transv_of_qform_one hr, hqu]⟩,
      by rw [transv_symp, hsa], by rw [transv_symp, hsb]⟩
  · rintro ⟨⟨hx0, hqx⟩, hsa, hsb⟩
    refine ⟨transv r x, ⟨⟨fun h => hx0 (by rw [← transv_involutive r x, h, transv_zero]),
      by rw [qform_transv_of_qform_one hr, hqx]⟩,
      by rw [← transv_symp r a (transv r x), transv_involutive, hsa],
      by rw [← transv_symp r b (transv r x), transv_involutive, hsb]⟩, transv_involutive r x⟩

/-- Canonical base hyperbolic pair `a₀ = X₀`, `b₀ = Z₀` in `Q⁺(7,2)`. -/
private def baseX0 : Pt 4 := (Pi.single 0 1, 0)
private def baseZ0 : Pt 4 := (0, Pi.single 0 1)

private lemma baseX0_mem : baseX0 ∈ realPoints 4 := by
  rw [mem_real]; refine ⟨?_, by simp [qform, baseX0]⟩
  intro h; have := congrFun (congrArg Prod.fst h) 0; simp [baseX0] at this

private lemma baseZ0_mem : baseZ0 ∈ realPoints 4 := by
  rw [mem_real]; refine ⟨?_, by simp [qform, baseZ0]⟩
  intro h; have := congrFun (congrArg Prod.snd h) 0; simp [baseZ0] at this

private lemma symp_baseX0_baseZ0 : symp baseX0 baseZ0 = 1 := by
  simp [symp, baseX0, baseZ0]

private lemma symp_baseX0 (u : Pt 4) : symp baseX0 u = u.2 0 := by
  simp [symp, baseX0, dotProduct_single]

private lemma symp_baseZ0 (u : Pt 4) : symp baseZ0 u = u.1 0 := by
  simp [symp, baseZ0, single_dotProduct]

/-- Trivial coordinate embedding `u ↦ I ⊗ u` from `Pt 3` into `Pt 4`. -/
private def embed3to4 (u : Pt 3) : Pt 4 := (Fin.cons 0 u.1, Fin.cons 0 u.2)

private lemma embed3to4_injective : Function.Injective embed3to4 := by
  intro u v h
  exact Prod.ext
    (funext fun i => by simpa [embed3to4] using congrFun (congrArg Prod.fst h) i.succ)
    (funext fun i => by simpa [embed3to4] using congrFun (congrArg Prod.snd h) i.succ)

private lemma embed3to4_zero : embed3to4 0 = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed3to4]

private lemma embed3to4_add (u v : Pt 3) : embed3to4 (u + v) = embed3to4 u + embed3to4 v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed3to4]

private lemma embed3to4_qform (u : Pt 3) : qform (embed3to4 u) = qform u := by
  simp [qform, embed3to4, dotProduct, Fin.sum_univ_succ]

private lemma embed3to4_symp (u v : Pt 3) : symp (embed3to4 u) (embed3to4 v) = symp u v := by
  simp [symp, embed3to4, dotProduct, Fin.sum_univ_succ]

private lemma ycount_embed3to4 (u : Pt 3) : ycount (embed3to4 u) = ycount u := by
  unfold ycount
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [embed3to4, h01]

private lemma lineSign_embed3to4 (u v : Pt 3) :
    lineSign (embed3to4 u) (embed3to4 v) = lineSign u v := by
  unfold lineSign; congr 1
  rw [tau, tau, ← embed3to4_add, ycount_embed3to4, ycount_embed3to4, ycount_embed3to4]
  have hdot : (embed3to4 u).2 ⬝ᵥ (embed3to4 v).1 = u.2 ⬝ᵥ v.1 := by
    simp [embed3to4, dotProduct, Fin.sum_univ_succ]
  simp only [chi, hdot]

private lemma image_embed3to4_realPoints :
    (realPoints 3).image embed3to4 = q5Section baseX0 baseZ0 := by
  ext x
  simp only [mem_image, mem_q5Section, mem_real, symp_baseX0, symp_baseZ0]
  constructor
  · rintro ⟨u, ⟨hu0, hqu⟩, rfl⟩
    exact ⟨⟨fun h0 => hu0 (embed3to4_injective (h0.trans embed3to4_zero.symm)),
      by rw [embed3to4_qform, hqu]⟩, by simp [embed3to4], by simp [embed3to4]⟩
  · rintro ⟨⟨hx0, hqx⟩, hx20, hx10⟩
    let u : Pt 3 := (fun i => x.1 i.succ, fun i => x.2 i.succ)
    have hxu : embed3to4 u = x := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        refine Fin.cases ?_ (fun j => rfl) i <;> simp [embed3to4, hx10, hx20]
    have hu0 : u ≠ 0 := fun hu => hx0 (by rw [← hxu, hu, embed3to4_zero])
    have hqu : qform u = 0 := by rw [← embed3to4_qform, hxu, hqx]
    exact ⟨u, ⟨hu0, hqu⟩, hxu⟩

private lemma q5Section_base_ge_21 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ q5Section baseX0 baseZ0, f u = 1 ∨ f u = -1) :
    21 ≤ (violatedLines (q5Section baseX0 baseZ0) f).card := by
  have h0_3 : (0 : Pt 3) ∉ realPoints 3 := fun h => (mem_real.mp h).1 rfl
  have h0_4 : (0 : Pt 4) ∉ q5Section baseX0 baseZ0 := fun h => (mem_real.mp (mem_q5Section.mp h).1).1 rfl
  have hcard : (violated (realPoints 3) (f ∘ embed3to4)).card =
      (violated (q5Section baseX0 baseZ0) f).card := by
    rw [← image_embed3to4_realPoints]
    refine Finset.card_bij (fun p _ => (embed3to4 p.1, embed3to4 p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpF, hbad⟩ := mem_filter.mp hp
      obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hpF
      refine mem_filter.mpr ⟨mem_flags.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2,
        by rw [← embed3to4_add]; exact mem_image_of_mem _ h3, by rw [embed3to4_symp, hs]⟩, ?_⟩
      rw [← embed3to4_add, lineSign_embed3to4]; exact hbad
    · intro p1 _ p2 _ heq
      exact Prod.ext (embed3to4_injective (congrArg Prod.fst heq))
        (embed3to4_injective (congrArg Prod.snd heq))
    · intro q hq
      rcases q with ⟨q1, q2⟩
      obtain ⟨hqF, hbad⟩ := mem_filter.mp hq
      obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hqF
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h2
      have hsu : symp u v = 0 := by rw [← embed3to4_symp]; exact hs
      have huv : u + v ∈ realPoints 3 := by
        obtain ⟨w, hw, hweq⟩ := mem_image.mp h3
        rw [← embed3to4_add] at hweq
        exact (embed3to4_injective hweq) ▸ hw
      refine ⟨(u, v), mem_filter.mpr ⟨mem_flags.mpr ⟨hu, hv, huv, hsu⟩, ?_⟩, rfl⟩
      dsimp [Function.comp]
      rw [← lineSign_embed3to4, embed3to4_add]; exact hbad
  have h6_3 := card_violated_eq_six (realPoints 3) h0_3 (f ∘ embed3to4)
  have h6_4 := card_violated_eq_six (q5Section baseX0 baseZ0) h0_4 f
  have hd := q5plus_3q_ge_21 (f ∘ embed3to4) (fun u hu =>
    hf (embed3to4 u) (image_embed3to4_realPoints ▸ mem_image_of_mem _ hu))
  omega

/-- For any distinct commuting `p, q ∈ Q⁺(7,2)`, there exists `c ∈ Q⁺(7,2)` anticommuting with both
(`32` such points exist). -/
private lemma exists_common_anticomm_real4 {p q : Pt 4}
    (hp : p ∈ realPoints 4) (hq : q ∈ realPoints 4) (hne : p ≠ q) (hcomm : symp p q = 0) :
    ∃ c ∈ realPoints 4, symp p c = 1 ∧ symp q c = 1 := by
  obtain ⟨hp0, hqp⟩ := mem_real.mp hp
  obtain ⟨hq0, hqq⟩ := mem_real.mp hq
  have hpq0 : p + q ≠ 0 := fun h => hne (pt_eq_of_add_eq_zero h)
  have hqpq : qform (p + q) = 0 := by rw [qform_add, hqp, hqq, hcomm]; decide
  have hind : ∀ c : Pt 4,
      (if qform c = 0 ∧ symp p c = 1 ∧ symp q c = 1 then (1 : ℂ) else 0) =
      (1 - eps (symp p c) - eps (symp q c) + eps (symp (p + q) c) +
        eps (qform c) - eps (qform c + symp p c) - eps (qform c + symp q c) +
        eps (qform c + symp (p + q) c)) / 8 := by
    intro c
    have h1 : (if qform c = 0 then (1 : ℂ) else 0) = (1 + eps (qform c)) / 2 := indicator_eq _
    have h2 : (if symp p c = 1 then (1 : ℂ) else 0) = (1 - eps (symp p c)) / 2 := by
      rcases zmod2_cases (symp p c) with h | h <;> simp [h]
    have h3 : (if symp q c = 1 then (1 : ℂ) else 0) = (1 - eps (symp q c)) / 2 := by
      rcases zmod2_cases (symp q c) with h | h <;> simp [h]
    have hm : (if qform c = 0 ∧ symp p c = 1 ∧ symp q c = 1 then (1 : ℂ) else 0) =
        (if qform c = 0 then (1 : ℂ) else 0) * (if symp p c = 1 then (1 : ℂ) else 0) *
          (if symp q c = 1 then (1 : ℂ) else 0) := by
      by_cases c1 : qform c = 0 <;> by_cases c2 : symp p c = 1 <;>
        by_cases c3 : symp q c = 1 <;> simp [c1, c2, c3]
    rw [hm, h1, h2, h3, symp_add_left]; simp only [eps_add]; ring
  have hC : (((univ.filter fun c : Pt 4 => qform c = 0 ∧ symp p c = 1 ∧ symp q c = 1).card : ℕ) : ℂ) = 32 := by
    rw [Finset.card_filter]; push_cast
    simp only [hind, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_eps_symp hp0, sum_eps_symp hq0, sum_eps_symp hpq0, sum_eps_qform,
      sum_eps_qform_symp hqp, sum_eps_qform_symp hqq, sum_eps_qform_symp hqpq,
      Finset.sum_const, Finset.card_univ, card_pt, nsmul_eq_mul, mul_one]
    norm_num
  have hcard : (univ.filter fun c : Pt 4 => qform c = 0 ∧ symp p c = 1 ∧ symp q c = 1).card = 32 := by
    exact_mod_cast hC
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
  obtain ⟨hqc, hpc, hqc1⟩ := (mem_filter.mp hc).2
  have hc0 : c ≠ 0 := fun h => by rw [h, symp_zero_right] at hpc; exact absurd hpc (by decide)
  exact ⟨c, mem_real.mpr ⟨hc0, hqc⟩, hpc, hqc1⟩

/-- For any `a, b, d ∈ Q⁺(7,2)` with `symp a b = symp a d = 1`, `symp b d = 0`, `b ≠ d`,
there exists `c ∈ Q⁺(7,2)` anticommuting with all three (`12` such points exist). -/
private lemma exists_common_anticomm_real4_triple {a b d : Pt 4}
    (ha : a ∈ realPoints 4) (hb : b ∈ realPoints 4) (hd : d ∈ realPoints 4)
    (hab : symp a b = 1) (had : symp a d = 1) (hbd : symp b d = 0) (hne : b ≠ d) :
    ∃ c ∈ realPoints 4, symp a c = 1 ∧ symp b c = 1 ∧ symp d c = 1 := by
  obtain ⟨ha0, hqa⟩ := mem_real.mp ha
  obtain ⟨hb0, hqb⟩ := mem_real.mp hb
  obtain ⟨hd0, hqd⟩ := mem_real.mp hd
  have hab0 : a + b ≠ 0 := fun h => by
    have := pt_eq_of_add_eq_zero h; rw [this, symp_self] at hab; exact absurd hab (by decide)
  have had0 : a + d ≠ 0 := fun h => by
    have := pt_eq_of_add_eq_zero h; rw [this, symp_self] at had; exact absurd had (by decide)
  have hbd0 : b + d ≠ 0 := fun h => hne (pt_eq_of_add_eq_zero h)
  have habd0 : a + b + d ≠ 0 := fun h => by
    have heq : a = b + d := by
      calc a = a + ((b + d) + (b + d)) := by rw [pt_add_self, add_zero]
        _ = (a + b + d) + (b + d) := by abel
        _ = b + d := by rw [h, zero_add]
    rw [heq, symp_add_left, symp_self, symp_comm d b, hbd, add_zero] at hab
    exact absurd hab (by decide)
  have hqab : qform (a + b) = 1 := by rw [qform_add, hqa, hqb, hab]; decide
  have hqad : qform (a + d) = 1 := by rw [qform_add, hqa, hqd, had]; decide
  have hqbd : qform (b + d) = 0 := by rw [qform_add, hqb, hqd, hbd]; decide
  have hqabd : qform (a + b + d) = 0 := by
    rw [qform_add, hqab, hqd, symp_add_left, had, hbd]; decide
  have hind : ∀ c : Pt 4,
      (if qform c = 0 ∧ symp a c = 1 ∧ symp b c = 1 ∧ symp d c = 1 then (1 : ℂ) else 0) =
      (1 - eps (symp a c) - eps (symp b c) - eps (symp d c) +
        eps (symp (a + b) c) + eps (symp (a + d) c) + eps (symp (b + d) c) -
        eps (symp (a + b + d) c) +
        eps (qform c) - eps (qform c + symp a c) - eps (qform c + symp b c) -
        eps (qform c + symp d c) + eps (qform c + symp (a + b) c) +
        eps (qform c + symp (a + d) c) + eps (qform c + symp (b + d) c) -
        eps (qform c + symp (a + b + d) c)) / 16 := by
    intro c
    have hq : (if qform c = 0 then (1 : ℂ) else 0) = (1 + eps (qform c)) / 2 := indicator_eq _
    have h1 : ∀ x : Pt 4, (if symp x c = 1 then (1 : ℂ) else 0) = (1 - eps (symp x c)) / 2 := fun x => by
      rcases zmod2_cases (symp x c) with h | h <;> simp [h]
    have hm : (if qform c = 0 ∧ symp a c = 1 ∧ symp b c = 1 ∧ symp d c = 1 then (1 : ℂ) else 0) =
        (if qform c = 0 then (1 : ℂ) else 0) * (if symp a c = 1 then (1 : ℂ) else 0) *
          (if symp b c = 1 then (1 : ℂ) else 0) * (if symp d c = 1 then (1 : ℂ) else 0) := by
      by_cases c0 : qform c = 0 <;> by_cases c1 : symp a c = 1 <;>
        by_cases c2 : symp b c = 1 <;> by_cases c3 : symp d c = 1 <;> simp [c0, c1, c2, c3]
    rw [hm, hq, h1 a, h1 b, h1 d]
    simp only [symp_add_left, eps_add]; ring
  have hqsum : ∀ x : Pt 4, ∑ c : Pt 4, eps (qform c + symp x c) = eps (qform x) * (2 : ℂ) ^ 4 := by
    intro x; exact sum_eps_qform_add_symp x
  have hC : (((univ.filter fun c : Pt 4 =>
      qform c = 0 ∧ symp a c = 1 ∧ symp b c = 1 ∧ symp d c = 1).card : ℕ) : ℂ) = 12 := by
    rw [Finset.card_filter]; push_cast
    simp only [hind, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_eps_symp ha0, sum_eps_symp hb0, sum_eps_symp hd0, sum_eps_symp hab0,
      sum_eps_symp had0, sum_eps_symp hbd0, sum_eps_symp habd0, sum_eps_qform,
      hqsum, hqa, hqb, hqd, hqab, hqad, hqbd, hqabd, eps_zero, eps_one,
      Finset.sum_const, Finset.card_univ, card_pt, nsmul_eq_mul, mul_one]
    norm_num
  have hcard : (univ.filter fun c : Pt 4 =>
      qform c = 0 ∧ symp a c = 1 ∧ symp b c = 1 ∧ symp d c = 1).card = 12 := by
    exact_mod_cast hC
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
  obtain ⟨hqc, hac, hbc, hdc⟩ := (mem_filter.mp hc).2
  have hc0 : c ≠ 0 := fun h => by rw [h, symp_zero_right] at hac; exact absurd hac (by decide)
  exact ⟨c, mem_real.mpr ⟨hc0, hqc⟩, hac, hbc, hdc⟩

/-- **Stage 2b (`q5plus_section_ge_21`):** Universally for EVERY anticommuting real pair
`a, b ∈ Q⁺(7,2)` (`symp a b = 1`) and EVERY `±1` assignment `f`, the hyperbolic `Q⁺(5,2)`
section `Q⁺(7,2) ∩ a⊥ ∩ b⊥` has at least `21` violated contexts. -/
theorem q5plus_section_ge_21 {a b : Pt 4} (ha : a ∈ realPoints 4) (hb : b ∈ realPoints 4)
    (hab : symp a b = 1) (f : Pt 4 → ℝ) (hf : ∀ u ∈ q5Section a b, f u = 1 ∨ f u = -1) :
    21 ≤ (violatedLines (q5Section a b) f).card := by
  have h0 : ∀ x y : Pt 4, (0 : Pt 4) ∉ q5Section x y := fun _ _ h => (mem_real.mp (mem_q5Section.mp h).1).1 rfl
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have htr_swap : ∀ (x y : Pt 4), symp x y = 1 → transv (x + y) x = y := by
    intro x y hxy
    have hs : symp (x + y) x = 1 := by simp [symp_add_left, symp_self, symp_comm y x, hxy]
    simp only [transv, hs, h01, ↓reduceIte]
    rw [← add_assoc, pt_add_self, zero_add]
  have hstep : ∀ (x1 y1 r : Pt 4), qform r = 1 →
      ∀ g : Pt 4 → ℝ, (∀ u ∈ q5Section x1 y1, g u = 1 ∨ g u = -1) →
      ∃ g' : Pt 4 → ℝ, (∀ u ∈ q5Section (transv r x1) (transv r y1), g' u = 1 ∨ g' u = -1) ∧
        (violatedLines (q5Section (transv r x1) (transv r y1)) g').card =
          (violatedLines (q5Section x1 y1) g).card := by
    intro x1 y1 r hr g hg
    obtain ⟨g', hg', hc⟩ := transv_violatedLines_eq r (q5Section x1 y1) (h0 x1 y1) g hg
    rw [image_transv_q5Section hr] at hg' hc
    exact ⟨g', hg', hc⟩
  -- Step 1: transport `(a, b)` to `(baseX0, b')` with `b' ∈ realPoints 4` and `symp baseX0 b' = 1`.
  have hto_baseX0 : ∃ b' ∈ realPoints 4, symp baseX0 b' = 1 ∧
      ∃ g : Pt 4 → ℝ, (∀ u ∈ q5Section baseX0 b', g u = 1 ∨ g u = -1) ∧
        (violatedLines (q5Section baseX0 b') g).card = (violatedLines (q5Section a b) f).card := by
    by_cases heq : a = baseX0
    · subst heq; exact ⟨b, hb, hab, f, hf, rfl⟩
    · rcases zmod2_cases (symp a baseX0) with hs | hs
      · obtain ⟨c, hc, hac, hc0⟩ := exists_common_anticomm_real4 ha baseX0_mem heq hs
        have hr1 : qform (a + c) = 1 := by
          rw [qform_add, (mem_real.mp ha).2, (mem_real.mp hc).2, hac]; decide
        have hr2 : qform (c + baseX0) = 1 := by
          rw [qform_add, (mem_real.mp hc).2, (mem_real.mp baseX0_mem).2, symp_comm, hc0]; decide
        obtain ⟨g1, hg1, hc1⟩ := hstep a b (a + c) hr1 f hf
        rw [htr_swap a c hac] at hg1 hc1
        obtain ⟨g2, hg2, hc2⟩ := hstep c (transv (a + c) b) (c + baseX0) hr2 g1 hg1
        rw [htr_swap c baseX0 (by rw [symp_comm]; exact hc0)] at hg2 hc2
        refine ⟨transv (c + baseX0) (transv (a + c) b), ?_, ?_, g2, hg2, hc2.trans hc1⟩
        · rw [mem_real]
          refine ⟨fun h => (mem_real.mp hb).1 (transv_injective (a + c)
            ((transv_injective (c + baseX0) (h.trans (transv_zero _).symm)).trans (transv_zero _).symm)), ?_⟩
          rw [qform_transv_of_qform_one hr2, qform_transv_of_qform_one hr1, (mem_real.mp hb).2]
        · calc symp baseX0 (transv (c + baseX0) (transv (a + c) b))
              = symp (transv (c + baseX0) c) (transv (c + baseX0) (transv (a + c) b)) := by
                  rw [htr_swap c baseX0 (by rw [symp_comm]; exact hc0)]
            _ = symp c (transv (a + c) b) := transv_symp _ _ _
            _ = symp (transv (a + c) a) (transv (a + c) b) := by rw [htr_swap a c hac]
            _ = symp a b := transv_symp _ _ _
            _ = 1 := hab
      · have hr : qform (a + baseX0) = 1 := by
          rw [qform_add, (mem_real.mp ha).2, (mem_real.mp baseX0_mem).2, hs]; decide
        obtain ⟨g1, hg1, hc1⟩ := hstep a b (a + baseX0) hr f hf
        rw [htr_swap a baseX0 hs] at hg1 hc1
        refine ⟨transv (a + baseX0) b, ?_, ?_, g1, hg1, hc1⟩
        · rw [mem_real]
          exact ⟨fun h => (mem_real.mp hb).1 (transv_injective _ (h.trans (transv_zero _).symm)),
            by rw [qform_transv_of_qform_one hr, (mem_real.mp hb).2]⟩
        · calc symp baseX0 (transv (a + baseX0) b)
              = symp (transv (a + baseX0) a) (transv (a + baseX0) b) := by rw [htr_swap a baseX0 hs]
            _ = symp a b := transv_symp _ _ _
            _ = 1 := hab
  -- Step 2: fix `baseX0` and transport `b'` to `baseZ0`.
  obtain ⟨b', hb', hxb', g, hg, hcg⟩ := hto_baseX0
  rw [← hcg]
  have hfix : ∀ (u v : Pt 4), symp baseX0 u = 1 → symp baseX0 v = 1 →
      transv (u + v) baseX0 = baseX0 := by
    intro u v hu hv
    have hs : symp (u + v) baseX0 = 0 := by
      rw [symp_add_left, symp_comm u baseX0, symp_comm v baseX0, hu, hv]; decide
    simp [transv, hs]
  by_cases heq : b' = baseZ0
  · subst heq; exact q5Section_base_ge_21 g hg
  · rcases zmod2_cases (symp b' baseZ0) with hs | hs
    · obtain ⟨c, hc, hxc, hbc, hcz⟩ := exists_common_anticomm_real4_triple
        baseX0_mem hb' baseZ0_mem hxb' symp_baseX0_baseZ0 hs heq
      have hr1 : qform (b' + c) = 1 := by
        rw [qform_add, (mem_real.mp hb').2, (mem_real.mp hc).2, hbc]; decide
      have hr2 : qform (c + baseZ0) = 1 := by
        rw [qform_add, (mem_real.mp hc).2, (mem_real.mp baseZ0_mem).2, symp_comm, hcz]; decide
      obtain ⟨g1, hg1, hc1⟩ := hstep baseX0 b' (b' + c) hr1 g hg
      rw [hfix b' c hxb' hxc, htr_swap b' c hbc] at hg1 hc1
      obtain ⟨g2, hg2, hc2⟩ := hstep baseX0 c (c + baseZ0) hr2 g1 hg1
      rw [hfix c baseZ0 hxc symp_baseX0_baseZ0,
          htr_swap c baseZ0 (by rw [symp_comm]; exact hcz)] at hg2 hc2
      rw [← hc1, ← hc2]
      exact q5Section_base_ge_21 g2 hg2
    · have hr : qform (b' + baseZ0) = 1 := by
        rw [qform_add, (mem_real.mp hb').2, (mem_real.mp baseZ0_mem).2, hs]; decide
      obtain ⟨g1, hg1, hc1⟩ := hstep baseX0 b' (b' + baseZ0) hr g hg
      rw [hfix b' baseZ0 hxb' symp_baseX0_baseZ0, htr_swap b' baseZ0 hs] at hg1 hc1
      rw [← hc1]
      exact q5Section_base_ge_21 g1 hg1

/-! ### Part 4. Universal Exact Single-Point Deletion `d(Q⁺(7,2) \ {p}) ≥ 308` & Octad `= 308` -/

/-- Graph parametrization `ψ : Pt 3 ≃ Q⁺(7,2) \ baseX0⊥`,
    `ψ(x) = ((qform x, x.1), (1, x.2))`, satisfying `symp (ψ x) (ψ y) = qform (x + y)`. -/
private def psi (x : Pt 3) : Pt 4 := (Fin.cons (qform x) x.1, Fin.cons 1 x.2)

/-- Projection of `w : Pt 4` onto qubits `1..3`. -/
private def tail3 (w : Pt 4) : Pt 3 := (fun i => w.1 i.succ, fun i => w.2 i.succ)

private lemma psi_mem_real4 (x : Pt 3) : psi x ∈ realPoints 4 := by
  rw [mem_real]
  refine ⟨?_, ?_⟩
  · intro h; have := congrFun (congrArg Prod.snd h) 0; simp [psi] at this
  · simp only [qform, psi, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
    exact zmod2_add_self _

private lemma symp_baseX0_psi (x : Pt 3) : symp baseX0 (psi x) = 1 := by
  simp [symp_baseX0, psi]

private lemma symp_psi_psi (x y : Pt 3) : symp (psi x) (psi y) = qform (x + y) := by
  simp only [symp, psi, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul, qform_add]
  change qform y + ∑ i : Fin 3, x.2 i * y.1 i + (qform x + ∑ i : Fin 3, y.2 i * x.1 i) =
    qform x + qform y + (∑ i : Fin 3, x.2 i * y.1 i + ∑ i : Fin 3, y.2 i * x.1 i)
  ring

private lemma symp_w_psi (w : Pt 4) (x : Pt 3) :
    symp w (psi x) = w.1 0 + w.2 0 * qform x + symp (tail3 w) x := by
  simp only [symp, psi, tail3, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma psi_tail3_of_c0 {w : Pt 4} (hw : qform w = 0) (hc0 : w.2 0 = 1) :
    psi (tail3 w) = w := by
  have ha0 : w.1 0 = qform (tail3 w) := by
    simp only [qform, dotProduct, Fin.sum_univ_succ] at hw
    rw [hc0, one_mul] at hw
    exact zmod2_eq_of_add_eq_zero hw
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine Fin.cases ?_ (fun j => rfl) i; simp [psi, ha0]
  · refine Fin.cases ?_ (fun j => rfl) i; simp [psi, hc0]

private lemma tail3_add (u v : Pt 4) : tail3 (u + v) = tail3 u + tail3 v := rfl

private lemma qform_tail3_of_c0_zero {w : Pt 4} (hw : qform w = 0) (hc0 : w.2 0 = 0) :
    qform (tail3 w) = 0 := by
  simp only [qform, dotProduct, Fin.sum_univ_succ] at hw
  rw [hc0, zero_mul, zero_add] at hw; exact hw

private lemma symp_tail3_of_c0_zero {u v : Pt 4} (hu : u.2 0 = 0) (hv : v.2 0 = 0) :
    symp (tail3 u) (tail3 v) = symp u v := by
  simp only [symp, tail3, dotProduct, Fin.sum_univ_succ, hu, hv, zero_mul, zero_add]

private lemma tail3_ne_zero_of_erase {w : Pt 4} (hw : w ∈ (realPoints 4).erase baseX0)
    (hc0 : w.2 0 = 0) : tail3 w ≠ 0 := by
  obtain ⟨hne, hwR⟩ := mem_erase.mp hw
  have hw0 : w ≠ 0 := (mem_real.mp hwR).1
  intro htz
  have h1 : ∀ i : Fin 3, w.1 i.succ = 0 := fun i => congrFun (congrArg Prod.fst htz) i
  have h2 : ∀ i : Fin 3, w.2 i.succ = 0 := fun i => congrFun (congrArg Prod.snd htz) i
  rcases zmod2_cases (w.1 0) with ha0 | ha0
  · apply hw0
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      refine Fin.cases ?_ (fun j => ?_) i
    · exact ha0
    · exact h1 j
    · exact hc0
    · exact h2 j
  · apply hne
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      refine Fin.cases ?_ (fun j => ?_) i
    · simp [baseX0, ha0]
    · simp [baseX0, h1 j]
    · simp [baseX0, hc0]
    · simp [baseX0, h2 j]

/-- Key `Pt 3` count: for commuting `u', v' ∈ Q⁺(5,2)` with `u' ≠ v'`,
    `|{z : Pt 3 | symp u' z = 0 ∧ symp v' z = 0 ∧ qform z = 1}| = 4`. -/
private lemma card_pt3_perp_odd {u' v' : Pt 3}
    (hu : u' ∈ realPoints 3) (hv : v' ∈ realPoints 3) (hne : u' ≠ v') (hs : symp u' v' = 0) :
    (univ.filter fun z : Pt 3 => symp u' z = 0 ∧ symp v' z = 0 ∧ qform z = 1).card = 4 := by
  obtain ⟨hu0, hqu⟩ := mem_real.mp hu
  obtain ⟨hv0, hqv⟩ := mem_real.mp hv
  have huv0 : u' + v' ≠ 0 := fun h => hne (pt_eq_of_add_eq_zero h)
  have heq : (univ.filter fun z : Pt 3 => symp u' z = 0 ∧ symp v' z = 0 ∧ qform z = 1) =
      (univ.filter fun z : Pt 3 => qform z = 1 ∧ symp z u' = qform u' ∧ symp z v' = qform v') := by
    ext z; simp only [mem_filter, mem_univ, true_and, hqu, hqv, symp_comm z u', symp_comm z v']
    tauto
  rw [heq]
  have hc := card_odd_covering_flag hu0 hv0 huv0 hs
  norm_num at hc; omega

/-- Irreducible set of anticommuting real pairs `(t₁, t₂)` orthogonal to `w' ∈ Q⁺(5,2)`. -/
irreducible_def octadLout (w' : Pt 3) : Finset (Pt 3 × Pt 3) :=
  (univ : Finset (Pt 3 × Pt 3)).filter fun t =>
    symp w' t.1 = 0 ∧ qform t.1 = 0 ∧ symp w' t.2 = 0 ∧ qform t.2 = 0 ∧ symp t.1 t.2 = 1

private lemma mem_octadLout {w' : Pt 3} {t : Pt 3 × Pt 3} :
    t ∈ octadLout w' ↔
      symp w' t.1 = 0 ∧ qform t.1 = 0 ∧ symp w' t.2 = 0 ∧ qform t.2 = 0 ∧ symp t.1 t.2 = 1 := by
  rw [octadLout_def, mem_filter]; simp

/-- Key `Pt 3` count (`L_out` case): for any `w' ∈ Q⁺(5,2)`,
    the set `T = {t : Pt 3 | symp w' t = 0 ∧ qform t = 0}` has `144` anticommuting ordered pairs. -/
private lemma card_pt3_lout_pairs {w' : Pt 3} (hw : w' ∈ realPoints 3) :
    (octadLout w').card = 144 := by
  obtain ⟨hw0, hqw⟩ := mem_real.mp hw
  let T : Finset (Pt 3) := univ.filter fun t : Pt 3 => qform t = 0 ∧ symp w' t = 0
  have hT : T.card = 20 := by
    have hc := card_qzero_commuting hw0 hqw; norm_num at hc; dsimp [T]; omega
  have h0T : (0 : Pt 3) ∈ T := mem_filter.mpr ⟨mem_univ _, qform_zero, symp_zero_right _⟩
  have hwT : w' ∈ T := mem_filter.mpr ⟨mem_univ _, hqw, symp_self _⟩
  have hrew : (octadLout w').card =
      ∑ t1 ∈ T, (T.filter fun t2 => symp t1 t2 = 1).card := by
    have hset : octadLout w' =
        T.biUnion (fun t1 => (T.filter fun t2 => symp t1 t2 = 1).image (fun t2 => (t1, t2))) := by
      ext ⟨t1, t2⟩
      simp only [mem_octadLout, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, T]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨t1, ⟨h2, h1⟩, t2, ⟨⟨h4, h3⟩, h5⟩, rfl⟩
      · rintro ⟨a, ⟨h2, h1⟩, b, ⟨⟨h4, h3⟩, h5⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨h1, h2, h3, h4, h5⟩
    rw [hset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t1 _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x ha hb
      obtain ⟨_, _, rfl⟩ := mem_image.mp ha
      obtain ⟨_, _, heq⟩ := mem_image.mp hb
      exact hab (Prod.mk.inj heq).1.symm
  rw [hrew]
  have hfiber : ∀ t1 ∈ T, (T.filter fun t2 => symp t1 t2 = 1).card =
      if t1 = 0 ∨ t1 = w' then 0 else 8 := by
    intro t1 ht1
    obtain ⟨hqt1, hswt1⟩ := (mem_filter.mp ht1).2
    by_cases hspec : t1 = 0 ∨ t1 = w'
    · simp only [hspec, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t2 ht2
      rcases hspec with rfl | rfl
      · simp [symp_comm, symp_zero_right]
      · rw [(mem_filter.mp ht2).2.2]; decide
    · simp only [hspec, ↓reduceIte]
      push Not at hspec
      obtain ⟨ht10, ht1w⟩ := hspec
      have ht1R : t1 ∈ realPoints 3 := mem_real.mpr ⟨ht10, hqt1⟩
      have hwt10 : w' + t1 ≠ 0 := fun h => ht1w (pt_eq_of_add_eq_zero h).symm
      have h16 : (univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0).card = 16 := by
        have := card_two_linear hw0 ht10 hwt10 0 0; norm_num at this; omega
      have h4 := card_pt3_perp_odd hw ht1R (Ne.symm ht1w) hswt1
      have hpart1 : (univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0).card =
          (T.filter fun t2 => symp t1 t2 = 0).card +
          (univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0 ∧ qform t2 = 1).card := by
        have hsp := Finset.card_filter_add_card_filter_not
          (s := univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0)
          (fun t2 : Pt 3 => qform t2 = 0)
        have ha : ((univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0).filter
            fun t2 => qform t2 = 0) = T.filter fun t2 => symp t1 t2 = 0 := by
          ext t2; simp only [T, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨c, a⟩, b⟩, fun ⟨⟨c, a⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
        have hb : ((univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0).filter
            fun t2 => ¬qform t2 = 0) =
            univ.filter fun t2 : Pt 3 => symp w' t2 = 0 ∧ symp t1 t2 = 0 ∧ qform t2 = 1 := by
          ext t2; simp only [mem_filter, mem_univ, true_and]
          rcases zmod2_cases (qform t2) with h | h <;> simp [h]
        rw [ha, hb] at hsp; exact hsp.symm
      have h12 : (T.filter fun t2 => symp t1 t2 = 0).card = 12 := by omega
      have hpart2 := Finset.card_filter_add_card_filter_not (s := T) (fun t2 => symp t1 t2 = 0)
      have hnot : (T.filter fun t2 => ¬symp t1 t2 = 0) = T.filter fun t2 => symp t1 t2 = 1 := by
        ext t2; simp only [mem_filter]
        rcases zmod2_cases (symp t1 t2) with h | h <;> simp [h]
      rw [hnot, hT, h12] at hpart2; omega
  rw [Finset.sum_congr rfl hfiber]
  have hsum_ite : ∑ t1 ∈ T, (if t1 = 0 ∨ t1 = w' then 0 else 8) =
      ((T.erase 0).erase w').card * 8 := by
    have hsplit : ∑ t1 ∈ T, (if t1 = 0 ∨ t1 = w' then 0 else 8) =
        ∑ t1 ∈ (T.erase 0).erase w', (if t1 = 0 ∨ t1 = w' then 0 else 8) := by
      refine (Finset.sum_subset (fun x hx => mem_of_mem_erase (mem_of_mem_erase hx)) ?_).symm
      intro x hx hnot
      have hspec : x = 0 ∨ x = w' := by
        by_contra hc; push Not at hc
        exact hnot (mem_erase.mpr ⟨hc.2, mem_erase.mpr ⟨hc.1, hx⟩⟩)
      simp [hspec]
    rw [hsplit]
    have h8 : ∀ t1 ∈ (T.erase 0).erase w', (if t1 = 0 ∨ t1 = w' then 0 else 8) = 8 := by
      intro t1 ht1
      obtain ⟨hneqw, ht1'⟩ := mem_erase.mp ht1
      obtain ⟨hneq0, _⟩ := mem_erase.mp ht1'
      simp [hneq0, hneqw]
    rw [Finset.sum_congr rfl h8, Finset.sum_const, smul_eq_mul]
  rw [hsum_ite, Finset.card_erase_of_mem (mem_erase.mpr ⟨hw0, hwT⟩),
      Finset.card_erase_of_mem h0T, hT]

/-- Irreducible alias for the canonical single-point deletion `Q⁺(7,2) \ {X₀}`. -/
irreducible_def octadBaseT : Finset (Pt 4) := (realPoints 4).erase baseX0

private lemma mem_octadBaseT {u : Pt 4} : u ∈ octadBaseT ↔ u ≠ baseX0 ∧ u ∈ realPoints 4 := by
  rw [octadBaseT_def, mem_erase]

/-- Irreducible index set of `1,792` ordered anticommuting pairs `(x, y)` (`qform (x + y) = 1`) for Family A. -/
irreducible_def octadIA : Finset (Pt 3 × Pt 3) :=
  (univ : Finset (Pt 3 × Pt 3)).filter fun xy => qform (xy.1 + xy.2) = 1

private lemma mem_octadIA {xy : Pt 3 × Pt 3} : xy ∈ octadIA ↔ qform (xy.1 + xy.2) = 1 := by
  rw [octadIA_def, mem_filter]; simp

/-- Irreducible index set of `64` vectors `Pt 3` for Family B (`p₀ = X₀` paired with `ψ(x)`). -/
irreducible_def octadIB : Finset (Pt 3) := univ

private lemma mem_octadIB (x : Pt 3) : x ∈ octadIB := by
  rw [octadIB_def]; exact mem_univ x

/-- Irreducible set of the `28` odd-form vectors `z : Pt 3` (`qform z = 1`). -/
irreducible_def octadQ1 : Finset (Pt 3) := univ.filter fun z : Pt 3 => qform z = 1

private lemma mem_octadQ1 {z : Pt 3} : z ∈ octadQ1 ↔ qform z = 1 := by
  rw [octadQ1_def, mem_filter]; simp

private lemma card_octadIA : octadIA.card = 1792 := by
  have hq1 : octadQ1.card = 28 := by
    rw [octadQ1_def]; have := card_qform_one 3; norm_num at this; omega
  have hIB : octadIB.card = 64 := by
    rw [octadIB_def, Finset.card_univ, card_pt]; norm_num
  have hbij : octadIA.card = (octadIB ×ˢ octadQ1).card := by
    refine Finset.card_bij (fun xy _ => (xy.1, xy.1 + xy.2)) ?_ ?_ ?_
    · intro xy hxy
      exact Finset.mem_product.mpr ⟨mem_octadIB _, mem_octadQ1.mpr (mem_octadIA.mp hxy)⟩
    · intro a _ b _ heq
      have h1 : a.1 = b.1 := (Prod.mk.inj heq).1
      have h2 : a.1 + a.2 = b.1 + b.2 := (Prod.mk.inj heq).2
      refine Prod.ext h1 ?_
      calc a.2 = a.1 + (a.1 + a.2) := by rw [← add_assoc, pt_add_self, zero_add]
        _ = b.1 + (b.1 + b.2) := by rw [h2, h1]
        _ = b.2 := by rw [← add_assoc, pt_add_self, zero_add]
    · intro xz hxz
      have hqz : qform xz.2 = 1 := mem_octadQ1.mp (Finset.mem_product.mp hxz).2
      refine ⟨(xz.1, xz.1 + xz.2), mem_octadIA.mpr ?_, Prod.ext rfl ?_⟩
      · dsimp only; rw [← add_assoc, pt_add_self, zero_add]; exact hqz
      · dsimp only; rw [← add_assoc, pt_add_self, zero_add]
  rw [hbij, Finset.card_product, hIB, hq1]

private lemma octad_hmemA {u v : Pt 4}
    (huR : u ∈ realPoints 4) (hvR : v ∈ realPoints 4) (huvR : u + v ∈ realPoints 4)
    (hs_uv : symp u v = 0) (xy : Pt 3 × Pt 3) :
    (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2)) ↔
      symp u (psi xy.1) = 0 ∧ symp v (psi xy.1) = 0 ∧
      symp u (psi xy.2) = 0 ∧ symp v (psi xy.2) = 0 := by
  simp only [mem_flags, mem_q5Section, huR, hvR, huvR, hs_uv, true_and, and_true]
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, _⟩
    exact ⟨symp_comm (psi xy.1) u ▸ a1, symp_comm (psi xy.1) v ▸ b1,
      symp_comm (psi xy.2) u ▸ a2, symp_comm (psi xy.2) v ▸ b2⟩
  · rintro ⟨a1, b1, a2, b2⟩
    refine ⟨⟨symp_comm u (psi xy.1) ▸ a1, symp_comm u (psi xy.2) ▸ a2⟩,
      ⟨symp_comm v (psi xy.1) ▸ b1, symp_comm v (psi xy.2) ▸ b2⟩,
      by rw [symp_add_right, symp_comm (psi xy.1) u, a1, symp_comm (psi xy.1) v, b1, add_zero],
      by rw [symp_add_right, symp_comm (psi xy.2) u, a2, symp_comm (psi xy.2) v, b2, add_zero]⟩

private lemma octad_hmemB {u v : Pt 4}
    (huR : u ∈ realPoints 4) (hvR : v ∈ realPoints 4) (huvR : u + v ∈ realPoints 4)
    (hs_uv : symp u v = 0) (x : Pt 3) :
    (u, v) ∈ flags (q5Section baseX0 (psi x)) ↔
      u.2 0 = 0 ∧ v.2 0 = 0 ∧ symp u (psi x) = 0 ∧ symp v (psi x) = 0 := by
  simp only [mem_flags, mem_q5Section, huR, hvR, huvR, hs_uv, symp_baseX0, true_and, and_true]
  constructor
  · rintro ⟨⟨u0, a1⟩, ⟨v0, b1⟩, _⟩
    exact ⟨u0, v0, symp_comm (psi x) u ▸ a1, symp_comm (psi x) v ▸ b1⟩
  · rintro ⟨u0, v0, a1, b1⟩
    refine ⟨⟨u0, symp_comm u (psi x) ▸ a1⟩, ⟨v0, symp_comm v (psi x) ▸ b1⟩,
      by show (u + v).2 0 = 0; simp [u0, v0],
      by rw [symp_add_right, symp_comm (psi x) u, a1, symp_comm (psi x) v, b1, add_zero]⟩

open Classical in
private lemma octad_cover_in {u v : Pt 4}
    (huE : u ∈ (realPoints 4).erase baseX0) (hvE : v ∈ (realPoints 4).erase baseX0)
    (huvE : u + v ∈ (realPoints 4).erase baseX0) (hs_uv : symp u v = 0)
    (hu2 : u.2 0 = 0) (hv2 : v.2 0 = 0) :
    (octadIA.filter fun xy => (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2))).card +
      5 * (octadIB.filter fun x => (u, v) ∈ flags (q5Section baseX0 (psi x))).card ≤ 144 := by
  have huR : u ∈ realPoints 4 := mem_of_mem_erase huE
  have hvR : v ∈ realPoints 4 := mem_of_mem_erase hvE
  have huvR : u + v ∈ realPoints 4 := mem_of_mem_erase huvE
  have hmemA := octad_hmemA huR hvR huvR hs_uv
  have hmemB := octad_hmemB huR hvR huvR hs_uv
  let u' := tail3 u
  let v' := tail3 v
  have hu'0 : u' ≠ 0 := tail3_ne_zero_of_erase huE hu2
  have hv'0 : v' ≠ 0 := tail3_ne_zero_of_erase hvE hv2
  have huv'0 : u' + v' ≠ 0 := by
    rw [← tail3_add]
    exact tail3_ne_zero_of_erase huvE (by show (u + v).2 0 = 0; simp [hu2, hv2])
  have hne' : u' ≠ v' := fun h => huv'0 (by rw [h, pt_add_self])
  have hu'R : u' ∈ realPoints 3 := mem_real.mpr ⟨hu'0, qform_tail3_of_c0_zero (mem_real.mp huR).2 hu2⟩
  have hv'R : v' ∈ realPoints 3 := mem_real.mpr ⟨hv'0, qform_tail3_of_c0_zero (mem_real.mp hvR).2 hv2⟩
  have hs' : symp u' v' = 0 := (symp_tail3_of_c0_zero hu2 hv2).trans hs_uv
  have hlin : ∀ x : Pt 3,
      (symp u (psi x) = 0 ∧ symp v (psi x) = 0) ↔
      (symp u' x = u.1 0 ∧ symp v' x = v.1 0) := by
    intro x
    simp only [symp_w_psi, hu2, hv2, zero_mul, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(zmod2_eq_of_add_eq_zero h1).symm, (zmod2_eq_of_add_eq_zero h2).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, zmod2_add_self], by rw [h2, zmod2_add_self]⟩
  have hH : (univ.filter fun x : Pt 3 => symp u' x = u.1 0 ∧ symp v' x = v.1 0).card = 16 := by
    have := card_two_linear hu'0 hv'0 huv'0 (u.1 0) (v.1 0); norm_num at this; omega
  have hcB : (octadIB.filter fun x => (u, v) ∈ flags (q5Section baseX0 (psi x))).card = 16 := by
    have heq : octadIB.filter (fun x => (u, v) ∈ flags (q5Section baseX0 (psi x))) =
        univ.filter fun x : Pt 3 => symp u' x = u.1 0 ∧ symp v' x = v.1 0 := by
      ext x; simp only [mem_filter, mem_octadIB, mem_univ, true_and, hmemB, hu2, hv2, hlin]
    rw [heq, hH]
  have hcA : (octadIA.filter fun xy => (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2))).card = 64 := by
    have hZ : (univ.filter fun z : Pt 3 => symp u' z = 0 ∧ symp v' z = 0 ∧ qform z = 1).card = 4 :=
      card_pt3_perp_odd hu'R hv'R hne' hs'
    have hbij : (octadIA.filter fun xy => (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2))).card =
        ((univ.filter fun x : Pt 3 => symp u' x = u.1 0 ∧ symp v' x = v.1 0) ×ˢ
         (univ.filter fun z : Pt 3 => symp u' z = 0 ∧ symp v' z = 0 ∧ qform z = 1)).card := by
      refine Finset.card_bij (fun xy _ => (xy.1, xy.1 + xy.2)) ?_ ?_ ?_
      · intro xy hxy
        obtain ⟨hxyA, hflag⟩ := mem_filter.mp hxy
        have hq1 : qform (xy.1 + xy.2) = 1 := mem_octadIA.mp hxyA
        obtain ⟨a1, b1, a2, b2⟩ := (hmemA xy).mp hflag
        obtain ⟨su1, sv1⟩ := (hlin xy.1).mp ⟨a1, b1⟩
        obtain ⟨su2, sv2⟩ := (hlin xy.2).mp ⟨a2, b2⟩
        simp only [Finset.mem_product, mem_filter, mem_univ, true_and]
        exact ⟨⟨su1, sv1⟩, by rw [symp_add_right, su1, su2, zmod2_add_self],
          by rw [symp_add_right, sv1, sv2, zmod2_add_self], hq1⟩
      · intro a _ b _ heq
        have h1 : a.1 = b.1 := (Prod.mk.inj heq).1
        have h2 : a.1 + a.2 = b.1 + b.2 := (Prod.mk.inj heq).2
        refine Prod.ext h1 ?_
        calc a.2 = a.1 + (a.1 + a.2) := by rw [← add_assoc, pt_add_self, zero_add]
          _ = b.1 + (b.1 + b.2) := by rw [h2, h1]
          _ = b.2 := by rw [← add_assoc, pt_add_self, zero_add]
      · intro xz hxz
        simp only [Finset.mem_product, mem_filter, mem_univ, true_and] at hxz
        obtain ⟨⟨su1, sv1⟩, suz, svz, hqz⟩ := hxz
        refine ⟨(xz.1, xz.1 + xz.2), mem_filter.mpr ⟨mem_octadIA.mpr ?_, ?_⟩, Prod.ext rfl ?_⟩
        · dsimp only; rw [← add_assoc, pt_add_self, zero_add]; exact hqz
        · rw [hmemA]
          have h1 := (hlin xz.1).mpr ⟨su1, sv1⟩
          have h2 := (hlin (xz.1 + xz.2)).mpr ⟨by rw [symp_add_right, su1, suz, add_zero],
            by rw [symp_add_right, sv1, svz, add_zero]⟩
          exact ⟨h1.1, h1.2, h2.1, h2.2⟩
        · dsimp only; rw [← add_assoc, pt_add_self, zero_add]
    rw [hbij, Finset.card_product, hH, hZ]
  omega

open Classical in
private lemma octad_cover_out {u v w r : Pt 4}
    (huR : u ∈ realPoints 4) (hvR : v ∈ realPoints 4) (huvR : u + v ∈ realPoints 4)
    (hs_uv : symp u v = 0)
    (hwE : w ∈ (realPoints 4).erase baseX0) (hrR : r ∈ realPoints 4)
    (hw2 : w.2 0 = 0) (hr2 : r.2 0 = 1) (hswr : symp w r = 0)
    (hbad : u.2 0 = 1 ∨ v.2 0 = 1)
    (hiff : ∀ x : Pt 3, (symp u (psi x) = 0 ∧ symp v (psi x) = 0) ↔
      (symp w (psi x) = 0 ∧ symp r (psi x) = 0)) :
    (octadIA.filter fun xy => (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2))).card +
      5 * (octadIB.filter fun x => (u, v) ∈ flags (q5Section baseX0 (psi x))).card ≤ 144 := by
  have hmemA := octad_hmemA huR hvR huvR hs_uv
  have hmemB := octad_hmemB huR hvR huvR hs_uv
  have hcB : (octadIB.filter fun x => (u, v) ∈ flags (q5Section baseX0 (psi x))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; rw [hmemB]; rintro ⟨h1, h2, _, _⟩
    rcases hbad with hb | hb
    · rw [hb] at h1; exact absurd h1 (by decide)
    · rw [hb] at h2; exact absurd h2 (by decide)
  have hwR : w ∈ realPoints 4 := mem_of_mem_erase hwE
  have hw'R : tail3 w ∈ realPoints 3 := mem_real.mpr
    ⟨tail3_ne_zero_of_erase hwE hw2, qform_tail3_of_c0_zero (mem_real.mp hwR).2 hw2⟩
  have hr_psi : psi (tail3 r) = r := psi_tail3_of_c0 (mem_real.mp hrR).2 hr2
  have hshift : ∀ t : Pt 3,
      (symp w (psi (tail3 r + t)) = 0 ∧ symp r (psi (tail3 r + t)) = 0) ↔
      (symp (tail3 w) t = 0 ∧ qform t = 0) := by
    intro t
    have hw_r : w.1 0 + symp (tail3 w) (tail3 r) = 0 := by
      have := symp_w_psi w (tail3 r)
      rw [hr_psi, hw2, zero_mul, add_zero] at this
      rw [← this, hswr]
    have h1 : symp w (psi (tail3 r + t)) = symp (tail3 w) t := by
      rw [symp_w_psi, hw2, zero_mul, add_zero, symp_add_right, ← add_assoc, hw_r, zero_add]
    have h2 : symp r (psi (tail3 r + t)) = qform t := by
      nth_rewrite 1 [← hr_psi]
      rw [symp_psi_psi, ← add_assoc, pt_add_self, zero_add]
    rw [h1, h2]
  have hcA : (octadIA.filter fun xy => (u, v) ∈ flags (q5Section (psi xy.1) (psi xy.2))).card = 144 := by
    rw [← card_pt3_lout_pairs hw'R]
    refine Finset.card_bij (fun xy _ => (tail3 r + xy.1, tail3 r + xy.2)) ?_ ?_ ?_
    · intro xy hxy
      obtain ⟨hxyA, hflag⟩ := mem_filter.mp hxy
      have hq1 : qform (xy.1 + xy.2) = 1 := mem_octadIA.mp hxyA
      obtain ⟨a1, b1, a2, b2⟩ := (hmemA xy).mp hflag
      have h1 : symp (tail3 w) (tail3 r + xy.1) = 0 ∧ qform (tail3 r + xy.1) = 0 := by
        rw [← hshift, ← add_assoc, pt_add_self, zero_add]; exact (hiff xy.1).mp ⟨a1, b1⟩
      have h2 : symp (tail3 w) (tail3 r + xy.2) = 0 ∧ qform (tail3 r + xy.2) = 0 := by
        rw [← hshift, ← add_assoc, pt_add_self, zero_add]; exact (hiff xy.2).mp ⟨a2, b2⟩
      have hsym : symp (tail3 r + xy.1) (tail3 r + xy.2) = 1 := by
        have hsum : (tail3 r + xy.1) + (tail3 r + xy.2) = xy.1 + xy.2 := by
          calc (tail3 r + xy.1) + (tail3 r + xy.2)
              = (tail3 r + tail3 r) + (xy.1 + xy.2) := by abel
            _ = xy.1 + xy.2 := by rw [pt_add_self, zero_add]
        have hqa := qform_add (tail3 r + xy.1) (tail3 r + xy.2)
        rw [hsum, hq1, h1.2, h2.2, zero_add, zero_add] at hqa; exact hqa.symm
      exact mem_octadLout.mpr ⟨h1.1, h1.2, h2.1, h2.2, hsym⟩
    · intro a _ b _ heq
      have h1 : tail3 r + a.1 = tail3 r + b.1 := (Prod.mk.inj heq).1
      have h2 : tail3 r + a.2 = tail3 r + b.2 := (Prod.mk.inj heq).2
      refine Prod.ext ?_ ?_
      · calc a.1 = tail3 r + (tail3 r + a.1) := by rw [← add_assoc, pt_add_self, zero_add]
          _ = tail3 r + (tail3 r + b.1) := by rw [h1]
          _ = b.1 := by rw [← add_assoc, pt_add_self, zero_add]
      · calc a.2 = tail3 r + (tail3 r + a.2) := by rw [← add_assoc, pt_add_self, zero_add]
          _ = tail3 r + (tail3 r + b.2) := by rw [h2]
          _ = b.2 := by rw [← add_assoc, pt_add_self, zero_add]
    · intro t ht
      obtain ⟨s1, q1, s2, q2, hs12⟩ := mem_octadLout.mp ht
      have hq1 : qform ((tail3 r + t.1) + (tail3 r + t.2)) = 1 := by
        have hsum : (tail3 r + t.1) + (tail3 r + t.2) = t.1 + t.2 := by
          calc (tail3 r + t.1) + (tail3 r + t.2)
              = (tail3 r + tail3 r) + (t.1 + t.2) := by abel
            _ = t.1 + t.2 := by rw [pt_add_self, zero_add]
        rw [hsum, qform_add, q1, q2, hs12]; decide
      have h1 := (hiff (tail3 r + t.1)).mpr ((hshift t.1).mpr ⟨s1, q1⟩)
      have h2 := (hiff (tail3 r + t.2)).mpr ((hshift t.2).mpr ⟨s2, q2⟩)
      refine ⟨(tail3 r + t.1, tail3 r + t.2),
        mem_filter.mpr ⟨mem_octadIA.mpr hq1, (hmemA _).mpr ⟨h1.1, h1.2, h2.1, h2.2⟩⟩,
        Prod.ext ?_ ?_⟩
      · dsimp only; rw [← add_assoc, pt_add_self, zero_add]
      · dsimp only; rw [← add_assoc, pt_add_self, zero_add]
  omega

open Classical in
/-- **Stage 3a (`single_point_deletion_baseX0_ge_308`):** Exact lower bound `308` at `p₀ = baseX0`. -/
private theorem single_point_deletion_baseX0_ge_308 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ (realPoints 4).erase baseX0, f u = 1 ∨ f u = -1) :
    308 ≤ (violatedLines ((realPoints 4).erase baseX0) f).card := by
  rw [← octadBaseT_def]
  have hfT : ∀ u ∈ octadBaseT, f u = 1 ∨ f u = -1 := by
    intro u hu; exact hf u (octadBaseT_def ▸ hu)
  have hT0 : (0 : Pt 4) ∉ octadBaseT := fun h => (mem_real.mp (mem_octadBaseT.mp h).2).1 rfl
  let SA : Pt 3 × Pt 3 → Finset (Pt 4) := fun xy => q5Section (psi xy.1) (psi xy.2)
  let SB : Pt 3 → Finset (Pt 4) := fun x => q5Section baseX0 (psi x)
  have hIA : octadIA.card = 1792 := card_octadIA
  have hIB : octadIB.card = 64 := by
    rw [octadIB_def, Finset.card_univ, card_pt]; norm_num
  have hsubA : ∀ xy ∈ octadIA, SA xy ⊆ octadBaseT := by
    intro xy _ u hu
    obtain ⟨huR, hsu, _⟩ := mem_q5Section.mp hu
    exact mem_octadBaseT.mpr ⟨fun h => by rw [h, symp_comm, symp_baseX0_psi] at hsu; exact absurd hsu (by decide), huR⟩
  have hsubB : ∀ x ∈ octadIB, SB x ⊆ octadBaseT := by
    intro x _ u hu
    obtain ⟨huR, _, hsu⟩ := mem_q5Section.mp hu
    exact mem_octadBaseT.mpr ⟨fun h => by rw [h, symp_comm, symp_baseX0_psi] at hsu; exact absurd hsu (by decide), huR⟩
  have hcov : ∀ p ∈ flags octadBaseT,
      (octadIA.filter fun xy => p ∈ flags (SA xy)).card +
        5 * (octadIB.filter fun x => p ∈ flags (SB x)).card ≤ 144 := by
    intro ⟨u, v⟩ hp
    obtain ⟨huT, hvT, huvT, hs_uv⟩ := mem_flags.mp hp
    have huE : u ∈ (realPoints 4).erase baseX0 := octadBaseT_def ▸ huT
    have hvE : v ∈ (realPoints 4).erase baseX0 := octadBaseT_def ▸ hvT
    have huvE : u + v ∈ (realPoints 4).erase baseX0 := octadBaseT_def ▸ huvT
    have huR : u ∈ realPoints 4 := (mem_octadBaseT.mp huT).2
    have hvR : v ∈ realPoints 4 := (mem_octadBaseT.mp hvT).2
    have huvR : u + v ∈ realPoints 4 := (mem_octadBaseT.mp huvT).2
    rcases zmod2_cases (u.2 0) with hu2 | hu2 <;> rcases zmod2_cases (v.2 0) with hv2 | hv2
    · exact octad_cover_in huE hvE huvE hs_uv hu2 hv2
    · exact octad_cover_out huR hvR huvR hs_uv huE hvR hu2 hv2 hs_uv (Or.inr hv2) (fun _ => Iff.rfl)
    · exact octad_cover_out huR hvR huvR hs_uv hvE huR hv2 hu2 (symp_comm u v ▸ hs_uv) (Or.inl hu2) (fun _ => and_comm)
    · exact octad_cover_out huR hvR huvR hs_uv huvE huR (by show u.2 0 + v.2 0 = 0; rw [hu2, hv2]; decide) hu2
        (by rw [symp_add_left, symp_self, symp_comm v u, hs_uv, zero_add]) (Or.inl hu2)
        (fun x => by
          rw [symp_add_left]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2, add_zero], h1⟩
          · rintro ⟨h1, h2⟩; rw [h2, zero_add] at h1; exact ⟨h2, h1⟩)
  have hsum := weighted_cover_le octadBaseT hT0 octadIA SA hsubA octadIB SB hsubB 5 144 hcov f
  have hlowA : octadIA.card * 21 ≤ ∑ xy ∈ octadIA, (violatedLines (SA xy) f).card := by
    calc octadIA.card * 21 = ∑ _xy ∈ octadIA, 21 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ xy ∈ octadIA, (violatedLines (SA xy) f).card := by
        refine Finset.sum_le_sum fun xy hxy => ?_
        exact q5plus_section_ge_21 (psi_mem_real4 xy.1) (psi_mem_real4 xy.2)
          (by rw [symp_psi_psi]; exact mem_octadIA.mp hxy) f (fun u hu => hfT u (hsubA xy hxy hu))
  have hlowB : octadIB.card * 21 ≤ ∑ x ∈ octadIB, (violatedLines (SB x) f).card := by
    calc octadIB.card * 21 = ∑ _x ∈ octadIB, 21 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ octadIB, (violatedLines (SB x) f).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact q5plus_section_ge_21 baseX0_mem (psi_mem_real4 x) (symp_baseX0_psi x) f
          (fun u hu => hfT u (hsubB x hx hu))
  rw [hIA] at hlowA
  rw [hIB] at hlowB
  omega

/-- **Universal Exact Single-Point Deletion Lower Bound (`d(Q⁺(7,2) \ {p}) ≥ 308`):**
For EVERY observable `p ∈ Q⁺(7,2)` (all `135` points simultaneously) and EVERY `±1` assignment `f`,
at least `308` of the `1,540` contexts of `Q⁺(7,2) \ {p}` are violated, closing the `[303, 308]`
bracket to an exact equality! -/
theorem single_point_deletion_ge_308 {p : Pt 4} (hp : p ∈ realPoints 4)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ (realPoints 4).erase p, f u = 1 ∨ f u = -1) :
    308 ≤ (violatedLines ((realPoints 4).erase p) f).card := by
  have h0 : ∀ q : Pt 4, (0 : Pt 4) ∉ (realPoints 4).erase q := fun q h =>
    (mem_real.mp (mem_of_mem_erase h)).1 rfl
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have himg : ∀ (r q : Pt 4), qform r = 1 →
      ((realPoints 4).erase q).image (transv r) = (realPoints 4).erase (transv r q) := by
    intro r q hr; ext x
    simp only [mem_image, mem_erase, mem_real]
    constructor
    · rintro ⟨u, ⟨huq, hu0, hqu⟩, rfl⟩
      exact ⟨fun h => huq (transv_injective r h),
        fun h => hu0 (transv_injective r (h.trans (transv_zero r).symm)),
        by rw [qform_transv_of_qform_one hr, hqu]⟩
    · rintro ⟨hxq, hx0, hqx⟩
      refine ⟨transv r x, ⟨fun h => hxq (by rw [← transv_involutive r x, h]),
        fun h => hx0 (by rw [← transv_involutive r x, h, transv_zero]),
        by rw [qform_transv_of_qform_one hr, hqx]⟩, transv_involutive r x⟩
  have hstep : ∀ (a b : Pt 4), a ∈ realPoints 4 → b ∈ realPoints 4 → symp a b = 1 →
      ∀ g : Pt 4 → ℝ, (∀ u ∈ (realPoints 4).erase a, g u = 1 ∨ g u = -1) →
      ∃ g' : Pt 4 → ℝ, (∀ u ∈ (realPoints 4).erase b, g' u = 1 ∨ g' u = -1) ∧
        (violatedLines ((realPoints 4).erase b) g').card =
          (violatedLines ((realPoints 4).erase a) g).card := by
    intro a b ha hb hab g hg
    have hr : qform (a + b) = 1 := by
      rw [qform_add, (mem_real.mp ha).2, (mem_real.mp hb).2, hab]; decide
    have htr : transv (a + b) a = b := by
      have hs : symp (a + b) a = 1 := by simp [symp_add_left, symp_self, symp_comm b a, hab]
      simp only [transv, hs, h01, ↓reduceIte]
      rw [← add_assoc, pt_add_self, zero_add]
    obtain ⟨g', hg', hc⟩ := transv_violatedLines_eq (a + b) ((realPoints 4).erase a) (h0 a) g hg
    rw [himg (a + b) a hr, htr] at hg' hc
    exact ⟨g', hg', hc⟩
  by_cases heq : p = baseX0
  · subst heq; exact single_point_deletion_baseX0_ge_308 f hf
  · rcases zmod2_cases (symp p baseX0) with hs | hs
    · obtain ⟨c, hc, hpc, hc0⟩ := exists_common_anticomm_real4 hp baseX0_mem heq hs
      obtain ⟨g1, hg1, hc1⟩ := hstep p c hp hc hpc f hf
      obtain ⟨g2, hg2, hc2⟩ := hstep c baseX0 hc baseX0_mem (by rw [symp_comm]; exact hc0) g1 hg1
      rw [← hc1, ← hc2]
      exact single_point_deletion_baseX0_ge_308 g2 hg2
    · obtain ⟨g1, hg1, hc1⟩ := hstep p baseX0 hp baseX0_mem hs f hf
      rw [← hc1]
      exact single_point_deletion_baseX0_ge_308 g1 hg1

/-- **Universal Off-Quadric Octad Exact Lower Bound (`d(⋃_{i=1}^8 W_i(5,2)) ≥ 308`):**
For EVERY octad `O` of `8` pairwise-anticommuting off-quadric poles and EVERY `±1` assignment `f`,
at least `308` of the `1,540` contexts of `⋃_{i=1}^8 W_i(5,2) = Q⁺(7,2) \ {O.center}` are violated. -/
theorem octad_troilies_ge_308 (O : OffQuadricOctad) (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ (realPoints 4).erase O.center, f u = 1 ∨ f u = -1) :
    308 ≤ (violatedLines ((realPoints 4).erase O.center) f).card :=
  single_point_deletion_ge_308 O.center_mem_realPoints f hf

/-- **Theorem 26(a) Closed — Exact Contextuality Degree `d(⋃_{i=1}^8 W_i(5,2)) = 308`:**
On Metod Saniga's octad of 8 quadratic `W(5,2)` troilies (`= Q⁺(7,2) \ {YZYZ}`, `134` observables,
`1,540` contexts), EVERY `±1` assignment violates at least `308` contexts, and the certified
`octadOptNeg` witness attains `308` with equality. -/
theorem octad_troilies_exact_308 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ (realPoints 4).erase metodOctad.center, f u = 1 ∨ f u = -1) →
      308 ≤ (violatedLines ((realPoints 4).erase metodOctad.center) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines ((realPoints 4).erase metodOctad.center) f).card = 308) :=
  ⟨octad_troilies_ge_308 metodOctad, octad_troilies_bounds_303_308.2⟩

end HoggarBound.OctadExact308
