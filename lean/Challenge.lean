/-
Pauli Contextuality Lab — Unified Isolated Challenge Specification (`lake comparator`).

Contains ONLY the target statements of 37 headline theorems spanning ALL THREE research tracks:
  - Track 1 (`HoggarBound`): spectral floor, Kramers floor, saturation squareness, infinite
    pure-CCZ family `|Psi_{3m}>`, exact C3 binary optima (368 vs 344), Jonah's Conjecture E
    (all 9 vertex cases, all N ≥ 4), unconditional N=4..5 bounds (1455, 6444), Theorems 23–26
    (triality residuals of `Q⁺(7,2)`, `W(15,2)` `PG(7,2)`-rigidity no-go `166,115,415`, universal
    `[DHOP]` fiber-flip two-character law, augmented quasi-quadric `S_B^+` bracket `[121, 127]`,
    octad of 8 quadratic `W(5,2)` troilies `[303, 308]`, and union of 9 ovoid-indexed quadrics
    `ℒ_{9Q}(O)` `[1123, 1358]`), and perturbed-bound refutations.
  - Track 2 (`ContextualityTensor`): exact degrees `(7^k - 5^k)/2` and `(6^k - 4^k)/2`
    for k disjoint Peres-Mermin squares and Mermin pentagrams (Muller & Saniga Sec. 6),
    actual vertex-union model, general heterogeneous/seed theory, arbitrary-k Pauli realizations,
    and k-independent readout-noise thresholds.
  - Track 3 (`Evidence`): sharp setting-bias bound on the Peres-Mermin square and finite
    adaptive-tree wealth supermartingale hitting bound.

NOTE: Every `sorry` here is intentional — `Challenge.lean` is the specification stub checked
against sorry-free `Solution.lean` by `lake comparator --config comparator.json --paranoid`.
-/
import HoggarBound.Bound
import HoggarBound.Counting
import HoggarBound.IndependentContexts
import HoggarBound.Quadric
import HoggarBound.C3Geometry
import HoggarBound.ConjectureECore
import HoggarBound.ConjectureEExtras
import HoggarBound.TrialityResiduals
import HoggarBound.PGRigidity
import HoggarBound.DesarguesQuasiQuadric
import HoggarBound.OctadOvoidQuadrics
import HoggarBound.OctadExact308
import HoggarBound.OvoidSplits960
import HoggarBound.NonadElliptic252
import HoggarBound.QuasiQuadricExact
import HoggarBound.Q7MinusKernelCerts
import ContextualityTensor
import ContextualityTensor.ActualModel
import ContextualityTensor.GeneralTheory
import Evidence.Square
import Evidence.Sequential

open Finset Matrix Filter Topology

namespace PauliContextualityLab.ComparatorTarget

/-! ### Track 1: Spectral Bounds, Saturating States & Jonah's Conjecture E -/

/-- Target 1 (Track 1, Thm 1): Universal spectral floor for arbitrary N-qubit Pauli subsets. -/
theorem target_spectral_floor {N : ℕ} (hN : 1 ≤ N) (S : Finset (HoggarBound.Pt N))
    (h0 : (0 : HoggarBound.Pt N) ∉ S) (f : HoggarBound.Pt N → ℝ)
    (hf : ∀ u ∈ S, f u = 1 ∨ f u = -1) :
    ((2 : ℝ) ^ N - 1) * HoggarBound.beta6 S f ≤
      ((2 : ℝ) ^ N - 2) * S.card * Real.sqrt (((2 : ℝ) ^ N - 1) * S.card) := by
  sorry

/-- Target 2 (Track 1, Thm 2): Quaternionic / Kramers spectral floor for N ≥ 2. -/
theorem target_kramers_floor {N : ℕ} (hN : 2 ≤ N) (w : HoggarBound.Pt N)
    (hw : HoggarBound.qform w = 1) (S : Finset (HoggarBound.Pt N))
    (h0 : (0 : HoggarBound.Pt N) ∉ S)
    (hS : ∀ u ∈ S, HoggarBound.qform u + HoggarBound.symp w u = 0)
    (f : HoggarBound.Pt N → ℝ) (hf : ∀ u ∈ S, f u = 1 ∨ f u = -1) :
    ((2 : ℝ) ^ (N - 1) - 1) * HoggarBound.beta6 S f ≤
      ((2 : ℝ) ^ (N - 1) - 2) * S.card * Real.sqrt (((2 : ℝ) ^ (N - 1) - 1) * S.card) := by
  sorry

/-- Target 3 (Track 1, Thm 4): Saturation forces `(2^N - 1) * |S|` to be a perfect square. -/
theorem target_saturation_mul_isSquare {N : ℕ} (hN : 2 ≤ N) (S : Finset (HoggarBound.Pt N))
    (hne : S.Nonempty) (f : HoggarBound.Pt N → ℝ) (hf : ∀ u ∈ S, f u = 1 ∨ f u = -1)
    (hsat : ((2 : ℝ) ^ N - 1) * HoggarBound.beta6 S f =
      ((2 : ℝ) ^ N - 2) * S.card * Real.sqrt (((2 : ℝ) ^ N - 1) * S.card)) :
    ∃ k : ℕ, (2 ^ N - 1) * S.card = k ^ 2 := by
  sorry

/-- Target 4 (Track 1, Thm 13b): Infinite non-closed contextual floor-saturating family `|Psi_{3m}>`. -/
theorem target_infinite_nonclosed_saturated_family (m : ℕ) (hm : 1 ≤ m) :
    let q := 2 ^ m
    ∃ S : Finset (HoggarBound.Pt (3 * m)),
      (0 : HoggarBound.Pt (3 * m)) ∉ S ∧
      S.card = (q ^ 3 - 1) * q ^ 2 ∧
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ HoggarBound.symp u v = 0 ∧ u + v ∉ S) ∧
      6 * (HoggarBound.contexts S).card = (q ^ 3 - 1) * q ^ 4 * (q ^ 2 + q - 3) ∧
      (∀ f : HoggarBound.Pt (3 * m) → ℝ, (∀ u ∈ S, f u = 1 ∨ f u = -1) →
        (q ^ 3 - 1) * q ^ 3 * (q - 1) * (q - 2) ≤ 12 * (HoggarBound.violatedLines S f).card) ∧
      (∃ f : HoggarBound.Pt (3 * m) → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        12 * (HoggarBound.violatedLines S f).card = (q ^ 3 - 1) * q ^ 3 * (q - 1) * (q - 2)) := by
  sorry

/-- Target 5 (Track 1, Thm 16''): Exact four-qubit C3 global binary completion optima (368 vs 344). -/
theorem target_c3_exact_binary_optima :
    (∀ y : Fin 64 → ℝ, (∀ i, y i = 1 ∨ y i = -1) →
      368 ≤ HoggarBound.ConjectureE.c3ViolatedOutsideContexts HoggarBound.C3.signA y) ∧
    (∃ y₀ : Fin 64 → ℝ, (∀ i, y₀ i = 1 ∨ y₀ i = -1) ∧
      HoggarBound.ConjectureE.c3ViolatedOutsideContexts HoggarBound.C3.signA y₀ = 368) ∧
    (∀ y : Fin 64 → ℝ, (∀ i, y i = 1 ∨ y i = -1) →
      344 ≤ HoggarBound.ConjectureE.c3ViolatedOutsideContexts HoggarBound.C3.signB y) ∧
    (∃ y₁ : Fin 64 → ℝ, (∀ i, y₁ i = 1 ∨ y₁ i = -1) ∧
      HoggarBound.ConjectureE.c3ViolatedOutsideContexts HoggarBound.C3.signB y₁ = 344) := by
  sorry

/-- Target 6 (Track 1, Thm 19): Jonah's Conjecture E across all nine vertex cases for all `N ≥ 4`. -/
theorem target_jonah_conjecture_e_all_nine_cases {N : ℕ} (hN : 4 ≤ N) :
    let fails (X : Finset (HoggarBound.Pt N)) (d : HoggarBound.Pt N) : Prop :=
      ∃ σ τ : HoggarBound.Pt N → ℝ, (∀ s, σ s = 1 ∨ σ s = -1) ∧ (∀ s, τ s = 1 ∨ τ s = -1) ∧
        (HoggarBound.opA (HoggarBound.ConjectureE.sectionOf X d) σ).charpoly =
          (HoggarBound.opA (HoggarBound.ConjectureE.sectionOf X d) τ).charpoly ∧
        (HoggarBound.ConjectureE.completionMat X d σ).charpoly ≠
          (HoggarBound.ConjectureE.completionMat X d τ).charpoly
    fails (HoggarBound.allPoints N) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.quadric N 0) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.quadric N (HoggarBound.ConjectureE.ptY ⟨1, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.allPoints N) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨1, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.ConjectureE.quadric N 0) (HoggarBound.ConjectureE.ptY ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨1, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.ConjectureE.quadric N 0) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨1, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.ConjectureE.quadric N 0) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptY ⟨1, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.ConjectureE.quadric N (HoggarBound.ConjectureE.ptY ⟨2, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨1, by omega⟩) ∧
    fails (HoggarBound.ConjectureE.perpSet (HoggarBound.ConjectureE.quadric N (HoggarBound.ConjectureE.ptY ⟨2, by omega⟩)) (HoggarBound.ConjectureE.ptZ ⟨0, by omega⟩)) (HoggarBound.ConjectureE.ptY ⟨1, by omega⟩) := by
  sorry

/-- Target 7 (Track 1): Unconditional Kramers-lifted lower bound `d(W(7,2)) ≥ 1455`. -/
theorem target_w72_ge_1455 (f : HoggarBound.Pt 4 → ℝ)
    (hf : ∀ u ∈ HoggarBound.allPoints 4, f u = 1 ∨ f u = -1) :
    1455 ≤ (HoggarBound.violatedLines (HoggarBound.allPoints 4) f).card := by
  sorry

/-- Target 8 (Track 1): Unconditional Kramers-lifted lower bound `d(Q⁺(9,2)) ≥ 6444`. -/
theorem target_q9plus_ge_6444 (f : HoggarBound.Pt 5 → ℝ)
    (hf : ∀ u ∈ HoggarBound.realPoints 5, f u = 1 ∨ f u = -1) :
    6444 ≤ (HoggarBound.violatedLines (HoggarBound.realPoints 5) f).card := by
  sorry

/-! ### Track 2: Exact Contextuality Degrees for Disjoint Mermin Configurations -/

/-- Target 9 (Track 2): Exact contextuality degree `(7^k - 5^k)/2` for `k` disjoint Peres-Mermin squares. -/
theorem target_disjoint_square_degree (k : ℕ) :
    (∃ a : Fin k → Fin 9 → Bool,
      ContextualityTensor.violations (fun i => ContextualityTensor.squareResponse (a i)) =
        (7 ^ k - 5 ^ k) / 2) ∧
    (∀ a : Fin k → Fin 9 → Bool,
      (7 ^ k - 5 ^ k) / 2 ≤
        ContextualityTensor.violations (fun i => ContextualityTensor.squareResponse (a i))) := by
  sorry

/-- Target 10 (Track 2): Exact contextuality degree `(6^k - 4^k)/2` for `k` disjoint Mermin pentagrams. -/
theorem target_disjoint_pentagram_degree (k : ℕ) :
    (∃ a : Fin k → Fin 10 → Bool,
      ContextualityTensor.violations (fun i => ContextualityTensor.pentagramResponse (a i)) =
        (6 ^ k - 4 ^ k) / 2) ∧
    (∀ a : Fin k → Fin 10 → Bool,
      (6 ^ k - 4 ^ k) / 2 ≤
        ContextualityTensor.violations (fun i => ContextualityTensor.pentagramResponse (a i))) := by
  sorry

/-! ### Track 3: Sequential Contextuality Evidence & Setting-Bias Bounds -/

/-- Target 11 (Track 3): Sharp minimum failure probability on the Peres-Mermin square equals `min_c p(c)`. -/
theorem target_peres_mermin_sharp_minimum (p : Fin 6 → ℝ) (c : Fin 6)
    (hp : ∀ d, 0 ≤ p d) (hc : ∀ d, p c ≤ p d) :
    (∃ a : Evidence.Assignment, Evidence.failureProbability p a = p c) ∧
    (∀ a : Evidence.Assignment, p c ≤ Evidence.failureProbability p a) := by
  sorry

/-- Target 12 (Track 3): Finite adaptive-tree supermartingale hitting-probability bound `≤ z / T`. -/
theorem target_sequential_hitting_bound (tree : Evidence.BetTree) (h : tree.Valid)
    (z T : ℝ) (hz : 0 ≤ z) (hT : 0 < T) :
    tree.hitProbability z T ≤ z / T := by
  sorry

/-! ### Track 2 Actual-Context Model & Minimum-Defined Asymptotics (Closing `ERRATA.md` #4) -/

/-- Target 13 (Track 2): Exact contextuality degree `(7^k - 5^k)/2` on the actual vertex-subset model. -/
theorem target_global_actual_square_minimum (k : ℕ) :
    (∃ a : (Σ _i : Fin k, Fin 9) → Bool,
      ContextualityTensor.actualViolations ContextualityTensor.squareContext (fun c => c == 5) a =
        (7 ^ k - 5 ^ k) / 2) ∧
    (∀ a : (Σ _i : Fin k, Fin 9) → Bool,
      (7 ^ k - 5 ^ k) / 2 ≤
        ContextualityTensor.actualViolations ContextualityTensor.squareContext (fun c => c == 5) a) := by
  sorry

/-- Target 14 (Track 2): Exact contextuality degree `(6^k - 4^k)/2` on the actual vertex-subset model. -/
theorem target_global_actual_pentagram_minimum (k : ℕ) :
    (∃ a : (Σ _i : Fin k, Fin 10) → Bool,
      ContextualityTensor.actualViolations ContextualityTensor.pentagramContext (fun c => c == 4) a =
        (6 ^ k - 4 ^ k) / 2) ∧
    (∀ a : (Σ _i : Fin k, Fin 10) → Bool,
      (6 ^ k - 4 ^ k) / 2 ≤
        ContextualityTensor.actualViolations ContextualityTensor.pentagramContext (fun c => c == 4) a) := by
  sorry

/-- Target 15 (Track 2): Minimum-defined contextuality fraction for `k` disjoint squares tends to `1`. -/
theorem target_actual_square_min_epsilon_tends_to_one :
    Tendsto ContextualityTensor.actualSquareMinEpsilon atTop (𝓝 1) := by
  sorry

/-- Target 16 (Track 2): Minimum-defined contextuality fraction for `k` disjoint pentagrams tends to `1`. -/
theorem target_actual_pentagram_min_epsilon_tends_to_one :
    Tendsto ContextualityTensor.actualPentagramMinEpsilon atTop (𝓝 1) := by
  sorry

/-! ### Kernel-Proved Refutations of Perturbed Headline Bounds (Closing `ERRATA.md` CI #2) -/

/-- Target 17 (Refutation): The tightened bound `d(W(5,2)) ≥ 64` is false. -/
theorem target_refute_w52_bound_64 :
    ¬ (∀ f : HoggarBound.Pt 3 → ℝ, (∀ u ∈ HoggarBound.allPoints 3, f u = 1 ∨ f u = -1) →
        64 ≤ (HoggarBound.violatedLines (HoggarBound.allPoints 3) f).card) := by
  sorry

/-- Target 18 (Refutation): The tightened C3 binary bound `≥ 369` on `signA` is false. -/
theorem target_refute_c3_signA_bound_369 :
    ¬ (∀ y : Fin 64 → ℝ, (∀ i, y i = 1 ∨ y i = -1) →
        369 ≤ HoggarBound.ConjectureE.c3ViolatedOutsideContexts HoggarBound.C3.signA y) := by
  sorry

/-! ### Complete Track 2 General Theory (Theorems 2 & 5, Eqs. 5, 12, 14–16) -/

/-- Target 19 (Track 2, Theorem 2, Eq. 7): Heterogeneous multilinear endpoint reduction. -/
theorem target_heterogeneous_endpoint_reduction {k : ℕ}
    {C : Fin k → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {A : Fin k → Type*} (R : (i : Fin k) → A i → C i → ℤ)
    (l u : Fin k → ℤ)
    (hbounds : ∀ i a, l i ≤ 1 + ∑ c, R i a c ∧ 1 + ∑ c, R i a c ≤ u i)
    (hattain : ∀ i, (∃ a, 1 + ∑ c, R i a c = l i) ∧ (∃ a, 1 + ∑ c, R i a c = u i)) :
    (∀ a : (i : Fin k) → A i, ContextualityTensor.hetScore (fun i => R i (a i)) + 1 ≤
      ContextualityTensor.cornerMax l u) ∧
    (∃ a : (i : Fin k) → A i, ContextualityTensor.hetScore (fun i => R i (a i)) + 1 =
      ContextualityTensor.cornerMax l u) := by
  sorry

/-- Target 20 (Track 2, Eq. 12): Exact contextuality degree `(7^s 6^t - 5^s 4^t) / 2` for
`s` disjoint Peres–Mermin squares and `t` disjoint Mermin pentagrams. -/
theorem target_mixed_square_pentagram_minimum (s t : ℕ) :
    (ContextualityTensor.hetContexts (ContextualityTensor.mixedContextType s t)).card + 1 =
      7 ^ s * 6 ^ t ∧
    (∃ a : (i : Fin s ⊕ Fin t) → ContextualityTensor.mixedAssignType s t i,
      ContextualityTensor.hetViolations (fun i => ContextualityTensor.mixedResponse s t i (a i)) =
        (7 ^ s * 6 ^ t - 5 ^ s * 4 ^ t) / 2) ∧
    (∀ a : (i : Fin s ⊕ Fin t) → ContextualityTensor.mixedAssignType s t i,
      (7 ^ s * 6 ^ t - 5 ^ s * 4 ^ t) / 2 ≤
        ContextualityTensor.hetViolations (fun i => ContextualityTensor.mixedResponse s t i (a i))) := by
  sorry

/-- Target 21 (Track 2, Theorem 5, Eq. 13): For EVERY finite contextual signed seed with distinct
nonempty contexts, the genuine minimum-defined contextuality fraction `ε_k → 1`. -/
theorem target_general_seed_epsilon_tends_to_one {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (seed : C → Finset V) (negative : C → Bool)
    (hi : Function.Injective seed) (hne : ∀ c, (seed c).Nonempty)
    (hctx : ∀ a : V → Bool, ∃ c : C, ContextualityTensor.response a (negative c) (seed c) = -1) :
    Tendsto (ContextualityTensor.actualMinEpsilon seed negative) atTop (𝓝 1) := by
  sorry

/-- Target 22 (Track 2, Eq. 5): Arbitrary-`k` `2k`-qubit Pauli operator realization for `k` squares. -/
theorem target_arbitrary_k_square_pauli_realization (k : ℕ) :
    (∀ x, (ContextualityTensor.kSquarePauli k x).IsHermitian ∧
      ContextualityTensor.kSquarePauli k x * ContextualityTensor.kSquarePauli k x = 1 ∧
      ContextualityTensor.kSquarePauli k x ≠ 1) ∧
    Function.Injective (ContextualityTensor.kSquarePauli k) ∧
    (∀ x y, x.1 ≠ y.1 →
      ContextualityTensor.kSquarePauli k x * ContextualityTensor.kSquarePauli k y =
      ContextualityTensor.kSquarePauli k y * ContextualityTensor.kSquarePauli k x) ∧
    (∀ q ∈ ContextualityTensor.contexts k (Fin 6),
      (ContextualityTensor.unionVertexList ContextualityTensor.squareCtxList q).toFinset =
        ContextualityTensor.unionContext ContextualityTensor.squareContext q ∧
      (∀ x ∈ ContextualityTensor.unionContext ContextualityTensor.squareContext q,
        ∀ y ∈ ContextualityTensor.unionContext ContextualityTensor.squareContext q,
        ContextualityTensor.kSquarePauli k x * ContextualityTensor.kSquarePauli k y =
        ContextualityTensor.kSquarePauli k y * ContextualityTensor.kSquarePauli k x) ∧
      ((ContextualityTensor.unionVertexList ContextualityTensor.squareCtxList q).map
          (ContextualityTensor.kSquarePauli k)).prod =
        ((ContextualityTensor.actualSign ContextualityTensor.squareContext (fun c => c == 5)
          (ContextualityTensor.unionContext ContextualityTensor.squareContext q) : ℤ) : ℂ) • 1) := by
  sorry

/-- Target 23 (Track 2, Eq. 5): Arbitrary-`k` `3k`-qubit Pauli operator realization for `k` pentagrams. -/
theorem target_arbitrary_k_pentagram_pauli_realization (k : ℕ) :
    (∀ x, (ContextualityTensor.kPentagramPauli k x).IsHermitian ∧
      ContextualityTensor.kPentagramPauli k x * ContextualityTensor.kPentagramPauli k x = 1 ∧
      ContextualityTensor.kPentagramPauli k x ≠ 1) ∧
    Function.Injective (ContextualityTensor.kPentagramPauli k) ∧
    (∀ x y, x.1 ≠ y.1 →
      ContextualityTensor.kPentagramPauli k x * ContextualityTensor.kPentagramPauli k y =
      ContextualityTensor.kPentagramPauli k y * ContextualityTensor.kPentagramPauli k x) ∧
    (∀ q ∈ ContextualityTensor.contexts k (Fin 5),
      (ContextualityTensor.unionVertexList ContextualityTensor.pentagramCtxList q).toFinset =
        ContextualityTensor.unionContext ContextualityTensor.pentagramContext q ∧
      (∀ x ∈ ContextualityTensor.unionContext ContextualityTensor.pentagramContext q,
        ∀ y ∈ ContextualityTensor.unionContext ContextualityTensor.pentagramContext q,
        ContextualityTensor.kPentagramPauli k x * ContextualityTensor.kPentagramPauli k y =
        ContextualityTensor.kPentagramPauli k y * ContextualityTensor.kPentagramPauli k x) ∧
      ((ContextualityTensor.unionVertexList ContextualityTensor.pentagramCtxList q).map
          (ContextualityTensor.kPentagramPauli k)).prod =
        ((ContextualityTensor.actualSign ContextualityTensor.pentagramContext (fun c => c == 4)
          (ContextualityTensor.unionContext ContextualityTensor.pentagramContext q) : ℤ) : ℂ) • 1) := by
  sorry

/-- Target 24 (Track 2, Eqs. 15–16): `k`-independent readout-noise violation thresholds for
disjoint Peres–Mermin squares and Mermin pentagrams. -/
theorem target_noise_thresholds_k_independent (k : ℕ) (hk : 1 ≤ k) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ((5 : ℝ) ^ k - 1 < ContextualityTensor.noisyScore 6 3 k p ↔ (2 : ℝ) / 3 < (1 - 2 * p) ^ 3) ∧
    ((4 : ℝ) ^ k - 1 < ContextualityTensor.noisyScore 5 4 k p ↔ (3 : ℝ) / 5 < (1 - 2 * p) ^ 4) := by
  sorry

/-! ### Track 1 Theorems 23–25: Triality Residuals, `PG(N-1,2)` Rigidity & Desargues Quasi-Quadric -/

/-- Target 25 (Track 1, Thm 23(a)): Universal spread-residual lower bound `d(Q⁺(7,2) \ S) ≥ 210`
for EVERY 9-solid spread `S` of `Q⁺(7,2)`. -/
theorem target_spread_residual_ge_210 (S : HoggarBound.TrialityResiduals.SolidSpread)
    (f : HoggarBound.Pt 4 → ℝ)
    (hf : ∀ u ∈ HoggarBound.realPoints 4, f u = 1 ∨ f u = -1) :
    210 ≤ (S.resViolatedLines f).card := by
  sorry

/-- Target 26 (Track 1, Thm 23(b)): Universal `Q(6,2)`-residual lower bound
`d(Q⁺(7,2) \ Q(6,2)) ≥ 252` for EVERY off-quadric pole `w` (`qform w = 1`). -/
theorem target_q62_residual_ge_252 (w : HoggarBound.Pt 4) (hw : HoggarBound.qform w = 1)
    (f : HoggarBound.Pt 4 → ℝ)
    (hf : ∀ u ∈ HoggarBound.realPoints 4, f u = 1 ∨ f u = -1) :
    252 ≤ (HoggarBound.TrialityResiduals.q62ResViolatedLines w f).card := by
  sorry

/-- Target 27 (Track 1, Thm 23(a*)): Exact contextuality degree `252` on the triality-dual
9-point ovoid deletion `Q⁺(7,2) \ O` (`126` observables, `1,260` contexts). -/
theorem target_ovoid_residual_exact_252 :
    (∀ f : HoggarBound.Pt 4 → ℝ,
      (∀ u ∈ HoggarBound.cfg 4 HoggarBound.TrialityResiduals.ovoidRemovedMask, f u = 1 ∨ f u = -1) →
      252 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.TrialityResiduals.ovoidRemovedMask) f).card) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.TrialityResiduals.ovoidRemovedMask) f).card = 252) := by
  sorry

/-- Target 28 (Track 1, Thm 24): Eight-qubit `PG(7,2)`-rigidity no-go bound on `W(15,2)`:
every `PG(7,2)`-centered extension violates at least `166,115,415` contexts. -/
theorem target_pg_rigidity_n8 (f : HoggarBound.Pt 8 → ℝ)
    (hreal : ∀ u ∈ HoggarBound.realPoints 8, f u = HoggarBound.PGRigidity.pgCssSign 8 u)
    (hf : ∀ u ∈ HoggarBound.allPoints 8, f u = 1 ∨ f u = -1) :
    166115415 ≤ (HoggarBound.violatedLines (HoggarBound.allPoints 8) f).card := by
  sorry

/-- Target 29 (Track 1, Thm 25): Universal all-`N` (`N ≥ 2`) `[DHOP]` fiber-flip two-character
hyperplane intersection law across all `2^(2^N - 1)` fiber-flip sets `S_ε`. -/
theorem target_fiberFlip_hyperplane_card {N : ℕ} (hN : 2 ≤ N)
    (ε : HoggarBound.Vec N → ZMod 2) {u : HoggarBound.Pt N}
    (hu : u ∈ HoggarBound.allPoints N) :
    4 * ((HoggarBound.DesarguesQuasiQuadric.fiberFlipSet N ε).filter fun v => HoggarBound.symp u v = 0).card + 4 =
      4 ^ N + if u ∈ HoggarBound.DesarguesQuasiQuadric.fiberFlipSet N ε then 2 * 2 ^ N else 0 := by
  sorry

/-- Target 30 (Track 1, Thm 25): Sharp contextuality bracket `121 ≤ d(S_B^+) ≤ 127`
on Metod Saniga's augmented 143-point quasi-quadric `S_B^+ = S_B ∪ red_8(XIXX)`. -/
theorem target_sb_aug_bounds_121_127 :
    (∀ f : HoggarBound.Pt 4 → ℝ,
      (∀ u ∈ HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask, f u = 1 ∨ f u = -1) →
      121 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask) f).card) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask) f).card = 127) := by
  sorry

/-- Target 31 (Track 1, Thm 26(a)): Sharp contextuality bracket `303 ≤ d(Q⁺(7,2) \ {YZYZ}) ≤ 308`
on Metod Saniga's octad of 8 quadratic `W(5,2)` troilies (`134` observables, `1,540` contexts). -/
theorem target_octad_troilies_bounds_303_308 :
    (∀ f : HoggarBound.Pt 4 → ℝ,
      (∀ u ∈ (HoggarBound.realPoints 4).erase HoggarBound.OctadOvoidQuadrics.metodOctad.center,
        f u = 1 ∨ f u = -1) →
      303 ≤ (HoggarBound.violatedLines
        ((HoggarBound.realPoints 4).erase HoggarBound.OctadOvoidQuadrics.metodOctad.center) f).card) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.violatedLines
        ((HoggarBound.realPoints 4).erase HoggarBound.OctadOvoidQuadrics.metodOctad.center) f).card = 308) := by
  sorry

/-- Target 32 (Track 1, Thm 26(b)): Sharp contextuality bracket `1,123 ≤ d(ℒ_{9Q}(O*)) ≤ 1,358`
on Metod Saniga's union of 9 ovoid-indexed hyperbolic quadrics `Q⁺(7,2)` in `W(7,2)`
(`255` observables, `4,725` contexts, automatically containing the 10th quadric `Q₀⁺(7,2)`). -/
theorem target_nine_ovoid_quadrics_bounds_1123_1358 :
    (∀ f : HoggarBound.Pt 4 → ℝ, (∀ u ∈ HoggarBound.allPoints 4, f u = 1 ∨ f u = -1) →
      1123 ≤ (HoggarBound.OctadOvoidQuadrics.metodOvoid.unionViolatedLines f).card) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.OctadOvoidQuadrics.metodOvoid.unionViolatedLines f).card = 1358) := by
  sorry

/-- Target 33 (Track 1, Thm 26(a) Closed): Exact universal contextuality degree `308` on
Metod Saniga's octad of 8 quadratic `W(5,2)` troilies (`Q⁺(7,2) \ {p}`, closing `[303, 308]`
for ALL `135` points `p ∈ Q⁺(7,2)` and EVERY off-quadric octad). -/
theorem target_octad_troilies_exact_308 :
    (∀ p ∈ HoggarBound.realPoints 4, ∀ f : HoggarBound.Pt 4 → ℝ,
      (∀ u ∈ (HoggarBound.realPoints 4).erase p, f u = 1 ∨ f u = -1) →
      308 ≤ (HoggarBound.violatedLines ((HoggarBound.realPoints 4).erase p) f).card) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.violatedLines
        ((HoggarBound.realPoints 4).erase HoggarBound.OctadOvoidQuadrics.metodOctad.center) f).card = 308) := by
  sorry

/-- Target 34 (Track 1, Thm 27): Complete `960`-ovoid `Q⁺(7,2)` `2+2` split classification,
pole rigidity & universal `AG(2,3)` embeddings, `13` `B₄`-orbits, Zero-Two Gap (`[760, 192, 0, 8]`),
`3:27:9:1` taxonomy, all `8` triple-grid ovoids (`O₄ = sanigaOvoidDec5`), 4-line `YYYY`-pencil &
two complementary 4-ovoid spreads, and universal complex `16 × 16` `Cl₉` identity `H_O² = 9 I₁₆`. -/
theorem target_ovoid_splits_960_classification :
    (HoggarBound.OvoidSplits960.allGridPoles2.length = 10 ∧
      (HoggarBound.OvoidSplits960.allGridPoles2.all fun a =>
        if a == 0 then (HoggarBound.OvoidSplits960.hypGrid2 a).length == 9 &&
          (HoggarBound.OvoidSplits960.hypGrid2 a).all HoggarBound.OvoidSplits960.isReal2
        else let ev := (HoggarBound.OvoidSplits960.hypGrid2 a).filter HoggarBound.OvoidSplits960.isReal2;
          ev.length == 5 && HoggarBound.OvoidSplits960.commPairCount2 ev == 6) = true ∧
      HoggarBound.OvoidSplits960.all72GridOvoids1234.length = 72 ∧
      (HoggarBound.OvoidSplits960.all72GridOvoids1234.all fun ov =>
        HoggarBound.OvoidSplits960.isValidOvoid4 ov && HoggarBound.OvoidSplits960.isAG23Split ov 0) = true) ∧
    (HoggarBound.OvoidSplits960.checkO8pTransitivity = true ∧
      HoggarBound.OvoidSplits960.countAntiCliques 6 HoggarBound.OvoidSplits960.antiA3 = 2 ∧
      135 * 64 * 28 * 2 = 960 * (9 * 8 * 7) ∧
      HoggarBound.OvoidSplits960.orbitSizes13 = [24, 8, 48, 192, 96, 48, 64, 96, 24, 96, 64, 192, 8] ∧
      [HoggarBound.OvoidSplits960.countOvoidsWithGridSplits HoggarBound.OvoidSplits960.orbitSizes13 0,
       HoggarBound.OvoidSplits960.countOvoidsWithGridSplits HoggarBound.OvoidSplits960.orbitSizes13 1,
       HoggarBound.OvoidSplits960.countOvoidsWithGridSplits HoggarBound.OvoidSplits960.orbitSizes13 2,
       HoggarBound.OvoidSplits960.countOvoidsWithGridSplits HoggarBound.OvoidSplits960.orbitSizes13 3] = [760, 192, 0, 8] ∧
      [HoggarBound.OvoidSplits960.countSplitsWithK HoggarBound.OvoidSplits960.orbitSizes13 0,
       HoggarBound.OvoidSplits960.countSplitsWithK HoggarBound.OvoidSplits960.orbitSizes13 1,
       HoggarBound.OvoidSplits960.countSplitsWithK HoggarBound.OvoidSplits960.orbitSizes13 2,
       HoggarBound.OvoidSplits960.countSplitsWithK HoggarBound.OvoidSplits960.orbitSizes13 3] = [216, 1944, 648, 72] ∧
      [HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [0,0,0],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [0,1,1],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [1,1,1],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [1,1,2],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [1,2,2],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [2,2,2],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [1,2,3],
       HoggarBound.OvoidSplits960.countOvoidsWithProfile HoggarBound.OvoidSplits960.orbitSizes13 [2,2,3]] =
        [8, 192, 272, 288, 120, 8, 48, 24]) ∧
    (HoggarBound.OvoidSplits960.all8TripleGridOvoids.getD 4 [] =
        (List.finRange 9).map HoggarBound.OvoidSplits960.sanigaOvoidDec5Codes ∧
      (HoggarBound.OvoidSplits960.all8TripleGridOvoids.all fun ov =>
        HoggarBound.OvoidSplits960.isValidOvoid4 ov && HoggarBound.OvoidSplits960.checkTripleAG23Pencil ov) = true ∧
      HoggarBound.OvoidSplits960.checkTwoComplementarySpreads = true) ∧
    (∀ (O : HoggarBound.OctadOvoidQuadrics.Ovoid4) (s : Fin 9 → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∑ i : Fin 9, (s i : ℂ) • HoggarBound.pauli (O.pts i)) ^ 2 =
        (9 : ℂ) • (1 : Matrix (HoggarBound.Vec 4) (HoggarBound.Vec 4) ℂ)) := by
  sorry

theorem target_nonad_elliptic_252_bridge :
    (∀ (O : HoggarBound.OctadOvoidQuadrics.Ovoid4) (f : HoggarBound.Pt 4 → ℝ),
      ∑ T ∈ HoggarBound.NonadElliptic252.ellipticTriples,
        (HoggarBound.NonadElliptic252.ellipticNonadViolatedLines O T f).card =
        24 * (O.unionViolatedLines f).card) ∧
    (∀ (O : HoggarBound.OctadOvoidQuadrics.Ovoid4) {T : Finset (Fin 10)}
      (_ : T ∈ HoggarBound.NonadElliptic252.ellipticTriples) (f : HoggarBound.Pt 4 → ℝ),
      (∀ u ∈ HoggarBound.OctadOvoidQuadrics.allPts4, f u = 1 ∨ f u = -1) →
      53 ≤ (HoggarBound.NonadElliptic252.elliptic12ViolatedLines O T f).card ∧
      ((HoggarBound.NonadElliptic252.ellipticNonadViolatedLines O T f).card ≤ 251 →
        ∃ P ∈ HoggarBound.NonadElliptic252.intactSectionPoles T,
          (HoggarBound.violatedLines (HoggarBound.NonadElliptic252.intactSectionPts O T P) f).card ≤ 89)) ∧
    (∀ (O : HoggarBound.OctadOvoidQuadrics.Ovoid4) (f : HoggarBound.Pt 4 → ℝ),
      (∀ u ∈ HoggarBound.OctadOvoidQuadrics.allPts4, f u = 1 ∨ f u = -1) →
      (∀ T ∈ HoggarBound.NonadElliptic252.ellipticTriples,
        (∃ P ∈ HoggarBound.NonadElliptic252.intactSectionPoles T,
          (HoggarBound.violatedLines (HoggarBound.NonadElliptic252.intactSectionPts O T P) f).card ≤ 89) →
        252 ≤ (HoggarBound.NonadElliptic252.ellipticNonadViolatedLines O T f).card) →
      1260 ≤ (O.unionViolatedLines f).card) ∧
    (∀ f : HoggarBound.Pt 4 → ℝ, (∀ u ∈ HoggarBound.OctadOvoidQuadrics.allPts4, f u = 1 ∨ f u = -1) →
      27 ≤ (HoggarBound.NonadElliptic252.ellipticMissingViolatedLines
          HoggarBound.OctadOvoidQuadrics.metodOvoid HoggarBound.NonadElliptic252.triple012 f).card ∧
        (HoggarBound.NonadElliptic252.ellipticMissingViolatedLines
          HoggarBound.OctadOvoidQuadrics.metodOvoid HoggarBound.NonadElliptic252.triple012 f).card ≤ 99) ∧
    (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (HoggarBound.NonadElliptic252.ellipticNonadViolatedLines
        HoggarBound.OctadOvoidQuadrics.metodOvoid HoggarBound.NonadElliptic252.triple034 f).card = 252 ∧
      (HoggarBound.OctadOvoidQuadrics.metodOvoid.unionViolatedLines f).card = 1358) ∧
    (∃ fCss : HoggarBound.Pt 4 → ℝ, (∀ u, fCss u = 1 ∨ fCss u = -1) ∧
      (HoggarBound.violatedLines HoggarBound.OctadOvoidQuadrics.allPts4 fCss).card = 1575 ∧
      (HoggarBound.OctadOvoidQuadrics.metodOvoid.unionViolatedLines fCss).card = 1365) := by
  sorry

/-- Target 36 (Track 1, Thm 29): Exact `GF(2)` negative-parity-circuit packing closures of ALL
    four Theorem 25 four-qubit quasi-quadric configurations: `d(K_95) = 55`, `d(K_103) = 107`,
    `d(S_B^(4)) = 123` (`+64` above spectral floor `59`), and `d(S_B^+) = 127`. -/
theorem target_quasi_quadric_exact_closures :
    ((∀ f : HoggarBound.Pt 4 → ℝ,
        (∀ u ∈ HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k95Mask, f u = 1 ∨ f u = -1) →
        55 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k95Mask) f).card) ∧
      (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k95Mask) f).card = 55)) ∧
    ((∀ f : HoggarBound.Pt 4 → ℝ,
        (∀ u ∈ HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k103Mask, f u = 1 ∨ f u = -1) →
        107 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k103Mask) f).card) ∧
      (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.k103Mask) f).card = 107)) ∧
    ((∀ f : HoggarBound.Pt 4 → ℝ,
        (∀ u ∈ HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sb4FlipMask, f u = 1 ∨ f u = -1) →
        123 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sb4FlipMask) f).card) ∧
      (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sb4FlipMask) f).card = 123)) ∧
    ((∀ f : HoggarBound.Pt 4 → ℝ,
        (∀ u ∈ HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask, f u = 1 ∨ f u = -1) →
        127 ≤ (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask) f).card) ∧
      (∃ f : HoggarBound.Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (HoggarBound.violatedLines (HoggarBound.cfg 4 HoggarBound.DesarguesQuasiQuadric.sbAugMask) f).card = 127)) := by
  sorry

/-- Target 37 (Track 1, Thm 30): Universal `28 × 28` Kramers-Hermitian block symmetry for all
    `2^63` section masks, pure-integer Kronecker-Cholesky + frustrated-triangle soundness
    `q7minus_orbit_cert_sound`, and kernel-verified sharp equality bounds `≥ 315` for BOTH tight
    `Sp(6,2)` orbits (Orbit `41` Hoggar `n = 63` and Orbit `24` `n = 87, 420` cuts). -/
theorem target_kramers28_soundness_and_sharp_orbits :
    (∀ (ym : ℕ) (i j : Fin 28),
      HoggarBound.Q7MinusKernelCerts.lambdaEntry ym
          (HoggarBound.Q7MinusKernelCerts.hiIdx i) (HoggarBound.Q7MinusKernelCerts.hiIdx j) =
        HoggarBound.Q7MinusKernelCerts.lambdaEntry ym
          (HoggarBound.Q7MinusKernelCerts.loIdx i) (HoggarBound.Q7MinusKernelCerts.loIdx j) ∧
      HoggarBound.Q7MinusKernelCerts.lambdaEntry ym
          (HoggarBound.Q7MinusKernelCerts.hiIdx i) (HoggarBound.Q7MinusKernelCerts.loIdx j) =
        -HoggarBound.Q7MinusKernelCerts.lambdaEntry ym
          (HoggarBound.Q7MinusKernelCerts.loIdx i) (HoggarBound.Q7MinusKernelCerts.hiIdx j)) ∧
    (∀ (c : HoggarBound.Q7MinusCertsData.OrbCert28),
      HoggarBound.Q7MinusKernelCerts.checkOrbCert28 c = true →
      ∀ (f : HoggarBound.Pt 4 → ℝ),
        (∀ u ∈ HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
        HoggarBound.Q7MinusKernelCerts.MatchesSectionMask c.ym f →
        c.nSec + c.targetF ≤
          (HoggarBound.violatedLines (HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num))) f).card) ∧
    (∀ (f : HoggarBound.Pt 4 → ℝ),
      (∀ u ∈ HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
      HoggarBound.Q7MinusKernelCerts.MatchesSectionMask HoggarBound.Q7MinusCertsData.orbCert41.ym f →
      315 ≤ (HoggarBound.violatedLines (HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num))) f).card) ∧
    (∀ (f : HoggarBound.Pt 4 → ℝ),
      (∀ u ∈ HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
      HoggarBound.Q7MinusKernelCerts.MatchesSectionMask HoggarBound.Q7MinusCertsData.orbCert24.ym f →
      315 ≤ (HoggarBound.violatedLines (HoggarBound.ellipticPoints 4 (HoggarBound.ExactDegreesN4N5.Y0 4 (by norm_num))) f).card) := by
  sorry

end PauliContextualityLab.ComparatorTarget
