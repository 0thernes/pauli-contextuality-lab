/-
Hoggar Bound Lab — Theorem 29 (Exact Contextuality Degrees of All Four Open Theorem 25
Four-Qubit Quasi-Quadric Residual Configurations via `GF(2)` Negative-Parity-Circuit Duality).

Closes every remaining open bracket from Theorem 25 (`DesarguesQuasiQuadric.lean`) to exact
machine-checked equality (zero `sorry`, zero `admit`, zero `native_decide`, zero
`set_option maxRecDepth`, zero Batteries linter errors, strictly
`[propext, Classical.choice, Quot.sound]`):

1. `k95_exact_degree_55`      : `d(K_95) = 55`     (was `[53, 55]`, `D = 100`, `5,423 > 5,400`, `150` circuits).
2. `k103_exact_degree_107`    : `d(K_103) = 107`   (was `[87, 107]`, `D = 240`, `25,441 > 25,440`, `478` circuits).
3. `sb4flip_exact_degree_123` : `d(S_B^(4)) = 123` (was `[112, 123]`, `D = 360`, `44,010 > 43,920`, `517` circuits).
4. `sb_aug_exact_degree_127`  : `d(S_B^+) = 127`   (was `[121, 127]`, `D = 240`, `30,254 > 30,240`, `462` circuits).
5. `theorem_29_quasi_quadric_exact_closures` : Master conjunction of all four exact degrees.

Proof architecture:
* Every negative `GF(2)` parity circuit `C` in a four-qubit configuration `cfg 4 mask` (a collection
  of commuting Pauli lines whose symmetric difference of vertex incidences is `0` and whose product
  of line signs is `-1`) must contain at least one violated line under every `±1` assignment `f`,
  proved algebraically via the 256-bit parity product `parProd` (`parProd_xor_tri`).
* A weighted packing of negative parity circuits with total weight `sumW > D * (d - 1)` and every
  line covered with total weight `≤ D` (verified inside the Lean 4 kernel via exact base-`2^20`
  carry-free lane arithmetic with explicit no-carry guard `twi < 2^20`) implies
  `d ≤ (violatedLines (cfg 4 mask) f).card` (`parity_circuit_packing_lower_bound`).
* Combining with the four exact attaining witnesses from `DesarguesQuasiQuadric` closes all four
  brackets to exact equalities.
-/
import HoggarBound.DesarguesQuasiQuadric
import HoggarBound.QuasiQuadricExactData

open Finset Matrix HoggarBound DesarguesQuasiQuadric QuasiQuadricExactData
open scoped BigOperators

namespace HoggarBound.QuasiQuadricExact

/-! ### Part 1. Compact Bitwise Predicates & `Par8` Parity Product -/

/-- Exact bit test via GMP division and remainder. -/
def bitAt (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

private lemma bitAt_eq_testBit (m k : ℕ) : bitAt m k = m.testBit k := by
  rw [bitAt, Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide (m / 2 ^ k % 2 = 1)
  · simp [decide_eq_false_iff_not.mp h]
  · simp [of_decide_eq_true h]

/-- Unrolled 4-qubit common-bit popcount matching `HoggarBound.common z i w j 4`. -/
def common4 (z i w j : ℕ) : ℕ :=
  (if bitAt z (i + 0) && bitAt w (j + 0) then 1 else 0) +
  (if bitAt z (i + 1) && bitAt w (j + 1) then 1 else 0) +
  (if bitAt z (i + 2) && bitAt w (j + 2) then 1 else 0) +
  (if bitAt z (i + 3) && bitAt w (j + 3) then 1 else 0)

private lemma common4_eq (z i w j : ℕ) : common4 z i w j = common z i w j 4 := by
  simp only [common4, common, bitAt_eq_testBit, zero_add]

/-- Four-qubit commutation test matching `commB 4 u v`. -/
def comm4 (u v : ℕ) : Bool := (common4 u 4 v 0 + common4 v 4 u 0) % 2 == 0

private lemma comm4_eq (u v : ℕ) : comm4 u v = commB 4 u v := by
  simp only [comm4, commB, common4_eq]

/-- Four-qubit negative-context test: `true` iff `lineSign (ptOfCode 4 u) (ptOfCode 4 v) = -1`
    for commuting observables `(u, v)`. -/
def lineNeg4 (u v : ℕ) : Bool :=
  let w := u ^^^ v
  let k := common4 u 0 u 4 + common4 v 0 v 4 + 3 * common4 w 0 w 4 + 2 * common4 u 4 v 0
  k % 4 == 2

private lemma ycount_cast_eq_qform {N : ℕ} (x : Pt N) : ((ycount x : ℕ) : ZMod 2) = qform x := by
  unfold ycount qform dotProduct
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases zmod2_cases (x.1 k) with h1 | h1 <;> rcases zmod2_cases (x.2 k) with h2 | h2 <;>
    simp [h1, h2]

private lemma lineSign_eq_of_comm4 {u v : ℕ} (hc : comm4 u v = true) :
    lineSign (ptOfCode 4 u) (ptOfCode 4 v) = if lineNeg4 u v = true then (-1 : ℝ) else 1 := by
  have hs : symp (ptOfCode 4 u) (ptOfCode 4 v) = 0 :=
    (symp_ptOfCode_eq_zero 4 u v).mpr (by rwa [← comm4_eq])
  have hsq : lineSign (ptOfCode 4 u) (ptOfCode 4 v) * lineSign (ptOfCode 4 u) (ptOfCode 4 v) = 1 := by
    have ht := tau_sq (ptOfCode 4 u) (ptOfCode 4 v)
    rw [hs, eps_zero] at ht
    have hre : (tau (ptOfCode 4 u) (ptOfCode 4 v)).im = 0 := by
      unfold tau chi eps
      have hne : (ycount (ptOfCode 4 u) + ycount (ptOfCode 4 v) +
          3 * ycount (ptOfCode 4 u + ptOfCode 4 v)) % 2 = 0 := by
        have hq := qform_add (ptOfCode 4 u) (ptOfCode 4 v)
        rw [hs, add_zero, ← ycount_cast_eq_qform, ← ycount_cast_eq_qform,
          ← ycount_cast_eq_qform] at hq
        have hsum : ((ycount (ptOfCode 4 u) + ycount (ptOfCode 4 v) +
            3 * ycount (ptOfCode 4 u + ptOfCode 4 v) : ℕ) : ZMod 2) = 0 := by
          push_cast
          rw [hq]
          have h3 : (3 : ZMod 2) = 1 := by decide
          rw [h3, one_mul]
          exact zmod2_add_self ((ycount (ptOfCode 4 u) : ZMod 2) + ycount (ptOfCode 4 v))
        exact Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp hsum)
      rw [Complex.I_pow_eq_pow_mod]
      have hlt : (ycount (ptOfCode 4 u) + ycount (ptOfCode 4 v) +
          3 * ycount (ptOfCode 4 u + ptOfCode 4 v)) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hm4 : (ycount (ptOfCode 4 u) + ycount (ptOfCode 4 v) +
          3 * ycount (ptOfCode 4 u + ptOfCode 4 v)) % 4 = 0 ∨
          (ycount (ptOfCode 4 u) + ycount (ptOfCode 4 v) +
          3 * ycount (ptOfCode 4 u + ptOfCode 4 v)) % 4 = 2 := by omega
      rcases hm4 with hm4 | hm4 <;>
        rcases zmod2_cases ((ptOfCode 4 u).2 ⬝ᵥ (ptOfCode 4 v).1) with hd | hd <;>
        simp [hm4, hd, Complex.I_sq]
    have hre2 := congrArg Complex.re ht
    simp only [sq, Complex.mul_re, hre, mul_zero, sub_zero, Complex.one_re] at hre2
    exact hre2
  unfold lineNeg4
  rw [lineSign_eq_int, lineSignInt_ptOfCode, lineSignCode] at hsq ⊢
  simp only [common4_eq]
  set a := common u 0 u 4 4 + common v 0 v 4 4 + 3 * common (u ^^^ v) 0 (u ^^^ v) 4 4
  set b := common u 4 v 0 4
  have ha : a % 4 = 0 ∨ a % 4 = 2 := by
    have hlt : a % 4 < 4 := Nat.mod_lt _ (by decide)
    by_contra h
    have hodd : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have hi0 : iPowRe a = 0 := by
      unfold iPowRe
      rcases hodd with h1 | h1 <;> simp [h1]
    rw [hi0] at hsq
    norm_num at hsq
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hk : (a + 2 * b) % 4 = 0 := by omega
    simp [iPowRe, ha, hb, hk]
  · have hk : (a + 2 * b) % 4 = 2 := by omega
    simp [iPowRe, ha, hb, hk]
  · have hk : (a + 2 * b) % 4 = 2 := by omega
    simp [iPowRe, ha, hb, hk]
  · have hk : (a + 2 * b) % 4 = 0 := by omega
    simp [iPowRe, ha, hb, hk]

/-- 256-bit parity vector stored as eight 32-bit limbs (keeping `Nat.xor` recursion depth `≤ 32`). -/
structure Par8 where
  /-- Bits `0..31`. -/
  w0 : ℕ
  /-- Bits `32..63`. -/
  w1 : ℕ
  /-- Bits `64..95`. -/
  w2 : ℕ
  /-- Bits `96..127`. -/
  w3 : ℕ
  /-- Bits `128..159`. -/
  w4 : ℕ
  /-- Bits `160..191`. -/
  w5 : ℕ
  /-- Bits `192..223`. -/
  w6 : ℕ
  /-- Bits `224..255`. -/
  w7 : ℕ

/-- The all-zero 256-bit parity vector. -/
def Par8.zero : Par8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Decide whether all eight 32-bit limbs are zero. -/
def Par8.isZero (x : Par8) : Bool :=
  x.w0 == 0 && x.w1 == 0 && x.w2 == 0 && x.w3 == 0 &&
  x.w4 == 0 && x.w5 == 0 && x.w6 == 0 && x.w7 == 0

/-- Bitwise XOR of two `Par8` vectors. -/
def Par8.xor (x y : Par8) : Par8 :=
  ⟨x.w0 ^^^ y.w0, x.w1 ^^^ y.w1, x.w2 ^^^ y.w2, x.w3 ^^^ y.w3,
   x.w4 ^^^ y.w4, x.w5 ^^^ y.w5, x.w6 ^^^ y.w6, x.w7 ^^^ y.w7⟩

/-- Unit `Par8` vector with bit `u < 256` set. -/
def Par8.single (u : ℕ) : Par8 :=
  let m := 2 ^ (u % 32)
  match u / 32 with
  | 0 => ⟨m, 0, 0, 0, 0, 0, 0, 0⟩ | 1 => ⟨0, m, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, m, 0, 0, 0, 0, 0⟩ | 3 => ⟨0, 0, 0, m, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, m, 0, 0, 0⟩ | 5 => ⟨0, 0, 0, 0, 0, m, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, m, 0⟩ | _ => ⟨0, 0, 0, 0, 0, 0, 0, m⟩

/-- Parity vector of a 3-point Pauli line `{u, v, w}`. -/
def Par8.tri (u v w : ℕ) : Par8 :=
  ((Par8.single u).xor (Par8.single v)).xor (Par8.single w)

/-- Extract bit `i < 256` from a `Par8` vector. -/
def Par8.bit (p : Par8) (i : ℕ) : Bool :=
  match i / 32 with
  | 0 => p.w0.testBit (i % 32) | 1 => p.w1.testBit (i % 32)
  | 2 => p.w2.testBit (i % 32) | 3 => p.w3.testBit (i % 32)
  | 4 => p.w4.testBit (i % 32) | 5 => p.w5.testBit (i % 32)
  | 6 => p.w6.testBit (i % 32) | _ => p.w7.testBit (i % 32)

private lemma Par8.xor_assoc (a b c : Par8) : (a.xor b).xor c = a.xor (b.xor c) := by
  cases a; cases b; cases c; simp [Par8.xor, Nat.xor_assoc]

private lemma Par8.bit_zero (i : ℕ) : Par8.zero.bit i = false := by
  unfold Par8.bit Par8.zero
  split <;> simp

private lemma Par8.bit_of_isZero {p : Par8} (h : p.isZero = true) (i : ℕ) : p.bit i = false := by
  simp only [Par8.isZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  unfold Par8.bit
  split <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma Par8.bit_xor (p q : Par8) (i : ℕ) :
    (p.xor q).bit i = (p.bit i ^^ q.bit i) := by
  unfold Par8.bit Par8.xor
  split <;> simp [Nat.testBit_xor]

private lemma Par8.bit_single {u i : ℕ} (hu : u < 256) (hi : i < 256) :
    (Par8.single u).bit i = decide (u = i) := by
  have hu8 : u / 32 < 8 := by omega
  have hi8 : i / 32 < 8 := by omega
  have hlimb : (Par8.single u).bit i =
      (if u / 32 = i / 32 then 2 ^ (u % 32) else 0).testBit (i % 32) := by
    unfold Par8.bit Par8.single
    generalize u / 32 = a at hu8 ⊢
    generalize i / 32 = b at hi8 ⊢
    interval_cases a <;> interval_cases b <;> rfl
  rw [hlimb]
  by_cases hq : u / 32 = i / 32
  · rw [ite_eq_left hq, Nat.testBit_two_pow]
    have hiff : u % 32 = i % 32 ↔ u = i := by omega
    simp [hiff]
  · have hne : u ≠ i := by omega
    simp [hq, hne]

/-- Product of `f (ptOfCode 4 i)` over all bits `i < 256` set in `p : Par8`. -/
def parProd (f : Pt 4 → ℝ) (p : Par8) : ℝ :=
  ∏ i ∈ Finset.range 256, if p.bit i = true then f (ptOfCode 4 i) else 1

private lemma parProd_zero (f : Pt 4 → ℝ) : parProd f Par8.zero = 1 := by
  simp [parProd, Par8.bit_zero]

private lemma parProd_of_isZero (f : Pt 4 → ℝ) {p : Par8} (h : p.isZero = true) :
    parProd f p = 1 := by
  simp [parProd, Par8.bit_of_isZero h]

private lemma parProd_xor_single (f : Pt 4 → ℝ) (p : Par8) {u : ℕ} (hu : u < 256)
    (hfu : f (ptOfCode 4 u) = 1 ∨ f (ptOfCode 4 u) = -1) :
    parProd f (p.xor (Par8.single u)) = f (ptOfCode 4 u) * parProd f p := by
  have hmem : u ∈ Finset.range 256 := Finset.mem_range.mpr hu
  unfold parProd
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      ∏ x ∈ (Finset.range 256).erase u,
        (if (p.xor (Par8.single u)).bit x = true then f (ptOfCode 4 x) else 1) =
      ∏ x ∈ (Finset.range 256).erase u,
        (if p.bit x = true then f (ptOfCode 4 x) else 1) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxu : u ≠ x := (Finset.ne_of_mem_erase hx).symm
    have hx256 : x < 256 := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
    rw [Par8.bit_xor, Par8.bit_single hu hx256, decide_eq_false hxu, Bool.xor_false]
  rw [hrest, Par8.bit_xor, Par8.bit_single hu hu]
  have hdu : decide (u = u) = true := by simp
  rw [hdu, Bool.xor_true]
  cases hpb : p.bit u
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, ← mul_assoc]
    rcases hfu with h1 | h1 <;> rw [h1] <;> norm_num

private lemma parProd_xor_tri (f : Pt 4 → ℝ) (p : Par8) {u v w : ℕ}
    (hu : u < 256) (hv : v < 256) (hw : w < 256)
    (hfu : f (ptOfCode 4 u) = 1 ∨ f (ptOfCode 4 u) = -1)
    (hfv : f (ptOfCode 4 v) = 1 ∨ f (ptOfCode 4 v) = -1)
    (hfw : f (ptOfCode 4 w) = 1 ∨ f (ptOfCode 4 w) = -1) :
    parProd f (p.xor (Par8.tri u v w)) =
      f (ptOfCode 4 u) * f (ptOfCode 4 v) * f (ptOfCode 4 w) * parProd f p := by
  unfold Par8.tri
  rw [← Par8.xor_assoc, ← Par8.xor_assoc,
    parProd_xor_single f _ hw hfw,
    parProd_xor_single f _ hv hfv,
    parProd_xor_single f _ hu hfu]
  ring

/-! ### Part 2. Binary Lookup Tree (`Tree2`) & Two-Level Line Table -/

/-- Simple binary tree for `O(log n)` kernel lookup without `Array` or `WellFounded.fix`. -/
inductive Tree2 (α : Type) where
  /-- Leaf holding one element. -/
  | leaf : α → Tree2 α
  /-- Internal node splitting on the low bit of the index. -/
  | node : Tree2 α → Tree2 α → Tree2 α

/-- Constant complete binary tree of depth `d` (`2^d` leaves). -/
def Tree2.mkConst {α : Type} (x : α) : ℕ → Tree2 α
  | 0 => .leaf x
  | d + 1 => let c := Tree2.mkConst x d; .node c c

/-- Lookup slot `idx` (bits `0..d-1`) in a binary tree. -/
def Tree2.get {α : Type} (dflt : α) : Tree2 α → ℕ → α
  | .leaf x, _ => x
  | .node l r, idx => if idx % 2 == 0 then l.get dflt (idx / 2) else r.get dflt (idx / 2)

/-- Functional update at slot `idx` in a binary tree. -/
def Tree2.set {α : Type} (v : α) : Tree2 α → ℕ → Tree2 α
  | .leaf _, _ => .leaf v
  | .node l r, idx =>
    if idx % 2 == 0 then .node (l.set v (idx / 2)) r else .node l (r.set v (idx / 2))

/-- Predicate asserting a `Tree2` is a complete binary tree of exact depth `d`. -/
def Tree2.HasDepth {α : Type} : ℕ → Tree2 α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

private lemma Tree2.hasDepth_mkConst {α : Type} (x : α) (d : ℕ) : (Tree2.mkConst x d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma Tree2.hasDepth_set {α : Type} {d : ℕ} {t : Tree2 α} (ht : t.HasDepth d)
    (v : α) (idx : ℕ) : (t.set v idx).HasDepth d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      dsimp only [Tree2.set]
      split_ifs
      · exact ⟨ih hl _, hr⟩
      · exact ⟨hl, ih hr _⟩

private lemma Tree2.get_set {α : Type} {d : ℕ} {t : Tree2 α} (ht : t.HasDepth d)
    (dflt v : α) {i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.set v i).get dflt j = if i = j then v else t.get dflt j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf _ =>
      have hij : i = j := by omega
      simp [Tree2.set, Tree2.get, hij]
    | node _ _ => exact ht.elim
  | succ d ih =>
    cases t with
    | leaf _ => exact ht.elim
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      have hi2 : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hj2 : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
      rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi <;>
        rcases Nat.mod_two_eq_zero_or_one j with hmj | hmj
      · simp only [Tree2.set, Tree2.get, hmi, hmj, beq_self_eq_true, ↓reduceIte]
        rw [ih hl hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]
      · have hne : i ≠ j := by omega
        simp [Tree2.set, Tree2.get, hmi, hmj, hne]
      · have hne : i ≠ j := by omega
        simp [Tree2.set, Tree2.get, hmi, hmj, hne]
      · simp only [Tree2.set, Tree2.get, hmi, hmj, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        rw [ih hr hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]

/-- Base `2^20 = 1,048,576` used for carry-free line-load accumulation. -/
def laneBase : ℕ := 1048576

/-- Precomputed per-line verification record stored in the 2-level binary line table. -/
structure LineInfo where
  /-- Packed canonical line code `256 * u + v`. -/
  code : ℕ
  /-- 256-bit parity vector `{u, v, u ^^^ v}`. -/
  tri : Par8
  /-- `true` iff this commuting line has quantum sign `-1`. -/
  isNeg : Bool
  /-- Carry-free base-`2^20` lane weight `laneBase ^ idx`. -/
  pow20 : ℕ

/-- Sentinel line record for out-of-range table slots. -/
def badLine : LineInfo := ⟨0, Par8.zero, false, 0⟩

/-- Validity predicate for one canonical sorted line code `code = 256 * u + v` in `cfg 4 mask`. -/
def lineCodeOk (mask prev code : ℕ) : Bool :=
  let u := code / 256
  let v := code % 256
  let w := u ^^^ v
  (prev < code) && (0 < u) && (u < v) && (v < w) && (w < 256) &&
    bitAt mask u && bitAt mask v && bitAt mask w && comm4 u v

/-- Build the `LineInfo` record for canonical code `code` at global index `idx`. -/
def mkLineInfo (idx code : ℕ) : LineInfo :=
  let u := code / 256
  let v := code % 256
  ⟨code, Par8.tri u v (u ^^^ v), lineNeg4 u v, laneBase ^ idx⟩

private def buildChunk64Go (mask baseIdx : ℕ) (xs : List ℕ) (i : ℕ) (ok : Bool)
    (pr : ℕ) (t : Tree2 LineInfo) : Bool × ℕ × Tree2 LineInfo :=
  match xs with
  | [] => (ok, pr, t)
  | code :: rest =>
    let good := ok && lineCodeOk mask pr code
    buildChunk64Go mask baseIdx rest (i + 1) good code (t.set (mkLineInfo (baseIdx + i) code) i)

/-- Build a depth-6 `Tree2` (`64` slots) for one chunk of `≤ 64` line codes. -/
def buildChunk64 (mask baseIdx : ℕ) (ch : List ℕ) (prev : ℕ) : Bool × ℕ × Tree2 LineInfo :=
  buildChunk64Go mask baseIdx ch 0 true prev (Tree2.mkConst badLine 6)

private def buildLineTableGo (mask : ℕ) (cs : List (List ℕ)) (ci count : ℕ) (ok : Bool)
    (pr : ℕ) (top : Tree2 (Tree2 LineInfo)) : Bool × ℕ × Tree2 (Tree2 LineInfo) :=
  match cs with
  | [] => (ok, count, top)
  | ch :: rest =>
    let lenOk := decide (ci < 32 ∧ (ch.length = 64 ∨ (rest.isEmpty && ch.length ≤ 64)))
    let (cok, pr', sub) := buildChunk64 mask (ci * 64) ch pr
    buildLineTableGo mask rest (ci + 1) (count + ch.length) (ok && lenOk && cok) pr' (top.set sub ci)

/-- Build the 2-level binary line table (`≤ 32` chunks of `≤ 64` lines, total `≤ 2,048` lines). -/
def buildLineTable (mask : ℕ) (chunks : List (List ℕ)) :
    Bool × ℕ × Tree2 (Tree2 LineInfo) :=
  buildLineTableGo mask chunks 0 0 true 0 (Tree2.mkConst (Tree2.mkConst badLine 6) 5)

/-- Lookup line `idx` in the 2-level binary line table (`64` slots per chunk). -/
def getLine (lt : Tree2 (Tree2 LineInfo)) (idx : ℕ) : LineInfo :=
  (lt.get (Tree2.mkConst badLine 6) (idx / 64)).get badLine (idx % 64)

private lemma buildLineTable_go_false (mask : ℕ) (cs : List (List ℕ)) (ci count pr : ℕ)
    (top : Tree2 (Tree2 LineInfo)) :
    (buildLineTableGo mask cs ci count false pr top).1 = false := by
  induction cs generalizing ci count pr top with
  | nil => rfl
  | cons _ _ ih => simp only [buildLineTableGo, Bool.false_and]; exact ih ..

private lemma buildChunk64_go_spec (mask baseIdx : ℕ) (xs : List ℕ) (i : ℕ) (ok : Bool)
    (pr : ℕ) (t : Tree2 LineInfo) (ht : t.HasDepth 6) (hilen : i + xs.length ≤ 64) :
    (buildChunk64Go mask baseIdx xs i ok pr t).2.2.HasDepth 6 ∧
    ((buildChunk64Go mask baseIdx xs i ok pr t).1 = true →
      ok = true ∧
      (∀ k (hk : k < xs.length),
        lineCodeOk mask (if k = 0 then pr else xs[k - 1]'(by omega)) xs[k] = true ∧
        (buildChunk64Go mask baseIdx xs i ok pr t).2.2.get badLine (i + k) =
          mkLineInfo (baseIdx + (i + k)) xs[k]) ∧
      (∀ j < i, (buildChunk64Go mask baseIdx xs i ok pr t).2.2.get badLine j = t.get badLine j) ∧
      (xs = [] → (buildChunk64Go mask baseIdx xs i ok pr t).2.1 = pr) ∧
      (∀ _hne : xs ≠ [],
        (buildChunk64Go mask baseIdx xs i ok pr t).2.1 = xs[xs.length - 1]'(by cases xs <;> simp_all))) := by
  induction xs generalizing i ok pr t with
  | nil =>
    refine ⟨ht, fun hok =>
      ⟨hok, fun k hk => by simp at hk, fun _ _ => rfl, fun _ => rfl, fun h => (h rfl).elim⟩⟩
  | cons code rest ih =>
    dsimp only [buildChunk64Go]
    have hlen' : i + 1 + rest.length ≤ 64 := by simp at hilen; omega
    have hi64 : i < 2 ^ 6 := by simp at hilen; omega
    have ht' : (t.set (mkLineInfo (baseIdx + i) code) i).HasDepth 6 := Tree2.hasDepth_set ht _ _
    obtain ⟨hd, hspec⟩ := ih (i + 1) (ok && lineCodeOk mask pr code) code _ ht' hlen'
    refine ⟨hd, fun hres => ?_⟩
    obtain ⟨hok', hrest, hpres, hnil, hlast⟩ := hspec hres
    rw [Bool.and_eq_true] at hok'
    refine ⟨hok'.1, ?_, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [↓reduceIte, List.getElem_cons_zero, add_zero]
        refine ⟨hok'.2, ?_⟩
        rw [hpres i (by omega), Tree2.get_set ht badLine _ hi64 hi64, ite_eq_left rfl]
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        obtain ⟨hck, hget⟩ := hrest k' hk'
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hget
        cases k' with
        | zero => simpa using ⟨hck, hget⟩
        | succ k'' => simpa using ⟨hck, hget⟩
    · intro j hj
      have hj64 : j < 2 ^ 6 := by omega
      have hne : i ≠ j := by omega
      rw [hpres j (by omega), Tree2.get_set ht badLine _ hi64 hj64, ite_eq_right hne]
    · intro h; cases h
    · intro _
      cases rest with
      | nil => simpa using hnil rfl
      | cons c2 r2 => simpa using hlast (by simp)

private lemma buildLineTable_go_spec (mask : ℕ) (cs : List (List ℕ)) (ci count : ℕ)
    (ok : Bool) (pr : ℕ) (top : Tree2 (Tree2 LineInfo))
    (htop : top.HasDepth 5) (hcnt : count = ci * 64)
    (hres : (buildLineTableGo mask cs ci count ok pr top).1 = true) :
    ok = true ∧
    (buildLineTableGo mask cs ci count ok pr top).2.1 = ci * 64 + cs.flatten.length ∧
    cs.flatten.length ≤ cs.length * 64 ∧
    (∀ k (hk : k < cs.flatten.length),
      lineCodeOk mask (if k = 0 then pr else cs.flatten[k - 1]'(by omega)) cs.flatten[k] = true ∧
      getLine (buildLineTableGo mask cs ci count ok pr top).2.2 (ci * 64 + k) =
        mkLineInfo (ci * 64 + k) cs.flatten[k]) ∧
    (∀ c < ci,
      (buildLineTableGo mask cs ci count ok pr top).2.2.get (Tree2.mkConst badLine 6) c =
        top.get (Tree2.mkConst badLine 6) c) := by
  induction cs generalizing ci count ok pr top with
  | nil =>
    dsimp only [buildLineTableGo] at hres ⊢
    exact ⟨hres, by simp [hcnt], by simp, fun k hk => by simp at hk, fun _ _ => rfl⟩
  | cons ch rest ih =>
    dsimp only [buildLineTableGo] at hres ⊢
    have hstep : (ok && decide (ci < 32 ∧ (ch.length = 64 ∨ (rest.isEmpty && ch.length ≤ 64))) &&
        (buildChunk64 mask (ci * 64) ch pr).1) = true := by
      by_contra h
      have hf := Bool.eq_false_iff.mpr h
      rw [hf, buildLineTable_go_false] at hres
      exact Bool.false_ne_true hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    obtain ⟨⟨hok, hci32, hlen⟩, hcok⟩ := hstep
    have hch_le : ch.length ≤ 64 := by
      rcases hlen with h | h
      · omega
      · simp at h; exact h.2
    have hci_pow : ci < 2 ^ 5 := by omega
    obtain ⟨_, hchSpec⟩ := buildChunk64_go_spec mask (ci * 64) ch 0 true pr
      (Tree2.mkConst badLine 6) (Tree2.hasDepth_mkConst badLine 6) (by omega)
    obtain ⟨_, hch_codes, _, _, hch_last⟩ := hchSpec hcok
    rcases hlen with hch64 | hlast_ch
    · have htop' : (top.set (buildChunk64 mask (ci * 64) ch pr).2.2 ci).HasDepth 5 :=
        Tree2.hasDepth_set htop _ _
      have hcnt' : count + ch.length = (ci + 1) * 64 := by omega
      obtain ⟨_, htot, hflt_le, hrest_codes, hpres⟩ :=
        ih (ci + 1) (count + ch.length) _ (buildChunk64 mask (ci * 64) ch pr).2.1
          (top.set (buildChunk64 mask (ci * 64) ch pr).2.2 ci) htop' hcnt' hres
      refine ⟨hok, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]
        rw [htot, hch64]; ring
      · simp only [List.flatten_cons, List.length_append, List.length_cons]
        omega
      · intro k hk
        simp only [List.flatten_cons] at hk ⊢
        by_cases hkc : k < ch.length
        · obtain ⟨hck, hget⟩ := hch_codes k hkc
          have hge1 : (ch ++ rest.flatten)[k] = ch[k] := List.getElem_append_left hkc
          rw [hge1]
          refine ⟨?_, ?_⟩
          · cases k with
            | zero => simpa using hck
            | succ k' =>
              have hge0 : (ch ++ rest.flatten)[k']'(by simp at hk; omega) = ch[k']'(by omega) :=
                List.getElem_append_left (by omega)
              simpa [hge0] using hck
          · unfold getLine
            have hdiv : (ci * 64 + k) / 64 = ci := by omega
            have hmod : (ci * 64 + k) % 64 = k := by omega
            rw [hdiv, hmod, hpres ci (by omega), Tree2.get_set htop _ _ hci_pow hci_pow, ite_eq_left rfl]
            simpa [buildChunk64] using hget
        · have hk' : k - ch.length < rest.flatten.length := by rw [List.length_append] at hk; omega
          obtain ⟨hck, hget⟩ := hrest_codes (k - ch.length) hk'
          have hge1 : (ch ++ rest.flatten)[k] = rest.flatten[k - ch.length] :=
            List.getElem_append_right (by omega)
          have hidx_eq : (ci + 1) * 64 + (k - ch.length) = ci * 64 + k := by omega
          rw [hidx_eq] at hget
          rw [hge1]
          refine ⟨?_, hget⟩
          have hk_ne0 : k ≠ 0 := by omega
          simp only [hk_ne0, ↓reduceIte]
          by_cases hk0 : k - ch.length = 0
          · have hch_ne : ch ≠ [] := by intro h; rw [h] at hch64; simp at hch64
            have hpr_eq : (buildChunk64 mask (ci * 64) ch pr).2.1 = ch[ch.length - 1]'(by omega) :=
              hch_last hch_ne
            have hge0 : (ch ++ rest.flatten)[k - 1]'(by omega) = ch[ch.length - 1]'(by omega) := by
              rw [List.getElem_append_left (by omega)]; congr 1; omega
            rw [ite_eq_left hk0, hpr_eq] at hck
            rwa [hge0]
          · have hge0 : (ch ++ rest.flatten)[k - 1]'(by omega) =
                rest.flatten[k - ch.length - 1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            rw [ite_eq_right hk0] at hck
            rwa [hge0]
      · intro c hc
        have hc32 : c < 2 ^ 5 := by omega
        have hne : ci ≠ c := by omega
        rw [hpres c (by omega), Tree2.get_set htop _ _ hci_pow hc32, ite_eq_right hne]
    · simp only [List.isEmpty_iff] at hlast_ch
      rcases hlast_ch with ⟨rfl, _⟩
      dsimp only [buildLineTableGo] at hres ⊢
      refine ⟨hok, by simp [hcnt], by simp; omega, ?_, ?_⟩
      · intro k hk
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hk ⊢
        obtain ⟨hck, hget⟩ := hch_codes k hk
        refine ⟨hck, ?_⟩
        unfold getLine
        have hdiv : (ci * 64 + k) / 64 = ci := by omega
        have hmod : (ci * 64 + k) % 64 = k := by omega
        rw [hdiv, hmod, Tree2.get_set htop _ _ hci_pow hci_pow, ite_eq_left rfl]
        simpa [buildChunk64] using hget
      · intro c hc
        have hc32 : c < 2 ^ 5 := by omega
        have hne : ci ≠ c := by omega
        rw [Tree2.get_set htop _ _ hci_pow hc32, ite_eq_right hne]

/-! ### Part 3. Carry-Free Base-`2^20` Capacity Verification & Circuit Checker -/

private def checkCircGo (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo)) (es : List ℕ)
    (ok : Bool) (pm : Par8) (np : Bool) (im : ℕ) : Bool × ℕ :=
  match es with
  | [] => (ok && pm.isZero && np, im)
  | idx :: rest =>
    let info := getLine lt idx
    checkCircGo numLines lt rest (ok && decide (idx < numLines)) (pm.xor info.tri)
      (np ^^ info.isNeg) (im + info.pow20)

/-- Check one negative `GF(2)` parity circuit `edges` against line table `lt` (`numLines` valid lines).
    Returns `(ok, incMask)` where `incMask = ∑_{idx ∈ edges} laneBase ^ idx`. -/
def checkCirc (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo)) (edges : List ℕ) : Bool × ℕ :=
  checkCircGo numLines lt edges true Par8.zero false 0

private def checkCertChunkGo (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo))
    (xs : List (ℕ × List ℕ)) (ok : Bool) (sw twi cap : ℕ) : Bool × ℕ × ℕ × ℕ :=
  match xs with
  | [] => (ok, sw, twi, cap)
  | (wt, es) :: rest =>
    let (cok, im) := checkCirc numLines lt es
    checkCertChunkGo numLines lt rest (ok && cok) (sw + wt) (twi + wt * es.length) (cap + wt * im)

/-- Check one chunk of weighted circuits `(wt, edges)`.
    Returns `(ok, sumW, totalWeightedInc, capAcc)`. -/
def checkCertChunk (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo))
    (ch : List (ℕ × List ℕ)) : Bool × ℕ × ℕ × ℕ :=
  checkCertChunkGo numLines lt ch true 0 0 0

/-- Check `n` consecutive base-`2^20` lanes of `cap64` are each `≤ D`. -/
def checkLanes20 (D : ℕ) (cap64 : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (cap64 % laneBase ≤ D) && checkLanes20 D (cap64 / laneBase) n

/-- Check `nChunks` blocks of `64` base-`2^20` lanes of `cap` are each `≤ D`. -/
def checkAllLanes20 (D : ℕ) (cap : ℕ) : ℕ → Bool
  | 0 => true
  | nChunks + 1 =>
    let blk := cap % (laneBase ^ 64)
    checkLanes20 D blk 64 && checkAllLanes20 D (cap / (laneBase ^ 64)) nChunks

private def checkPackingCertGo (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo))
    (cs : List (List (ℕ × List ℕ))) (ok : Bool) (sw twi cap : ℕ) : Bool × ℕ × ℕ × ℕ :=
  match cs with
  | [] => (ok, sw, twi, cap)
  | ch :: rest =>
    let (cok, csw, ctwi, ccap) := checkCertChunk numLines lt ch
    checkPackingCertGo numLines lt rest (ok && cok) (sw + csw) (twi + ctwi) (cap + ccap)

/-- Top-level pure-kernel certificate verifier for a weighted negative-parity-circuit packing on
    `cfg 4 mask` proving `d ≤ (violatedLines (cfg 4 mask) f).card`. -/
def checkPackingCert (mask D sumTarget : ℕ)
    (lChunks : List (List ℕ)) (cChunks : List (List (ℕ × List ℕ))) : Bool :=
  let (lok, numLines, lt) := buildLineTable mask lChunks
  if !lok then false
  else
    let (cok, sw, twi, cap) := checkPackingCertGo numLines lt cChunks true 0 0 0
    cok && (sw == sumTarget) && decide (twi < laneBase) &&
      checkAllLanes20 D cap lChunks.length

private lemma checkLanes20_spec {D cap64 n : ℕ} (h : checkLanes20 D cap64 n = true) :
    ∀ k < n, (cap64 / laneBase ^ k) % laneBase ≤ D := by
  induction n generalizing cap64 with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [checkLanes20, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have := ih h.2 k' (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      exact this

private lemma checkAllLanes20_spec {D cap nChunks : ℕ} (h : checkAllLanes20 D cap nChunks = true) :
    ∀ idx < nChunks * 64, (cap / laneBase ^ idx) % laneBase ≤ D := by
  induction nChunks generalizing cap with
  | zero => intro idx hidx; omega
  | succ nChunks ih =>
    simp only [checkAllLanes20, Bool.and_eq_true] at h
    intro idx hidx
    by_cases h64 : idx < 64
    · have h1 := checkLanes20_spec h.1 idx h64
      have hdvd : laneBase ^ (idx + 1) ∣ laneBase ^ 64 := Nat.pow_dvd_pow laneBase (by omega)
      have hB : 0 < laneBase ^ idx := Nat.pow_pos (by unfold laneBase; omega)
      have hmod_eq : (cap % laneBase ^ 64 / laneBase ^ idx) % laneBase =
          (cap / laneBase ^ idx) % laneBase := by
        obtain ⟨q, hq⟩ := hdvd
        have h64' : laneBase ^ 64 = laneBase ^ idx * (laneBase * q) := by
          rw [hq, Nat.pow_succ]; ring
        have hcap : cap = cap % laneBase ^ 64 +
            laneBase ^ idx * (laneBase * (q * (cap / laneBase ^ 64))) := by
          calc cap = laneBase ^ 64 * (cap / laneBase ^ 64) + cap % laneBase ^ 64 :=
                (Nat.div_add_mod cap (laneBase ^ 64)).symm
            _ = (laneBase ^ idx * (laneBase * q)) * (cap / laneBase ^ 64) + cap % laneBase ^ 64 := by
                rw [h64']
            _ = cap % laneBase ^ 64 + laneBase ^ idx * (laneBase * (q * (cap / laneBase ^ 64))) := by
                ring
        have hdiv : cap / laneBase ^ idx =
            (cap % laneBase ^ 64) / laneBase ^ idx + laneBase * (q * (cap / laneBase ^ 64)) := by
          conv_lhs => rw [hcap]
          rw [Nat.add_mul_div_left _ _ hB]
        rw [hdiv, Nat.add_mul_mod_self_left]
      rwa [hmod_eq] at h1
    · have h1 := ih h.2 (idx - 64) (by omega)
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at h1
      have heq : 64 + (idx - 64) = idx := by omega
      rwa [heq] at h1

private lemma sum_lt_pow_of_lt {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (j : ℕ)
    (hf : ∀ i < j, f i < B) :
    ∑ i ∈ Finset.range j, f i * B ^ i < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hlow := ih fun i hi => hf i (by omega)
    have hfj : f j ≤ B - 1 := Nat.le_sub_one_of_lt (hf j (by omega))
    have hmul : f j * B ^ j ≤ (B - 1) * B ^ j := Nat.mul_le_mul_right _ hfj
    have hpow : B ^ (j + 1) = B ^ j + (B - 1) * B ^ j := by
      rw [Nat.pow_succ']
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hB) with ⟨b, rfl⟩
      simp [Nat.succ_mul]; ring
    omega

private lemma base_digit_eq {B M j : ℕ} (hB : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ i < M, f i < B) (hj : j < M) :
    ((∑ i ∈ Finset.range M, f i * B ^ i) / B ^ j) % B = f j := by
  have hsplit : Finset.range M =
      Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) M) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hd1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ico (j + 1) M) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2
    omega
  have hd2 : Disjoint ({j} : Finset ℕ) (Finset.Ico (j + 1) M) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hlow : ∑ i ∈ Finset.range j, f i * B ^ i < B ^ j :=
    sum_lt_pow_of_lt hB f j (fun i hi => hf i (by omega))
  have hhigh : ∑ i ∈ Finset.Ico (j + 1) M, f i * B ^ i =
      B ^ j * (B * ∑ i ∈ Finset.Ico (j + 1) M, f i * B ^ (i - (j + 1))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hp : B ^ j * B * B ^ (i - (j + 1)) = B ^ i := by
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    calc f i * B ^ i = f i * (B ^ j * B * B ^ (i - (j + 1))) := by rw [hp]
      _ = B ^ j * B * (f i * B ^ (i - (j + 1))) := by ring
  rw [hhigh]
  have hcomb : (∑ i ∈ Finset.range j, f i * B ^ i) +
      (f j * B ^ j + B ^ j * (B * ∑ i ∈ Finset.Ico (j + 1) M, f i * B ^ (i - (j + 1)))) =
      (∑ i ∈ Finset.range j, f i * B ^ i) +
      B ^ j * (f j + B * ∑ i ∈ Finset.Ico (j + 1) M, f i * B ^ (i - (j + 1))) := by ring
  rw [hcomb, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j hj)]

/-! ### Part 4. Soundness of Negative-Parity-Circuit Packings -/

/-- Canonical context `Finset (Pt 4)` associated to packed code `code = 256 * u + v`. -/
def lineOfCode (code : ℕ) : Finset (Pt 4) :=
  lineOf (ptOfCode 4 (code / 256), ptOfCode 4 (code % 256))

private lemma lineOfCode_inj {c1 c2 : ℕ}
    (h1 : 0 < c1 / 256 ∧ c1 / 256 < c1 % 256 ∧ c1 % 256 < (c1 / 256) ^^^ (c1 % 256) ∧
      (c1 / 256) ^^^ (c1 % 256) < 256)
    (h2 : 0 < c2 / 256 ∧ c2 / 256 < c2 % 256 ∧ c2 % 256 < (c2 / 256) ^^^ (c2 % 256) ∧
      (c2 / 256) ^^^ (c2 % 256) < 256)
    (heq : lineOfCode c1 = lineOfCode c2) : c1 = c2 := by
  set u1 := c1 / 256; set v1 := c1 % 256; set w1 := u1 ^^^ v1
  set u2 := c2 / 256; set v2 := c2 % 256; set w2 := u2 ^^^ v2
  have h1u : u1 < 256 := by omega
  have h1v : v1 < 256 := by omega
  have h1w : w1 < 256 := h1.2.2.2
  have h2u : u2 < 256 := by omega
  have h2v : v2 < 256 := by omega
  have h2w : w2 < 256 := h2.2.2.2
  have hset : ({u1, v1, w1} : Finset ℕ) = {u2, v2, w2} := by
    ext x
    constructor
    · intro hx
      have hmem : ptOfCode 4 x ∈ lineOfCode c1 := by
        simp only [lineOfCode, lineOf, ← ptOfCode_xor, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp [u1, v1, w1]
      rw [heq] at hmem
      simp only [lineOfCode, lineOf, ← ptOfCode_xor, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      have hx256 : x < 256 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      rcases hmem with h | h | h
      · exact Or.inl (ptOfCode_inj (N := 4) hx256 h2u h)
      · exact Or.inr (Or.inl (ptOfCode_inj (N := 4) hx256 h2v h))
      · exact Or.inr (Or.inr (ptOfCode_inj (N := 4) hx256 h2w h))
    · intro hx
      have hmem : ptOfCode 4 x ∈ lineOfCode c2 := by
        simp only [lineOfCode, lineOf, ← ptOfCode_xor, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp [u2, v2, w2]
      rw [← heq] at hmem
      simp only [lineOfCode, lineOf, ← ptOfCode_xor, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      have hx256 : x < 256 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      rcases hmem with h | h | h
      · exact Or.inl (ptOfCode_inj (N := 4) hx256 h1u h)
      · exact Or.inr (Or.inl (ptOfCode_inj (N := 4) hx256 h1v h))
      · exact Or.inr (Or.inr (ptOfCode_inj (N := 4) hx256 h1w h))
  have hm1 : u1 ∈ ({u2, v2, w2} : Finset ℕ) := hset ▸ by simp
  have hm2 : u2 ∈ ({u1, v1, w1} : Finset ℕ) := hset.symm ▸ by simp
  have hu : u1 = u2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    omega
  have hmv1 : v1 ∈ ({u2, v2, w2} : Finset ℕ) := hset ▸ by simp
  have hmv2 : v2 ∈ ({u1, v1, w1} : Finset ℕ) := hset.symm ▸ by simp
  have hv : v1 = v2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmv1 hmv2
    omega
  omega

private lemma lineCodeOk_props {mask prev code : ℕ} (h : lineCodeOk mask prev code = true) :
    prev < code ∧
    0 < code / 256 ∧ code / 256 < code % 256 ∧
    code % 256 < (code / 256) ^^^ (code % 256) ∧
    (code / 256) ^^^ (code % 256) < 256 ∧
    ptOfCode 4 (code / 256) ∈ cfg 4 mask ∧
    ptOfCode 4 (code % 256) ∈ cfg 4 mask ∧
    ptOfCode 4 (code / 256) + ptOfCode 4 (code % 256) ∈ cfg 4 mask ∧
    symp (ptOfCode 4 (code / 256)) (ptOfCode 4 (code % 256)) = 0 ∧
    comm4 (code / 256) (code % 256) = true := by
  simp only [lineCodeOk, Bool.and_eq_true, decide_eq_true_eq, bitAt_eq_testBit] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpr, h0u⟩, huv⟩, hvw⟩, hw256⟩, hmu⟩, hmv⟩, hmw⟩, hcm⟩ := h
  have hu256 : code / 256 < 256 := by omega
  have hv256 : code % 256 < 256 := by omega
  refine ⟨hpr, h0u, huv, hvw, hw256,
    (ptOfCode_mem_cfg hu256).mpr hmu,
    (ptOfCode_mem_cfg hv256).mpr hmv,
    ?_, (symp_ptOfCode_eq_zero 4 _ _).mpr (by rwa [← comm4_eq]), hcm⟩
  rw [← ptOfCode_xor]
  exact (ptOfCode_mem_cfg hw256).mpr hmw

private lemma strictInc_of_step {xs : List ℕ}
    (hstep : ∀ k (hk : k < xs.length), k ≠ 0 → xs[k - 1]'(by omega) < xs[k]) :
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hlt := hstep (j + 1) hj (by omega)
    by_cases hij' : i < j
    · exact lt_trans (ih (by omega) hij') (by simpa using hlt)
    · have : i = j := by omega
      subst this; simpa using hlt

private lemma checkCirc_go_spec (mask : ℕ) (lines : List ℕ) (lt : Tree2 (Tree2 LineInfo))
    (hLines : ∀ idx (hidx : idx < lines.length),
      lineCodeOk mask (if idx = 0 then 0 else lines[idx - 1]'(by omega)) lines[idx] = true ∧
      getLine lt idx = mkLineInfo idx lines[idx])
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ cfg 4 mask, f u = 1 ∨ f u = -1)
    (es : List ℕ) (ok : Bool) (pm : Par8) (np : Bool) (im : ℕ) :
    (checkCircGo lines.length lt es ok pm np im).1 = true →
    ok = true ∧
    (∀ idx ∈ es, idx < lines.length) ∧
    (checkCircGo lines.length lt es ok pm np im).2 =
      im + ∑ idx ∈ Finset.range lines.length, es.count idx * laneBase ^ idx ∧
    ((∀ idx ∈ es, ∀ hidx : idx < lines.length,
        lineOfCode lines[idx] ∉ violatedLines (cfg 4 mask) f) →
      parProd f pm = if np = true then (1 : ℝ) else (-1 : ℝ)) := by
  induction es generalizing ok pm np im with
  | nil =>
    intro hres
    simp only [checkCircGo, Bool.and_eq_true] at hres
    refine ⟨hres.1.1, (fun _ h => nomatch h), by simp [checkCircGo], fun _ => ?_⟩
    rw [parProd_of_isZero f hres.1.2, hres.2]
    rfl
  | cons idx rest ih =>
    intro hres
    dsimp only [checkCircGo] at hres ⊢
    obtain ⟨hok', hmem', him', hpar'⟩ := ih (ok && decide (idx < lines.length))
      (pm.xor (getLine lt idx).tri) (np ^^ (getLine lt idx).isNeg)
      (im + (getLine lt idx).pow20) hres
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨hok, hidx⟩ := hok'
    obtain ⟨hlok, hget⟩ := hLines idx hidx
    refine ⟨hok, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact hidx
      · exact hmem' j hjr
    · rw [him', hget, mkLineInfo]
      have hcnt : ∑ j ∈ Finset.range lines.length, (idx :: rest).count j * laneBase ^ j =
          laneBase ^ idx + ∑ j ∈ Finset.range lines.length, rest.count j * laneBase ^ j := by
        have hstep : ∀ j ∈ Finset.range lines.length,
            (idx :: rest).count j * laneBase ^ j =
            (if idx = j then laneBase ^ idx else 0) + rest.count j * laneBase ^ j := by
          intro j _
          rw [List.count_cons]
          by_cases hji : idx = j
          · subst hji; simp [add_mul, add_comm]
          · have hneq : (idx == j) = false := beq_eq_false_iff_ne.mpr hji
            simp [hji, hneq]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_range.mpr hidx)]
      rw [hcnt]; ring
    · intro hnoviol
      have hnv_idx : lineOfCode lines[idx] ∉ violatedLines (cfg 4 mask) f :=
        hnoviol idx (List.mem_cons_self ..) hidx
      have hnv_rest : ∀ j ∈ rest, ∀ hj : j < lines.length,
          lineOfCode lines[j] ∉ violatedLines (cfg 4 mask) f :=
        fun j hj hjlt => hnoviol j (List.mem_cons_of_mem idx hj) hjlt
      have hih := hpar' hnv_rest
      rw [hget, mkLineInfo] at hih
      obtain ⟨_, _, huv, hvw, hw256, hmu, hmv, hmw, hsymp, hcm⟩ := lineCodeOk_props hlok
      set u := lines[idx] / 256
      set v := lines[idx] % 256
      set w := u ^^^ v
      have hu256 : u < 256 := by omega
      have hv256 : v < 256 := by omega
      have hfw_eq : ptOfCode 4 w = ptOfCode 4 u + ptOfCode 4 v := ptOfCode_xor 4 u v
      have hsat : f (ptOfCode 4 u) * f (ptOfCode 4 v) * f (ptOfCode 4 w) =
          lineSign (ptOfCode 4 u) (ptOfCode 4 v) := by
        by_contra hbad
        apply hnv_idx
        rw [hfw_eq] at hbad
        exact Finset.mem_image.mpr ⟨(ptOfCode 4 u, ptOfCode 4 v),
          Finset.mem_filter.mpr ⟨mem_flags.mpr ⟨hmu, hmv, hmw, hsymp⟩, hbad⟩, rfl⟩
      rw [lineSign_eq_of_comm4 hcm] at hsat
      rw [parProd_xor_tri f pm hu256 hv256 hw256 (hf _ hmu) (hf _ hmv)
        (by rw [hfw_eq]; exact hf _ hmw), hsat] at hih
      cases np <;> cases hln : lineNeg4 u v <;> simp [hln] at hih ⊢ <;> linarith

private lemma checkCirc_forces_violation (mask : ℕ) (lines : List ℕ) (lt : Tree2 (Tree2 LineInfo))
    (hLines : ∀ idx (hidx : idx < lines.length),
      lineCodeOk mask (if idx = 0 then 0 else lines[idx - 1]'(by omega)) lines[idx] = true ∧
      getLine lt idx = mkLineInfo idx lines[idx])
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ cfg 4 mask, f u = 1 ∨ f u = -1)
    (es : List ℕ) (hok : (checkCirc lines.length lt es).1 = true) :
    (∀ idx ∈ es, idx < lines.length) ∧
    (checkCirc lines.length lt es).2 =
      ∑ idx ∈ Finset.range lines.length, es.count idx * laneBase ^ idx ∧
    ∃ idx ∈ es, ∃ hidx : idx < lines.length,
      lineOfCode lines[idx] ∈ violatedLines (cfg 4 mask) f := by
  obtain ⟨_, hmem, him, hpar⟩ :=
    checkCirc_go_spec mask lines lt hLines f hf es true Par8.zero false 0 hok
  refine ⟨hmem, by simpa [checkCirc] using him, ?_⟩
  by_contra hall
  push Not at hall
  have h1 := hpar hall
  rw [parProd_zero] at h1
  norm_num at h1

private lemma checkCertChunk_go_spec (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo))
    (xs : List (ℕ × List ℕ)) (ok : Bool) (sw twi cap : ℕ) :
    (checkCertChunkGo numLines lt xs ok sw twi cap).1 = true →
    ok = true ∧
    (∀ e ∈ xs, (checkCirc numLines lt e.2).1 = true) ∧
    (checkCertChunkGo numLines lt xs ok sw twi cap).2.1 = sw + (xs.map Prod.fst).sum ∧
    (checkCertChunkGo numLines lt xs ok sw twi cap).2.2.1 =
      twi + (xs.map fun e => e.1 * e.2.length).sum ∧
    (checkCertChunkGo numLines lt xs ok sw twi cap).2.2.2 =
      cap + (xs.map fun e => e.1 * (checkCirc numLines lt e.2).2).sum := by
  induction xs generalizing ok sw twi cap with
  | nil =>
    intro hres
    exact ⟨hres, (fun _ h => nomatch h), by simp [checkCertChunkGo],
      by simp [checkCertChunkGo], by simp [checkCertChunkGo]⟩
  | cons hd rest ih =>
    intro hres
    rcases hd with ⟨wt, es⟩
    dsimp only [checkCertChunkGo] at hres ⊢
    obtain ⟨hok', hall, hsw, htwi, hcap⟩ := ih (ok && (checkCirc numLines lt es).1)
      (sw + wt) (twi + wt * es.length) (cap + wt * (checkCirc numLines lt es).2) hres
    rw [Bool.and_eq_true] at hok'
    refine ⟨hok'.1, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | her
      · exact hok'.2
      · exact hall e her
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega

private lemma checkPacking_go_spec (numLines : ℕ) (lt : Tree2 (Tree2 LineInfo))
    (cs : List (List (ℕ × List ℕ))) (ok : Bool) (sw twi cap : ℕ) :
    (checkPackingCertGo numLines lt cs ok sw twi cap).1 = true →
    ok = true ∧
    (∀ e ∈ cs.flatten, (checkCirc numLines lt e.2).1 = true) ∧
    (checkPackingCertGo numLines lt cs ok sw twi cap).2.1 = sw + (cs.flatten.map Prod.fst).sum ∧
    (checkPackingCertGo numLines lt cs ok sw twi cap).2.2.1 =
      twi + (cs.flatten.map fun e => e.1 * e.2.length).sum ∧
    (checkPackingCertGo numLines lt cs ok sw twi cap).2.2.2 =
      cap + (cs.flatten.map fun e => e.1 * (checkCirc numLines lt e.2).2).sum := by
  induction cs generalizing ok sw twi cap with
  | nil =>
    intro hres
    exact ⟨hres, (fun _ h => by simp at h), by simp [checkPackingCertGo],
      by simp [checkPackingCertGo], by simp [checkPackingCertGo]⟩
  | cons ch rest ih =>
    intro hres
    dsimp only [checkPackingCertGo] at hres ⊢
    obtain ⟨hok', hall_r, hsw_r, htwi_r, hcap_r⟩ := ih
      (ok && (checkCertChunk numLines lt ch).1)
      (sw + (checkCertChunk numLines lt ch).2.1)
      (twi + (checkCertChunk numLines lt ch).2.2.1)
      (cap + (checkCertChunk numLines lt ch).2.2.2) hres
    rw [Bool.and_eq_true] at hok'
    obtain ⟨_, hall_c, hsw_c, htwi_c, hcap_c⟩ :=
      checkCertChunk_go_spec numLines lt ch true 0 0 0 hok'.2
    simp only [zero_add] at hsw_c htwi_c hcap_c
    change (checkCertChunk numLines lt ch).2.1 = _ at hsw_c
    change (checkCertChunk numLines lt ch).2.2.1 = _ at htwi_c
    change (checkCertChunk numLines lt ch).2.2.2 = _ at hcap_c
    refine ⟨hok'.1, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [List.flatten_cons, List.mem_append] at he
      rcases he with hc | hr
      · exact hall_c e hc
      · exact hall_r e hr
    · simp only [List.flatten_cons, List.map_append, List.sum_append]
      rw [hsw_r, hsw_c]; ring
    · simp only [List.flatten_cons, List.map_append, List.sum_append]
      rw [htwi_r, htwi_c]; ring
    · simp only [List.flatten_cons, List.map_append, List.sum_append]
      rw [hcap_r, hcap_c]; ring

private lemma list_sum_count_le_len (L : List (ℕ × List ℕ)) (idx : ℕ) :
    (L.map fun e => e.1 * e.2.count idx).sum ≤ (L.map fun e => e.1 * e.2.length).sum := by
  induction L with
  | nil => simp
  | cons hd rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hc : hd.2.count idx ≤ hd.2.length := List.count_le_length
    have hm : hd.1 * hd.2.count idx ≤ hd.1 * hd.2.length := Nat.mul_le_mul_left _ hc
    omega

/-- **General `GF(2)` Negative-Parity-Circuit Packing Lower Bound:**
    If `checkPackingCert mask D sumTarget lChunks cChunks = true` and `D * (d - 1) < sumTarget`,
    then EVERY `±1` assignment `f` on `cfg 4 mask` violates at least `d` contexts! -/
theorem parity_circuit_packing_lower_bound (mask D sumTarget d : ℕ)
    (lChunks : List (List ℕ)) (cChunks : List (List (ℕ × List ℕ)))
    (hok : checkPackingCert mask D sumTarget lChunks cChunks = true)
    (hstrict : D * (d - 1) < sumTarget)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ cfg 4 mask, f u = 1 ∨ f u = -1) :
    d ≤ (violatedLines (cfg 4 mask) f).card := by
  classical
  unfold checkPackingCert at hok
  set ltRes := buildLineTable mask lChunks
  have hlok : ltRes.1 = true := by
    by_cases h : ltRes.1 = true
    · exact h
    · have hf' := Bool.eq_false_iff.mpr h
      simp [ltRes, hf'] at hok
  simp only [hlok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcok, hsw_eq⟩, htwi_lt⟩, hlanes⟩ := hok
  obtain ⟨_, hnum, hflt_le, hLines, _⟩ :=
    buildLineTable_go_spec mask lChunks 0 0 true 0
      (Tree2.mkConst (Tree2.mkConst badLine 6) 5) (Tree2.hasDepth_mkConst _ 5) rfl hlok
  simp only [zero_mul, zero_add] at hnum hLines
  set lines := lChunks.flatten
  have hlt_eq : ltRes.2.1 = lines.length := hnum
  obtain ⟨_, hall_c, hsw, htwi, hcap⟩ :=
    checkPacking_go_spec ltRes.2.1 ltRes.2.2 cChunks true 0 0 0 hcok
  simp only [zero_add] at hsw htwi hcap
  rw [hsw] at hsw_eq
  rw [htwi] at htwi_lt
  -- Define total weighted load on each line index `idx < lines.length`.
  let load : ℕ → ℕ := fun idx => (cChunks.flatten.map fun e => e.1 * e.2.count idx).sum
  have hload_lt : ∀ idx < lines.length, load idx < laneBase := by
    intro idx _
    have hle := list_sum_count_le_len cChunks.flatten idx
    change load idx ≤ (cChunks.flatten.map fun e => e.1 * e.2.length).sum at hle
    omega
  -- Prove `cap = ∑ idx ∈ Finset.range lines.length, load idx * laneBase ^ idx`.
  have hcap_sum :
      (checkPackingCertGo ltRes.2.1 ltRes.2.2 cChunks true 0 0 0).2.2.2 =
        ∑ idx ∈ Finset.range lines.length, load idx * laneBase ^ idx := by
    rw [hcap]
    have hce : ∀ e ∈ cChunks.flatten,
        e.1 * (checkCirc ltRes.2.1 ltRes.2.2 e.2).2 =
        ∑ idx ∈ Finset.range lines.length, (e.1 * e.2.count idx) * laneBase ^ idx := by
      intro e he
      have hc1 := hall_c e he
      rw [hlt_eq] at hc1 ⊢
      obtain ⟨_, him, _⟩ := checkCirc_forces_violation mask lines ltRes.2.2 hLines f hf e.2 hc1
      rw [him, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hlist_sum : ∀ (L : List (ℕ × List ℕ)),
        (∀ e ∈ L, e.1 * (checkCirc ltRes.2.1 ltRes.2.2 e.2).2 =
          ∑ idx ∈ Finset.range lines.length, (e.1 * e.2.count idx) * laneBase ^ idx) →
        (L.map fun e => e.1 * (checkCirc ltRes.2.1 ltRes.2.2 e.2).2).sum =
          ∑ idx ∈ Finset.range lines.length, (L.map fun e => e.1 * e.2.count idx).sum * laneBase ^ idx := by
      intro L hL
      induction L with
      | nil => simp
      | cons hd rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hL hd (List.mem_cons_self ..), ih (fun e he => hL e (List.mem_cons_of_mem _ he)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
    exact hlist_sum cChunks.flatten hce
  -- Extract `load idx ≤ D` for every `idx < lines.length` via carry-free base-`2^20` digit uniqueness.
  have hload_le_D : ∀ idx < lines.length, load idx ≤ D := by
    intro idx hidx
    have hBpos : 0 < laneBase := by unfold laneBase; omega
    have hdig := base_digit_eq hBpos load hload_lt hidx
    have hln := checkAllLanes20_spec hlanes idx (by omega)
    rw [hcap_sum] at hln
    rwa [hdig] at hln
  -- Violated line indices `violIdxs ⊆ Finset.range lines.length`.
  let violIdxs : Finset ℕ := (Finset.range lines.length).filter fun idx =>
    ∃ hidx : idx < lines.length, lineOfCode lines[idx] ∈ violatedLines (cfg 4 mask) f
  have hcirc_le : ∀ e ∈ cChunks.flatten, e.1 ≤ ∑ idx ∈ violIdxs, e.1 * e.2.count idx := by
    intro e he
    have hc1 := hall_c e he
    rw [hlt_eq] at hc1
    obtain ⟨_, _, idx₀, hmem₀, hidx₀, hviol₀⟩ :=
      checkCirc_forces_violation mask lines ltRes.2.2 hLines f hf e.2 hc1
    have hcnt_pos : 1 ≤ e.2.count idx₀ := List.count_pos_iff.mpr hmem₀
    have hidx₀_mem : idx₀ ∈ violIdxs :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx₀, hidx₀, hviol₀⟩
    calc e.1 = e.1 * 1 := (Nat.mul_one _).symm
      _ ≤ e.1 * e.2.count idx₀ := Nat.mul_le_mul_left _ hcnt_pos
      _ ≤ ∑ idx ∈ violIdxs, e.1 * e.2.count idx :=
          Finset.single_le_sum (f := fun idx => e.1 * e.2.count idx)
            (fun _ _ => Nat.zero_le _) hidx₀_mem
  have hsum_le_load : (cChunks.flatten.map Prod.fst).sum ≤ ∑ idx ∈ violIdxs, load idx := by
    have haux : ∀ (L : List (ℕ × List ℕ)),
        (∀ e ∈ L, e.1 ≤ ∑ idx ∈ violIdxs, e.1 * e.2.count idx) →
        (L.map Prod.fst).sum ≤ ∑ idx ∈ violIdxs, (L.map fun e => e.1 * e.2.count idx).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons hd rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hL hd (List.mem_cons_self ..)
        have h2 := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
        have hsplit : ∑ idx ∈ violIdxs, (hd.1 * hd.2.count idx +
            (rest.map fun e => e.1 * e.2.count idx).sum) =
            (∑ idx ∈ violIdxs, hd.1 * hd.2.count idx) +
            ∑ idx ∈ violIdxs, (rest.map fun e => e.1 * e.2.count idx).sum :=
          Finset.sum_add_distrib
        rw [hsplit]; omega
    exact haux cChunks.flatten hcirc_le
  have hload_le_card : ∑ idx ∈ violIdxs, load idx ≤ violIdxs.card * D := by
    calc ∑ idx ∈ violIdxs, load idx
        ≤ ∑ _idx ∈ violIdxs, D :=
          Finset.sum_le_sum fun idx hidx => hload_le_D idx (Finset.mem_range.mp (Finset.mem_filter.mp hidx).1)
      _ = violIdxs.card * D := by rw [Finset.sum_const, smul_eq_mul]
  have hstrict_lines : ∀ i j (hi : i < lines.length) (hj : j < lines.length),
      i < j → lines[i] < lines[j] :=
    strictInc_of_step fun k hk hk0 => by
      have h1 := (hLines k hk).1
      rw [ite_eq_right hk0] at h1
      exact (lineCodeOk_props h1).1
  let mapIdx : ℕ → Finset (Pt 4) := fun idx =>
    if h : idx < lines.length then lineOfCode lines[idx] else ∅
  have hcard_le : violIdxs.card ≤ (violatedLines (cfg 4 mask) f).card := by
    calc violIdxs.card
        = (violIdxs.image mapIdx).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro i hi j hj heq
          have hi' : i < lines.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hj' : j < lines.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          simp only [mapIdx, dite_eq_left hi', dite_eq_left hj'] at heq
          have hp_i := lineCodeOk_props (hLines i hi').1
          have hp_j := lineCodeOk_props (hLines j hj').1
          have hceq : lines[i] = lines[j] :=
            lineOfCode_inj ⟨hp_i.2.1, hp_i.2.2.1, hp_i.2.2.2.1, hp_i.2.2.2.2.1⟩
              ⟨hp_j.2.1, hp_j.2.2.1, hp_j.2.2.2.1, hp_j.2.2.2.2.1⟩ heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd hceq (ne_of_lt (hstrict_lines i j hi' hj' hlt))
          · exact absurd hceq.symm (ne_of_lt (hstrict_lines j i hj' hi' hgt))
      _ ≤ (violatedLines (cfg 4 mask) f).card := by
          refine Finset.card_le_card fun L hL => ?_
          obtain ⟨idx, hidx_mem, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨_, hidx_lt, hviol⟩ := Finset.mem_filter.mp hidx_mem
          simpa [mapIdx, dite_eq_left hidx_lt] using hviol
  have hsum_target : sumTarget ≤ (violatedLines (cfg 4 mask) f).card * D := by
    have hmul : violIdxs.card * D ≤ (violatedLines (cfg 4 mask) f).card * D :=
      Nat.mul_le_mul_right D hcard_le
    omega
  by_contra hlt
  push Not at hlt
  have hle1 : (violatedLines (cfg 4 mask) f).card ≤ d - 1 := by omega
  have hmul2 : (violatedLines (cfg 4 mask) f).card * D ≤ (d - 1) * D :=
    Nat.mul_le_mul_right D hle1
  have hcomm : (d - 1) * D = D * (d - 1) := Nat.mul_comm _ _
  omega

/-! ### Part 5. Kernel-Verified Exact Closures for All Four Open Theorem 25 Configurations -/

private lemma k95_cert_ok :
    checkPackingCert k95Mask 100 5423 k95LineChunks k95CertChunks = true := by decide +kernel

private lemma k103_cert_ok :
    checkPackingCert k103Mask 240 25441 k103LineChunks k103CertChunks = true := by decide +kernel

private lemma sb4flip_cert_ok :
    checkPackingCert sb4FlipMask 360 44010 sb4FlipLineChunks sb4FlipCertChunks = true := by
  decide +kernel

private lemma sb_aug_cert_ok :
    checkPackingCert sbAugMask 240 30254 sbAugLineChunks sbAugCertChunks = true := by decide +kernel

/-- **Theorem 29(a) — Exact Degree of `K_95 = S_B ∩ Q⁺(7,2)` (`95` pts, `635` lines):**
    `d(K_95) = 55` (closing the Theorem 25 bracket `[53, 55]` completely). -/
theorem k95_exact_degree_55 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 k95Mask, f u = 1 ∨ f u = -1) →
      55 ≤ (violatedLines (cfg 4 k95Mask) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines (cfg 4 k95Mask) f).card = 55) :=
  ⟨fun f hf => parity_circuit_packing_lower_bound k95Mask 100 5423 55
      k95LineChunks k95CertChunks k95_cert_ok (by norm_num) f hf,
   k95_bounds_53_55.2⟩

/-- **Theorem 29(b) — Exact Degree of `K_103 = K_95 ∪ red_8(XIXX)` (`103` pts, `759` lines):**
    `d(K_103) = 107` (closing the Theorem 25 bracket `[87, 107]` completely; `+20` jump). -/
theorem k103_exact_degree_107 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 k103Mask, f u = 1 ∨ f u = -1) →
      107 ≤ (violatedLines (cfg 4 k103Mask) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines (cfg 4 k103Mask) f).card = 107) :=
  ⟨fun f hf => parity_circuit_packing_lower_bound k103Mask 240 25441 107
      k103LineChunks k103CertChunks k103_cert_ok (by norm_num) f hf,
   k103_bounds_87_107.2⟩

/-- **Theorem 29(c) — Exact Degree of `S_B^(4)` (`135` pts, `1,063` lines, floor `59`):**
    `d(S_B^(4)) = 123` (closing the Theorem 25 bracket `[112, 123]` completely; `+64` above floor). -/
theorem sb4flip_exact_degree_123 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 sb4FlipMask, f u = 1 ∨ f u = -1) →
      123 ≤ (violatedLines (cfg 4 sb4FlipMask) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines (cfg 4 sb4FlipMask) f).card = 123) :=
  ⟨fun f hf => parity_circuit_packing_lower_bound sb4FlipMask 360 44010 123
      sb4FlipLineChunks sb4FlipCertChunks sb4flip_cert_ok (by norm_num) f hf,
   sb4flip_bounds_112_123.2⟩

/-- **Theorem 29(d) — Exact Degree of Metod Saniga's Augmented Quasi-Quadric `S_B^+`
    (`143` pts, `1,219` lines, floor `95`):**
    `d(S_B^+) = 127` (closing the Theorem 25 bracket `[121, 127]` completely; `+32` above floor). -/
theorem sb_aug_exact_degree_127 :
    (∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 sbAugMask, f u = 1 ∨ f u = -1) →
      127 ≤ (violatedLines (cfg 4 sbAugMask) f).card) ∧
    (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
      (violatedLines (cfg 4 sbAugMask) f).card = 127) :=
  ⟨fun f hf => parity_circuit_packing_lower_bound sbAugMask 240 30254 127
      sbAugLineChunks sbAugCertChunks sb_aug_cert_ok (by norm_num) f hf,
   sb_aug_bounds_121_127.2⟩

/-- **Theorem 29 Master Conjunction (Target 36):**
    Simultaneous exact contextuality degrees for all four Theorem 25 four-qubit quasi-quadric
    configurations: `d(K_95) = 55`, `d(K_103) = 107`, `d(S_B^(4)) = 123`, `d(S_B^+) = 127`. -/
theorem theorem_29_quasi_quadric_exact_closures :
    ((∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 k95Mask, f u = 1 ∨ f u = -1) →
        55 ≤ (violatedLines (cfg 4 k95Mask) f).card) ∧
      (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (violatedLines (cfg 4 k95Mask) f).card = 55)) ∧
    ((∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 k103Mask, f u = 1 ∨ f u = -1) →
        107 ≤ (violatedLines (cfg 4 k103Mask) f).card) ∧
      (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (violatedLines (cfg 4 k103Mask) f).card = 107)) ∧
    ((∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 sb4FlipMask, f u = 1 ∨ f u = -1) →
        123 ≤ (violatedLines (cfg 4 sb4FlipMask) f).card) ∧
      (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (violatedLines (cfg 4 sb4FlipMask) f).card = 123)) ∧
    ((∀ f : Pt 4 → ℝ, (∀ u ∈ cfg 4 sbAugMask, f u = 1 ∨ f u = -1) →
        127 ≤ (violatedLines (cfg 4 sbAugMask) f).card) ∧
      (∃ f : Pt 4 → ℝ, (∀ u, f u = 1 ∨ f u = -1) ∧
        (violatedLines (cfg 4 sbAugMask) f).card = 127)) :=
  ⟨k95_exact_degree_55, k103_exact_degree_107, sb4flip_exact_degree_123, sb_aug_exact_degree_127⟩

end HoggarBound.QuasiQuadricExact
