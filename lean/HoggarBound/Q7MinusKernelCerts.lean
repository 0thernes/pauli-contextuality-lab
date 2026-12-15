/-
Hoggar Bound Lab — Theorem 30 (Universal `28 × 28` Kramers-Hermitian Block Reduction &
Exact Pure-Integer Kronecker-Cholesky Kernel Verifier for `Q⁻(7,2) = 315` →
`W(7,2) = 1,575` → `Q⁺(9,2) = 6,975`).

Internalizes the exact-integer Gershgorin-Cholesky + frustrated-triangle completion lower-bound
verifier for all `42` `Sp(6,2)` orbits of `W(5,2)` (`n ≤ 92`) inside the Lean 4 kernel
(zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option maxRecDepth`, zero Batteries
linter errors, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Universal `28 × 28` Kramers Block Symmetry (`lambda_kramers_block`):**
   Splitting the `56` outside points `O = Q⁻(7,2) \ X_0^⊥` into `28` pairs `(O_0, O_1 = O_0 ⊕ X_0)`
   forces `Λ_σ = [[B_00, B_01], [-B_01, B_00]]` (`B_00 = B_11` symmetric, `B_01 = -B_10`
   skew-symmetric) for ALL `2^63` section sign assignments `σ` on `W(5,2)` simultaneously.
2. **Exact Section-Plus-Outside Partition & Quadratic-Form Law (`four_mul_outViol_eq`):**
   Every `±1` assignment `f` on `Q⁻(7,2) = ellipticPoints 4 (Y0 4)` agreeing with `ym` on
   `S = Q⁻(7,2) ∩ X_0^⊥` satisfies
   `(violatedLines (ellipticPoints 4 (Y0 4)) f).card = secViolCount ym + outsideViolatedLines f`,
   with `4 · |outsideViolatedLines f| = 1512 - y^T Λ_ym y`.
3. **Kronecker Base-`2^44` Gaussian-Integer Cholesky & Frustrated-Triangle Soundness
   (`q7minus_orbit_cert_sound`):**
   Any certificate `c : OrbCert28` passing the pure-kernel checker `checkOrbCert28 c = true`
   proves unconditionally that EVERY `±1` extension `f` of `c.ym` to `Q⁻(7,2)` violates at least
   `c.nSec + c.targetF` contexts.
4. **Sharp Equality Orbits (`Target 37`):**
   Verifies both tight equality orbits inside this module — Orbit `41` (Hoggar `n = 63, F ≥ 252`,
   `eig`) and Orbit `24` (`n = 87, F ≥ 228`, `tri` with `210` half-cuts = `420` symmetrized
   frustrated-triangle cuts) — both yielding exact lower bound `315`. All `42/42` `Sp(6,2)` orbits
   are verified in parallel shard modules `Q7MinusVerify{A,B,C,D}.lean` and `VerifyQ7Minus42.lean`.
-/
import HoggarBound.ExactDegreesN4N5
import HoggarBound.Q7MinusCertsDataC
import HoggarBound.Q7MinusCertsDataD

open Finset Matrix HoggarBound ExactDegreesN4N5 Q7MinusCertsData
open scoped BigOperators

namespace HoggarBound.Q7MinusKernelCerts

/-! ### Part 1. Canonical Four-Qubit `Q⁻(7,2)` Geometry & Bitwise Primitives -/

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

/-- Four-qubit commutation predicate matching `commB 4 u v`. -/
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

/-- Canonical elliptic pole `Y_0` on 4 qubits (`code 17`). -/
def wY0 : Pt 4 := ExactDegreesN4N5.Y0 4 (by norm_num)

/-- Off-quadric section pole `X_0` on 4 qubits (`code 1`). -/
def pX0 : Pt 4 := ptOfCode 4 1

/-- The `119`-point four-qubit elliptic quadric `Q⁻(7,2) = ellipticPoints 4 (Y0 4)`. -/
def E4 : Finset (Pt 4) := ellipticPoints 4 wY0

/-- The `63`-point `W(5,2)` polar section `S = Q⁻(7,2) ∩ X_0^⊥`. -/
def S63 : Finset (Pt 4) := E4.filter fun u => symp pX0 u = 0

/-- The `56`-point outside set `O = Q⁻(7,2) \ S`. -/
def O56 : Finset (Pt 4) := E4.filter fun u => symp pX0 u = 1

/-- Bitmask of `E4 = Q⁻(7,2)` (`119` observables). -/
def e4Mask : ℕ := 0xc33c96690ff05aa533cc6699ff00aa553c3c6969f0f0a5a5cccc999900005554

/-- Bitmask of `S63 = Q⁻(7,2) ∩ X_0^⊥` (`63` observables). -/
def s63Mask : ℕ := 0x966900005aa5000066990000aa55000069690000a5a50000999900005554

/-- Bitmask of `O56 = Q⁻(7,2) \ S63` (`56` observables). -/
def o56Mask : ℕ := 0xc33c00000ff0000033cc0000ff0000003c3c0000f0f00000cccc000000000000

/-- Inverse of `ptOfCode 4` sending `u : Pt 4` to its 8-bit integer code `< 256`. -/
def codeOfPt4 (u : Pt 4) : ℕ :=
  (if u.1 0 = 1 then 1 else 0) + (if u.1 1 = 1 then 2 else 0) +
  (if u.1 2 = 1 then 4 else 0) + (if u.1 3 = 1 then 8 else 0) +
  (if u.2 0 = 1 then 16 else 0) + (if u.2 1 = 1 then 32 else 0) +
  (if u.2 2 = 1 then 64 else 0) + (if u.2 3 = 1 then 128 else 0)

private lemma codeOfPt4_lt (u : Pt 4) : codeOfPt4 u < 256 := by
  unfold codeOfPt4
  split_ifs <;> omega

private lemma ptOfCode_codeOfPt4 (u : Pt 4) : ptOfCode 4 (codeOfPt4 u) = u := by
  have hb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : ZMod 2),
      let z := (if a0 = 1 then 1 else 0) + (if a1 = 1 then 2 else 0) +
               (if a2 = 1 then 4 else 0) + (if a3 = 1 then 8 else 0) +
               (if a4 = 1 then 16 else 0) + (if a5 = 1 then 32 else 0) +
               (if a6 = 1 then 64 else 0) + (if a7 = 1 then 128 else 0)
      bitZ z 0 = a0 ∧ bitZ z 1 = a1 ∧ bitZ z 2 = a2 ∧ bitZ z 3 = a3 ∧
      bitZ z 4 = a4 ∧ bitZ z 5 = a5 ∧ bitZ z 6 = a6 ∧ bitZ z 7 = a7 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    rcases zmod2_cases a0 with rfl | rfl <;> rcases zmod2_cases a1 with rfl | rfl <;>
      rcases zmod2_cases a2 with rfl | rfl <;> rcases zmod2_cases a3 with rfl | rfl <;>
      rcases zmod2_cases a4 with rfl | rfl <;> rcases zmod2_cases a5 with rfl | rfl <;>
      rcases zmod2_cases a6 with rfl | rfl <;> rcases zmod2_cases a7 with rfl | rfl <;>
      decide
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hb (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2 0) (u.2 1) (u.2 2) (u.2 3)
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> simpa [ptOfCode, codeOfPt4] using ‹_›
  · fin_cases k <;> simpa [ptOfCode, codeOfPt4] using ‹_›

private lemma wY0_eq_ptOfCode : wY0 = ptOfCode 4 17 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> decide
  · fin_cases k <;> decide

private lemma masks_match_defs :
    (List.range 256).all (fun z =>
      (bitAt e4Mask z == (decide (z ≠ 0) && decide ((common4 z 0 z 4 + (common4 17 4 z 0 + common4 z 4 17 0)) % 2 = 0))) &&
      (bitAt s63Mask z == (bitAt e4Mask z && comm4 1 z)) &&
      (bitAt o56Mask z == (bitAt e4Mask z && !comm4 1 z))) = true := by
  decide +kernel

private lemma E4_eq_cfg : E4 = cfg 4 e4Mask := by
  ext u
  rw [← ptOfCode_codeOfPt4 u]
  set z := codeOfPt4 u
  have hz : z < 256 := codeOfPt4_lt u
  have hm := List.all_eq_true.mp masks_match_defs z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have he := hm.1.1
  rw [ptOfCode_mem_cfg hz, ← bitAt_eq_testBit, he, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  rw [E4, mem_ellipticPoints, wY0_eq_ptOfCode, ← ycount_cast_eq_qform, ycount_ptOfCode,
    symp, dot_ptOfCode, dot_ptOfCode, ← Nat.cast_add, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  simp only [common4_eq]
  have hz0 : ptOfCode 4 z ≠ 0 ↔ z ≠ 0 := by
    rw [← ptOfCode_zero 4]
    exact ⟨fun h h0 => h (by rw [h0]), fun h heq => h (ptOfCode_inj hz (by decide) heq)⟩
  rw [hz0]

private lemma S63_eq_cfg : S63 = cfg 4 s63Mask := by
  ext u
  rw [← ptOfCode_codeOfPt4 u]
  set z := codeOfPt4 u
  have hz : z < 256 := codeOfPt4_lt u
  have hm := List.all_eq_true.mp masks_match_defs z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rw [S63, Finset.mem_filter, E4_eq_cfg, ptOfCode_mem_cfg hz, ptOfCode_mem_cfg hz,
    ← bitAt_eq_testBit, ← bitAt_eq_testBit, hm.1.2, Bool.and_eq_true, pX0,
    symp_ptOfCode_eq_zero, ← comm4_eq]

private lemma O56_eq_cfg : O56 = cfg 4 o56Mask := by
  ext u
  rw [← ptOfCode_codeOfPt4 u]
  set z := codeOfPt4 u
  have hz : z < 256 := codeOfPt4_lt u
  have hm := List.all_eq_true.mp masks_match_defs z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rw [O56, Finset.mem_filter, E4_eq_cfg, ptOfCode_mem_cfg hz, ptOfCode_mem_cfg hz,
    ← bitAt_eq_testBit, ← bitAt_eq_testBit, hm.2, Bool.and_eq_true, Bool.not_eq_true', pX0]
  have h1 : symp (ptOfCode 4 1) (ptOfCode 4 z) = 1 ↔ comm4 1 z = false := by
    rcases zmod2_cases (symp (ptOfCode 4 1) (ptOfCode 4 z)) with hs | hs
    · have hc := (symp_ptOfCode_eq_zero 4 1 z).mp hs
      rw [← comm4_eq] at hc
      simp [hs, hc]
    · have hne : symp (ptOfCode 4 1) (ptOfCode 4 z) ≠ 0 := by rw [hs]; decide
      have hc : comm4 1 z = false := Bool.eq_false_iff.mpr fun h =>
        hne ((symp_ptOfCode_eq_zero 4 1 z).mpr (by rwa [← comm4_eq]))
      simp [hs, hc]
  rw [h1]

private lemma E4_def : E4 = ellipticPoints 4 (Y0 4 (by norm_num)) := rfl

private lemma mem_S63_iff {u : Pt 4} : u ∈ S63 ↔ u ∈ E4 ∧ symp pX0 u = 0 := by
  unfold S63; exact Finset.mem_filter

private lemma mem_O56_iff {u : Pt 4} : u ∈ O56 ↔ u ∈ E4 ∧ symp pX0 u = 1 := by
  unfold O56; exact Finset.mem_filter

attribute [irreducible] E4 S63 O56

/-! ### Part 2. Section Violation Count & Outside-Violation Quadratic Form -/

/-- Closed-form inverse `S63 → {1, …, 63}` recovering the 3-qubit `W(5,2)` index `w` from
    the lifted 4-qubit code `s = ((aw << 1) | qw) | ((cw << 1) << 4)`. -/
def sCodeToW (s : ℕ) : ℕ := (s / 2) % 8 + 8 * ((s / 32) % 8)

/-- Pure-`Nat` violation counter on the `315` contexts of `S63 ≅ W(5,2)` for 63-bit mask `ym`. -/
def secViolCount (ym : ℕ) : ℕ :=
  s63LineCodes.foldl (fun acc code =>
    let u := code / 256
    let v := code % 256
    let wu := sCodeToW u - 1
    let wv := sCodeToW v - 1
    let ww := sCodeToW (u ^^^ v) - 1
    let par := bitAt ym wu ^^ bitAt ym wv ^^ bitAt ym ww
    if par != lineNeg4 u v then acc + 1 else acc) 0

/-- An assignment `f : Pt 4 → ℝ` agrees on the `63`-point `W(5,2)` section `S63` with the
    63-bit representative mask `ym` (`bit w` set iff `f (s63[w]) = -1`). -/
def MatchesSectionMask (ym : ℕ) (f : Pt 4 → ℝ) : Prop :=
  ∀ w : Fin 63, f (ptOfCode 4 (s63Codes.getD w.1 0)) = if bitAt ym w.1 then -1 else 1

/-- Canonical context `Finset (Pt 4)` for packed line code `256 * u + v`. -/
def lineOfCode (code : ℕ) : Finset (Pt 4) :=
  lineOf (ptOfCode 4 (code / 256), ptOfCode 4 (code % 256))

/-- The `56` outside observable codes ordered as `O_0` (`0..27`) followed by `O_1` (`28..55`). -/
def o56Code (a : Fin 56) : ℕ :=
  if a.1 < 28 then o0Codes.getD a.1 0 else o1Codes.getD (a.1 - 28) 0

/-- The `56 × 56` outside adjacency/sign matrix `Λ_ym` on `O56`. -/
def lambdaEntry (ym : ℕ) (a b : Fin 56) : ℤ :=
  let p := o56Code a
  let q := o56Code b
  if a ≠ b ∧ comm4 p q = true then
    let w := sCodeToW (p ^^^ q)
    (if bitAt ym (w - 1) then (-1 : ℤ) else 1) * (if lineNeg4 p q then -1 else 1)
  else 0

/-- Violated outside contexts of `Q⁻(7,2)`: violated lines of `E4` not lying inside `S63`. -/
noncomputable def outsideViolatedLines (f : Pt 4 → ℝ) : Finset (Finset (Pt 4)) :=
  violatedLines E4 f \ violatedLines S63 f

private lemma s63_lines_data_ok :
    s63LineCodes.length == 315 &&
    s63LineCodes.Nodup &&
    (s63LineCodes.all fun code =>
      let u := code / 256; let v := code % 256; let w := u ^^^ v
      (0 < u) && (u < v) && (v < w) && (w < 256) &&
      bitAt s63Mask u && bitAt s63Mask v && bitAt s63Mask w && comm4 u v &&
      (1 ≤ sCodeToW u) && (sCodeToW u ≤ 63) && (s63Codes.getD (sCodeToW u - 1) 0 == u) &&
      (1 ≤ sCodeToW v) && (sCodeToW v ≤ 63) && (s63Codes.getD (sCodeToW v - 1) 0 == v) &&
      (1 ≤ sCodeToW w) && (sCodeToW w ≤ 63) && (s63Codes.getD (sCodeToW w - 1) 0 == w)) &&
    (loop (flagRow 4 s63Mask) 256 == 1890) = true := by
  decide +kernel

private lemma o56_geometry_ok :
    (o0Codes.length == 28) && (o1Codes.length == 28) && (s63Codes.length == 63) &&
    ((List.finRange 56).all fun a =>
      let p := o56Code a
      (0 < p) && (p < 256) && bitAt o56Mask p &&
      ((List.finRange 56).all fun b =>
        decide (a = b) || decide (p ≠ o56Code b))) &&
    ((List.range 256).all fun z =>
      !bitAt o56Mask z || (List.finRange 56).any fun a => o56Code a == z) &&
    ((List.finRange 56).foldl (fun acc a =>
      (List.finRange 56).foldl (fun acc2 b =>
        if a != b && comm4 (o56Code a) (o56Code b) then acc2 + 1 else acc2) acc) 0 == 1512) &&
    ((List.finRange 56).all fun a =>
      (List.finRange 56).all fun b =>
        let p := o56Code a; let q := o56Code b; let s := p ^^^ q
        !(a != b && comm4 p q) ||
          (bitAt s63Mask s && (1 ≤ sCodeToW s) && (sCodeToW s ≤ 63) &&
            (s63Codes.getD (sCodeToW s - 1) 0 == s))) = true := by
  decide +kernel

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
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2; omega
  have hmv1 : v1 ∈ ({u2, v2, w2} : Finset ℕ) := hset ▸ by simp
  have hmv2 : v2 ∈ ({u1, v1, w1} : Finset ℕ) := hset.symm ▸ by simp
  have hv : v1 = v2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmv1 hmv2; omega
  omega

private lemma foldl_count_eq_filter_len {α : Type*} (p : α → Bool) (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x => if p x then acc + 1 else acc) init = init + (xs.filter p).length := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases p x
    · simp [ih]
    · simp [ih]; omega

private lemma mem_violatedLines_iff {S : Finset (Pt 4)} {f : Pt 4 → ℝ} {L : Finset (Pt 4)} :
    L ∈ violatedLines S f ↔ ∃ u v : Pt 4, (u, v) ∈ flags S ∧ f u * f v * f (u + v) ≠ lineSign u v ∧
      lineOf (u, v) = L := by
  unfold violatedLines violated
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hfl, hbad⟩, rfl⟩; exact ⟨u, v, hfl, hbad, rfl⟩
  · rintro ⟨u, v, hfl, hbad, rfl⟩; exact ⟨(u, v), ⟨hfl, hbad⟩, rfl⟩

private lemma mem_contexts_iff {S : Finset (Pt 4)} {L : Finset (Pt 4)} :
    L ∈ contexts S ↔ ∃ u v : Pt 4, (u, v) ∈ flags S ∧ lineOf (u, v) = L := by
  unfold contexts
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, hfl, rfl⟩; exact ⟨u, v, hfl, rfl⟩
  · rintro ⟨u, v, hfl, rfl⟩; exact ⟨(u, v), hfl, rfl⟩

private lemma violatedLines_subset_of_subset {S T : Finset (Pt 4)} (hST : S ⊆ T) (f : Pt 4 → ℝ) :
    violatedLines S f ⊆ violatedLines T f := by
  intro L hL
  obtain ⟨u, v, hfl, hbad, rfl⟩ := mem_violatedLines_iff.mp hL
  obtain ⟨h1, h2, h3, hs⟩ := mem_flags.mp hfl
  exact mem_violatedLines_iff.mpr ⟨u, v, mem_flags.mpr ⟨hST h1, hST h2, hST h3, hs⟩, hbad, rfl⟩

private lemma violatedLines_S63_subset_E4 (f : Pt 4 → ℝ) :
    violatedLines S63 f ⊆ violatedLines E4 f :=
  violatedLines_subset_of_subset (fun _ hu => (mem_S63_iff.mp hu).1) f

private lemma violatedLines_E4_card_split (f : Pt 4 → ℝ) :
    (violatedLines E4 f).card = (violatedLines S63 f).card + (outsideViolatedLines f).card := by
  have hsub := violatedLines_S63_subset_E4 f
  unfold outsideViolatedLines
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

private lemma violated_flag_iff_mem_violatedLines {S : Finset (Pt 4)} (h0 : (0 : Pt 4) ∉ S)
    {u v : Pt 4} (hfl : (u, v) ∈ flags S) (f : Pt 4 → ℝ) :
    lineOf (u, v) ∈ violatedLines S f ↔ f u * f v * f (u + v) ≠ lineSign u v := by
  constructor
  · intro hmem
    obtain ⟨a, b, hab_fl, hbad, hab_eq⟩ := mem_violatedLines_iff.mp hmem
    -- Every permutation of the same commuting line has the same violation predicate!
    have hsym : lineSign a b = lineSign u v := by
      have ha_mem : a ∈ lineOf (u, v) := hab_eq ▸ by simp [lineOf]
      have hb_mem : b ∈ lineOf (u, v) := hab_eq ▸ by simp [lineOf]
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have h3 := (mem_flags.mp hab_fl).2.2.1
        rw [pt_add_self] at h3; exact h0 h3
      have hcomm_uv : symp u v = 0 := (mem_flags.mp hfl).2.2.2
      simp only [lineOf, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      have hrot_u : lineSign u (u + v) = lineSign u v := by
        rw [add_comm u v]; exact (lineSign_rotate v u).trans (lineSign_swap hcomm_uv)
      rcases ha_mem with ha | ha | ha <;> rcases hb_mem with hb | hb | hb
      · exact (hab_ne (ha.trans hb.symm)).elim
      · rw [ha, hb]
      · rw [ha, hb]; exact hrot_u
      · rw [ha, hb]; exact lineSign_swap hcomm_uv
      · exact (hab_ne (ha.trans hb.symm)).elim
      · rw [ha, hb]; exact lineSign_rotate u v
      · rw [ha, hb, lineSign_swap (by rw [symp_add_right, symp_self, hcomm_uv, zero_add])]
        exact hrot_u
      · rw [ha, hb, lineSign_swap (by rw [symp_add_right, symp_comm, hcomm_uv, symp_self, zero_add])]
        exact lineSign_rotate u v
      · exact (hab_ne (ha.trans hb.symm)).elim
    have hprod : f a * f b * f (a + b) = f u * f v * f (u + v) := by
      have ha_mem : a ∈ lineOf (u, v) := hab_eq ▸ by simp [lineOf]
      have hb_mem : b ∈ lineOf (u, v) := hab_eq ▸ by simp [lineOf]
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have h3 := (mem_flags.mp hab_fl).2.2.1
        rw [pt_add_self] at h3; exact h0 h3
      simp only [lineOf, Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rcases ha_mem with ha | ha | ha <;> rcases hb_mem with hb | hb | hb
      · exact (hab_ne (ha.trans hb.symm)).elim
      · rw [ha, hb]
      · rw [ha, hb, ← add_assoc, pt_add_self, zero_add]; ring
      · rw [ha, hb, add_comm]; ring
      · exact (hab_ne (ha.trans hb.symm)).elim
      · rw [ha, hb, add_comm u v, ← add_assoc, pt_add_self, zero_add]; ring
      · rw [ha, hb, add_comm u v, add_assoc, pt_add_self, add_zero]; ring
      · rw [ha, hb, add_assoc, pt_add_self, add_zero]; ring
      · exact (hab_ne (ha.trans hb.symm)).elim
    rw [← hprod, ← hsym]; exact hbad
  · intro hbad
    exact mem_violatedLines_iff.mpr ⟨u, v, hfl, hbad, rfl⟩

private lemma ptOfCode_mem_of_eq_cfg {S : Finset (Pt 4)} {mask : ℕ} (hS : S = cfg 4 mask)
    {u : ℕ} (hu : u < 256) (hb : mask.testBit u = true) : ptOfCode 4 u ∈ S := by
  rw [hS]; exact (ptOfCode_mem_cfg hu).mpr hb

private lemma sec_viol_eq_aux (S : Finset (Pt 4)) (codes : List ℕ) (f : Pt 4 → ℝ)
    (violPred : ℕ → Bool)
    (hlen : codes.length = 315) (hnd : codes.Nodup) (hctx_card : (contexts S).card = 315)
    (hmem_ctx : ∀ c ∈ codes, lineOfCode c ∈ contexts S)
    (hinj : Set.InjOn lineOfCode (codes.toFinset : Set ℕ))
    (hiff : ∀ c ∈ codes, lineOfCode c ∈ violatedLines S f ↔ violPred c = true) :
    (violatedLines S f).card =
      codes.foldl (fun acc c => if violPred c then acc + 1 else acc) 0 := by
  have himg_eq : codes.toFinset.image lineOfCode = contexts S := by
    refine Finset.eq_of_subset_of_card_le (fun L hL => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
      exact hmem_ctx c (List.mem_toFinset.mp hc)
    · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, hlen, hctx_card]
  have hvl_eq : violatedLines S f =
      (codes.toFinset.filter fun c => violPred c = true).image lineOfCode := by
    ext L
    constructor
    · intro hL
      have hLctx : L ∈ contexts S := by
        obtain ⟨u, v, hfl, _, rfl⟩ := mem_violatedLines_iff.mp hL
        exact mem_contexts_iff.mpr ⟨u, v, hfl, rfl⟩
      rw [← himg_eq] at hLctx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hLctx
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, (hiff c (List.mem_toFinset.mp hc)).mp hL⟩, rfl⟩
    · intro hL
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
      exact (hiff c (List.mem_toFinset.mp hc1)).mpr hc2
  rw [hvl_eq, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have hfilt : (codes.toFinset.filter fun c => violPred c = true) =
      (codes.filter violPred).toFinset := by
    ext c; simp
  rw [hfilt, List.toFinset_card_of_nodup (hnd.filter violPred)]
  simpa using (foldl_count_eq_filter_len violPred codes 0).symm

private lemma sec_viol_eq (ym : ℕ) (f : Pt 4 → ℝ) (hM : MatchesSectionMask ym f) :
    (violatedLines S63 f).card = secViolCount ym := by
  have hd := s63_lines_data_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hlen, hnd⟩, hall⟩, hfl1890⟩ := hd
  have hS0 : (0 : Pt 4) ∉ S63 := by
    rw [S63_eq_cfg]; exact zero_not_mem_cfg (by decide)
  have hcode_props : ∀ c ∈ s63LineCodes,
      (0 < c / 256 ∧ c / 256 < c % 256 ∧ c % 256 < (c / 256) ^^^ (c % 256) ∧
        (c / 256) ^^^ (c % 256) < 256) ∧
      (ptOfCode 4 (c / 256), ptOfCode 4 (c % 256)) ∈ flags S63 ∧
      comm4 (c / 256) (c % 256) = true ∧
      1 ≤ sCodeToW (c / 256) ∧ sCodeToW (c / 256) ≤ 63 ∧
      s63Codes.getD (sCodeToW (c / 256) - 1) 0 = c / 256 ∧
      1 ≤ sCodeToW (c % 256) ∧ sCodeToW (c % 256) ≤ 63 ∧
      s63Codes.getD (sCodeToW (c % 256) - 1) 0 = c % 256 ∧
      1 ≤ sCodeToW ((c / 256) ^^^ (c % 256)) ∧ sCodeToW ((c / 256) ^^^ (c % 256)) ≤ 63 ∧
      s63Codes.getD (sCodeToW ((c / 256) ^^^ (c % 256)) - 1) 0 = (c / 256) ^^^ (c % 256) := by
    intro c hc
    have h := List.all_eq_true.mp hall c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bitAt_eq_testBit] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0u, huv⟩, hvw⟩, hw256⟩, hmu⟩, hmv⟩, hmw⟩, hcm⟩,
      hwu1⟩, hwu63⟩, hsu⟩, hwv1⟩, hwv63⟩, hsv⟩, hww1⟩, hww63⟩, hsw⟩ := h
    have hu256 : c / 256 < 256 := by omega
    have hv256 : c % 256 < 256 := by omega
    refine ⟨⟨h0u, huv, hvw, hw256⟩, mem_flags.mpr ⟨ptOfCode_mem_of_eq_cfg S63_eq_cfg hu256 hmu,
      ptOfCode_mem_of_eq_cfg S63_eq_cfg hv256 hmv,
      by rw [← ptOfCode_xor]; exact ptOfCode_mem_of_eq_cfg S63_eq_cfg hw256 hmw,
      (symp_ptOfCode_eq_zero 4 _ _).mpr (by rwa [← comm4_eq])⟩, hcm,
      hwu1, hwu63, hsu, hwv1, hwv63, hsv, hww1, hww63, hsw⟩
  have hctx_card : (contexts S63).card = 315 := by
    have h6 := card_flags_eq_six_contexts S63 hS0
    have hfc : (flags S63).card = 1890 := by
      rw [S63_eq_cfg, card_flags_cfg]
      simpa using hfl1890
    omega
  let violPred : ℕ → Bool := fun code =>
    let u := code / 256; let v := code % 256
    ((bitAt ym (sCodeToW u - 1) ^^ bitAt ym (sCodeToW v - 1) ^^
      bitAt ym (sCodeToW (u ^^^ v) - 1)) != lineNeg4 u v)
  refine sec_viol_eq_aux S63 s63LineCodes f violPred hlen hnd hctx_card ?_ ?_ ?_
  · intro c hc
    exact mem_contexts_iff.mpr ⟨_, _, (hcode_props c hc).2.1, rfl⟩
  · intro c1 hc1 c2 hc2 heq
    exact lineOfCode_inj (hcode_props c1 (List.mem_toFinset.mp hc1)).1
      (hcode_props c2 (List.mem_toFinset.mp hc2)).1 heq
  · intro c hc
    obtain ⟨_, hfl, hcm, hwu1, hwu63, hsu, hwv1, hwv63, hsv, hww1, hww63, hsw⟩ := hcode_props c hc
    rw [lineOfCode, violated_flag_iff_mem_violatedLines hS0 hfl f, ← ptOfCode_xor,
      lineSign_eq_of_comm4 hcm]
    have hfu : f (ptOfCode 4 (c / 256)) = if bitAt ym (sCodeToW (c / 256) - 1) then -1 else 1 := by
      have := hM ⟨sCodeToW (c / 256) - 1, by omega⟩
      rwa [hsu] at this
    have hfv : f (ptOfCode 4 (c % 256)) = if bitAt ym (sCodeToW (c % 256) - 1) then -1 else 1 := by
      have := hM ⟨sCodeToW (c % 256) - 1, by omega⟩
      rwa [hsv] at this
    have hfw : f (ptOfCode 4 ((c / 256) ^^^ (c % 256))) =
        if bitAt ym (sCodeToW ((c / 256) ^^^ (c % 256)) - 1) then -1 else 1 := by
      have := hM ⟨sCodeToW ((c / 256) ^^^ (c % 256)) - 1, by omega⟩
      rwa [hsw] at this
    rw [hfu, hfv, hfw]
    dsimp only [violPred]
    cases bitAt ym (sCodeToW (c / 256) - 1) <;>
      cases bitAt ym (sCodeToW (c % 256) - 1) <;>
      cases bitAt ym (sCodeToW ((c / 256) ^^^ (c % 256)) - 1) <;>
      cases lineNeg4 (c / 256) (c % 256) <;> norm_num

private def outPairs56 : Finset (Fin 56 × Fin 56) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ comm4 (o56Code p.1) (o56Code p.2) = true

private lemma mem_outPairs56 {p : Fin 56 × Fin 56} :
    p ∈ outPairs56 ↔ p.1 ≠ p.2 ∧ comm4 (o56Code p.1) (o56Code p.2) = true := by
  unfold outPairs56
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

attribute [irreducible] outPairs56

private lemma card_outPairs56_of_foldl {fr : List (Fin 56)} (hnd : fr.Nodup)
    (hmem : ∀ a : Fin 56, a ∈ fr)
    (h1512 : fr.foldl (fun acc a =>
      fr.foldl (fun acc2 b => if (a != b) = true ∧ comm4 (o56Code a) (o56Code b) = true then acc2 + 1 else acc2) acc) 0 = 1512) :
    outPairs56.card = 1512 := by
  have hstep : ∀ (as bs : List (Fin 56)) (init : ℕ),
      as.foldl (fun acc a =>
        bs.foldl (fun acc2 b =>
          if a != b && comm4 (o56Code a) (o56Code b) then acc2 + 1 else acc2) acc) init =
      init + ((as.flatMap fun a => bs.map (a, ·)).filter
        fun p => p.1 != p.2 && comm4 (o56Code p.1) (o56Code p.2)).length := by
    intro as bs
    induction as with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.flatMap_cons, List.filter_append, List.length_append]
      rw [ih]
      have hinner : bs.foldl (fun acc2 b =>
          if a != b && comm4 (o56Code a) (o56Code b) then acc2 + 1 else acc2) init =
          init + ((bs.map (a, ·)).filter
            fun p => p.1 != p.2 && comm4 (o56Code p.1) (o56Code p.2)).length := by
        have := foldl_count_eq_filter_len
          (fun b : Fin 56 => a != b && comm4 (o56Code a) (o56Code b)) bs init
        rw [this, List.filter_map, List.length_map]; rfl
      rw [hinner]; omega
  have hlen_eq := hstep fr fr 0
  simp only [Bool.and_eq_true] at hlen_eq
  rw [h1512, zero_add] at hlen_eq
  have hnd_prod : (fr.flatMap fun a => fr.map (a, ·)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => hnd.map (fun x y h => (Prod.mk.inj h).2), ?_⟩
    refine hnd.pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact hab (Prod.mk.inj h2).1.symm
  have hto : ((fr.flatMap fun a => fr.map (a, ·)).filter
      fun p => p.1 != p.2 && comm4 (o56Code p.1) (o56Code p.2)).toFinset = outPairs56 := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_map,
      Bool.and_eq_true, bne_iff_ne, mem_outPairs56]
    constructor
    · rintro ⟨_, hne, hcm⟩; exact ⟨hne, hcm⟩
    · rintro ⟨hne, hcm⟩; exact ⟨⟨a, hmem a, b, hmem b, rfl⟩, hne, hcm⟩
  rw [← hto, List.toFinset_card_of_nodup (hnd_prod.filter _), ← hlen_eq]

private lemma card_fiber_two {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (g : α → β)
    (htwo : ∀ b ∈ t, ((s.filter fun a => g a ∈ t).filter fun a => g a = b).card = 2) :
    (s.filter fun a => g a ∈ t).card = 2 * t.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (s := s.filter fun a => g a ∈ t) (t := t)
    (fun a ha => (Finset.mem_filter.mp ha).2)]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma four_mul_outViol_eq (ym : ℕ) (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ E4, f u = 1 ∨ f u = -1) (hM : MatchesSectionMask ym f) :
    let y : Fin 56 → ℝ := fun a => f (ptOfCode 4 (o56Code a))
    ∑ a : Fin 56, ∑ b : Fin 56, (lambdaEntry ym a b : ℝ) * y a * y b =
      (1512 : ℝ) - 4 * ((outsideViolatedLines f).card : ℝ) := by
  intro y
  have hE0 : (0 : Pt 4) ∉ E4 := by rw [E4_eq_cfg]; exact zero_not_mem_cfg (by decide)
  have hS0 : (0 : Pt 4) ∉ S63 := by rw [S63_eq_cfg]; exact zero_not_mem_cfg (by decide)
  have ho := o56_geometry_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ho_inj_mem⟩, ho_surj⟩, h1512⟩, ho_sec⟩ := ho
  have ho_mem : ∀ a : Fin 56, o56Code a < 256 ∧ ptOfCode 4 (o56Code a) ∈ O56 := by
    intro a
    have h := List.all_eq_true.mp ho_inj_mem a (List.mem_finRange a)
    simp only [Bool.and_eq_true, decide_eq_true_eq, bitAt_eq_testBit] at h
    exact ⟨h.1.1.2, by rw [O56_eq_cfg]; exact (ptOfCode_mem_cfg h.1.1.2).mpr h.1.2⟩
  have ho_inj : Function.Injective (fun a : Fin 56 => ptOfCode 4 (o56Code a)) := by
    intro a b heq
    have h := List.all_eq_true.mp ho_inj_mem a (List.mem_finRange a)
    simp only [Bool.and_eq_true] at h
    have hb := List.all_eq_true.mp h.2 b (List.mem_finRange b)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with rfl | hne
    · rfl
    · exact absurd (ptOfCode_inj (ho_mem a).1 (ho_mem b).1 heq) hne
  have ho_bij : ∀ u ∈ O56, ∃! a : Fin 56, ptOfCode 4 (o56Code a) = u := by
    intro u hu
    rw [← ptOfCode_codeOfPt4 u] at hu ⊢
    set z := codeOfPt4 u
    have hz : z < 256 := codeOfPt4_lt u
    rw [O56_eq_cfg, ptOfCode_mem_cfg hz, ← bitAt_eq_testBit] at hu
    have h := List.all_eq_true.mp ho_surj z (List.mem_range.mpr hz)
    simp only [Bool.or_eq_true, Bool.not_eq_true', hu, Bool.true_eq_false, false_or,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨a, _, ha⟩ := h
    exact ⟨a, congrArg (ptOfCode 4) ha, fun b hb => ho_inj (hb.trans (congrArg (ptOfCode 4) ha).symm)⟩
  have hout_card : outPairs56.card = 1512 :=
    card_outPairs56_of_foldl (List.nodup_finRange 56) List.mem_finRange h1512
  let pairToLine : Fin 56 × Fin 56 → Finset (Pt 4) := fun p =>
    lineOf (ptOfCode 4 (o56Code p.1), ptOfCode 4 (o56Code p.2))
  -- Every `(a, b) ∈ outPairs56` gives a valid flag of `E4` not in `S63`, and its summand is `±1`.
  have hpair_val : ∀ p ∈ outPairs56,
      (lambdaEntry ym p.1 p.2 : ℝ) * y p.1 * y p.2 =
        if pairToLine p ∈ outsideViolatedLines f then -1 else 1 := by
    intro ⟨a, b⟩ hp
    obtain ⟨hab, hcm⟩ := mem_outPairs56.mp hp
    have hsec := List.all_eq_true.mp (List.all_eq_true.mp ho_sec a (List.mem_finRange a)) b (List.mem_finRange b)
    have hcond : (a != b && comm4 (o56Code a) (o56Code b)) = true := by simp [hab, hcm]
    simp only [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, bitAt_eq_testBit] at hsec
    obtain ⟨⟨⟨hms, hw1⟩, hw63⟩, hsw⟩ := hsec
    have hpa : ptOfCode 4 (o56Code a) ∈ E4 := (mem_O56_iff.mp (ho_mem a).2).1
    have hpb : ptOfCode 4 (o56Code b) ∈ E4 := (mem_O56_iff.mp (ho_mem b).2).1
    have hs256 : o56Code a ^^^ o56Code b < 256 := Nat.xor_lt_two_pow (n := 8) (ho_mem a).1 (ho_mem b).1
    have hps_S : ptOfCode 4 (o56Code a) + ptOfCode 4 (o56Code b) ∈ S63 := by
      rw [← ptOfCode_xor]; exact ptOfCode_mem_of_eq_cfg S63_eq_cfg hs256 hms
    have hps_E : ptOfCode 4 (o56Code a) + ptOfCode 4 (o56Code b) ∈ E4 :=
      (mem_S63_iff.mp hps_S).1
    have hfl : (ptOfCode 4 (o56Code a), ptOfCode 4 (o56Code b)) ∈ flags E4 :=
      mem_flags.mpr ⟨hpa, hpb, hps_E, (symp_ptOfCode_eq_zero 4 _ _).mpr (by rwa [← comm4_eq])⟩
    have hnotS : pairToLine (a, b) ∉ violatedLines S63 f := by
      intro hS
      obtain ⟨u, v, hflS, _, heq⟩ := mem_violatedLines_iff.mp hS
      have ha_in : ptOfCode 4 (o56Code a) ∈ lineOf (u, v) := heq ▸ by simp [pairToLine, lineOf]
      have ha_S : ptOfCode 4 (o56Code a) ∈ S63 := by
        obtain ⟨h1, h2, h3, _⟩ := mem_flags.mp hflS
        simp only [lineOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with h | h | h <;> rw [h] <;> assumption
      have hs0 := (mem_S63_iff.mp ha_S).2
      have hs1 := (mem_O56_iff.mp (ho_mem a).2).2
      rw [hs0] at hs1; exact absurd hs1 (by decide)
    have hmem_out : pairToLine (a, b) ∈ outsideViolatedLines f ↔
        y a * y b * f (ptOfCode 4 (o56Code a) + ptOfCode 4 (o56Code b)) ≠
          lineSign (ptOfCode 4 (o56Code a)) (ptOfCode 4 (o56Code b)) := by
      unfold outsideViolatedLines
      rw [Finset.mem_sdiff, violated_flag_iff_mem_violatedLines hE0 hfl f]
      exact ⟨fun h => h.1, fun h => ⟨h, hnotS⟩⟩
    have hfs : f (ptOfCode 4 (o56Code a) + ptOfCode 4 (o56Code b)) =
        if bitAt ym (sCodeToW (o56Code a ^^^ o56Code b) - 1) then -1 else 1 := by
      have := hM ⟨sCodeToW (o56Code a ^^^ o56Code b) - 1, by omega⟩
      rw [← ptOfCode_xor]; rwa [hsw] at this
    have hite : (if pairToLine (a, b) ∈ outsideViolatedLines f then (-1 : ℝ) else 1) =
        if y a * y b * f (ptOfCode 4 (o56Code a) + ptOfCode 4 (o56Code b)) ≠
          lineSign (ptOfCode 4 (o56Code a)) (ptOfCode 4 (o56Code b)) then -1 else 1 := by
      by_cases h : pairToLine (a, b) ∈ outsideViolatedLines f
      · rw [ite_eq_left h, ite_eq_left (hmem_out.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hmem_out.mpr h)]
    rw [hite, hfs, lineSign_eq_of_comm4 hcm]
    unfold lambdaEntry
    simp only [hab, ne_eq, not_false_eq_true, hcm, and_self, ↓reduceIte]
    have hya := hf _ hpa
    have hyb := hf _ hpb
    change y a = 1 ∨ y a = -1 at hya
    change y b = 1 ∨ y b = -1 at hyb
    rcases hya with hya | hya <;> rcases hyb with hyb | hyb <;>
      cases bitAt ym (sCodeToW (o56Code a ^^^ o56Code b) - 1) <;>
      cases lineNeg4 (o56Code a) (o56Code b) <;>
      simp [hya, hyb] <;> norm_num
  -- Every `L ∈ outsideViolatedLines f` has fiber cardinality EXACTLY `2` in `outPairs56`.
  have hfiber : (outPairs56.filter fun p => pairToLine p ∈ outsideViolatedLines f).card =
      2 * (outsideViolatedLines f).card := by
    refine card_fiber_two outPairs56 (outsideViolatedLines f) pairToLine ?_
    intro L hL
    have hL' : L ∈ violatedLines E4 f \ violatedLines S63 f := hL
    have hLE : L ∈ violatedLines E4 f := (Finset.mem_sdiff.mp hL').1
    have hLS : L ∉ violatedLines S63 f := (Finset.mem_sdiff.mp hL').2
    obtain ⟨u, v, huv_fl, huv_bad, rfl⟩ := mem_violatedLines_iff.mp hLE
    obtain ⟨huE, hvE, huvE, hsymp⟩ := mem_flags.mp huv_fl
    -- Not all three points of `lineOf (u, v)` lie in `S63`.
    have hnot_all_S : ¬ (symp pX0 u = 0 ∧ symp pX0 v = 0) := by
      rintro ⟨hsu, hsv⟩
      apply hLS
      exact mem_violatedLines_iff.mpr ⟨u, v, mem_flags.mpr
        ⟨mem_S63_iff.mpr ⟨huE, hsu⟩, mem_S63_iff.mpr ⟨hvE, hsv⟩,
          mem_S63_iff.mpr ⟨huvE, by rw [symp_add_right, hsu, hsv, add_zero]⟩,
          hsymp⟩, huv_bad, rfl⟩
    -- Hence exactly 2 of `{u, v, u + v}` lie in `O56` and 1 lies in `S63`!
    have htwoO : ∃ x y : Pt 4, x ∈ O56 ∧ y ∈ O56 ∧ x ≠ y ∧ symp x y = 0 ∧
        lineOf (u, v) = lineOf (x, y) ∧ x + y ∈ S63 := by
      rcases zmod2_cases (symp pX0 u) with hsu | hsu <;>
        rcases zmod2_cases (symp pX0 v) with hsv | hsv
      · exact (hnot_all_S ⟨hsu, hsv⟩).elim
      · have hsuv : symp pX0 (u + v) = 1 := by rw [symp_add_right, hsu, hsv, zero_add]
        refine ⟨v, u + v, mem_O56_iff.mpr ⟨hvE, hsv⟩, mem_O56_iff.mpr ⟨huvE, hsuv⟩,
          fun h => hE0 (by have := congrArg (· + v) h; rw [pt_add_self, add_assoc, pt_add_self, add_zero] at this; exact this ▸ huE),
          by rw [symp_add_right, symp_comm, hsymp, symp_self, add_zero], ?_, ?_⟩
        · ext z; simp only [lineOf, Finset.mem_insert, Finset.mem_singleton]
          have : v + (u + v) = u := by rw [add_comm u v, ← add_assoc, pt_add_self, zero_add]
          rw [this]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
            fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        · have : v + (u + v) = u := by rw [add_comm u v, ← add_assoc, pt_add_self, zero_add]
          rw [this]; exact mem_S63_iff.mpr ⟨huE, hsu⟩
      · have hsuv : symp pX0 (u + v) = 1 := by rw [symp_add_right, hsu, hsv, add_zero]
        refine ⟨u, u + v, mem_O56_iff.mpr ⟨huE, hsu⟩, mem_O56_iff.mpr ⟨huvE, hsuv⟩,
          fun h => hE0 (by have := congrArg (u + ·) h; rw [pt_add_self, ← add_assoc, pt_add_self, zero_add] at this; exact this ▸ hvE),
          by rw [symp_add_right, symp_self, hsymp, zero_add], ?_, ?_⟩
        · ext z; simp only [lineOf, Finset.mem_insert, Finset.mem_singleton]
          have : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
          rw [this]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
            fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        · have : u + (u + v) = v := by rw [← add_assoc, pt_add_self, zero_add]
          rw [this]; exact mem_S63_iff.mpr ⟨hvE, hsv⟩
      · have hsuv : symp pX0 (u + v) = 0 := by rw [symp_add_right, hsu, hsv]; decide
        refine ⟨u, v, mem_O56_iff.mpr ⟨huE, hsu⟩, mem_O56_iff.mpr ⟨hvE, hsv⟩,
          fun h => hE0 (by rw [h, pt_add_self] at huvE; exact huvE),
          hsymp, rfl, mem_S63_iff.mpr ⟨huvE, hsuv⟩⟩
    obtain ⟨x, y', hxO, hyO, hxy_ne, hxy_s, hline_eq, hxy_S⟩ := htwoO
    obtain ⟨a, ha_eq, ha_uniq⟩ := ho_bij x hxO
    obtain ⟨b, hb_eq, hb_uniq⟩ := ho_bij y' hyO
    have hab_ne : a ≠ b := fun h => hxy_ne (by rw [← ha_eq, ← hb_eq, h])
    have hab_cm : comm4 (o56Code a) (o56Code b) = true := by
      rw [comm4_eq, ← symp_ptOfCode_eq_zero, ha_eq, hb_eq]; exact hxy_s
    have hba_cm : comm4 (o56Code b) (o56Code a) = true := by
      rw [comm4_eq, ← symp_ptOfCode_eq_zero, ha_eq, hb_eq, symp_comm]; exact hxy_s
    have hfib_eq : ((outPairs56.filter fun p => pairToLine p ∈ outsideViolatedLines f).filter
        fun p => pairToLine p = lineOf (u, v)) = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        mem_outPairs56]
      constructor
      · rintro ⟨⟨⟨hcd_ne, _⟩, _⟩, hcd_eq⟩
        have hc_in : ptOfCode 4 (o56Code c) ∈ lineOf (x, y') := by
          rw [← hline_eq, ← hcd_eq]; simp [pairToLine, lineOf]
        have hd_in : ptOfCode 4 (o56Code d) ∈ lineOf (x, y') := by
          rw [← hline_eq, ← hcd_eq]; simp [pairToLine, lineOf]
        have hnot_sum : ∀ e : Fin 56, ptOfCode 4 (o56Code e) ≠ x + y' := fun e he => by
          have h1 := (mem_O56_iff.mp (ho_mem e).2).2
          have h0 := (mem_S63_iff.mp hxy_S).2
          rw [he, h0] at h1; exact absurd h1 (by decide)
        simp only [lineOf, Finset.mem_insert, Finset.mem_singleton] at hc_in hd_in
        rcases hc_in with hc | hc | hc
        · rcases hd_in with hd | hd | hd
          · exact (hcd_ne (ha_uniq c hc ▸ ha_uniq d hd ▸ rfl)).elim
          · exact Or.inl ⟨ha_uniq c hc, hb_uniq d hd⟩
          · exact (hnot_sum d hd).elim
        · rcases hd_in with hd | hd | hd
          · exact Or.inr ⟨hb_uniq c hc, ha_uniq d hd⟩
          · exact (hcd_ne (hb_uniq c hc ▸ hb_uniq d hd ▸ rfl)).elim
          · exact (hnot_sum d hd).elim
        · exact (hnot_sum c hc).elim
      · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
        · rw [hc, hd]
          have hl : pairToLine (a, b) = lineOf (u, v) := by
            simp [pairToLine, ha_eq, hb_eq, hline_eq]
          exact ⟨⟨⟨hab_ne, hab_cm⟩, hl ▸ hL⟩, hl⟩
        · rw [hc, hd]
          have hl : pairToLine (b, a) = lineOf (u, v) := by
            rw [hline_eq]; simp only [pairToLine, ha_eq, hb_eq, lineOf, add_comm y' x]
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
              fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
          exact ⟨⟨⟨hab_ne.symm, hba_cm⟩, hl ▸ hL⟩, hl⟩
    rw [hfib_eq, Finset.card_pair (fun h => hab_ne (Prod.mk.inj h).1)]
  -- Evaluate the double sum over `Fin 56 × Fin 56`.
  have hsum_eq : ∑ a : Fin 56, ∑ b : Fin 56, (lambdaEntry ym a b : ℝ) * y a * y b =
      ∑ p ∈ outPairs56, (lambdaEntry ym p.1 p.2 : ℝ) * y p.1 * y p.2 := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have hnot : ¬ (p.1 ≠ p.2 ∧ comm4 (o56Code p.1) (o56Code p.2) = true) := by
      simpa [mem_outPairs56] using hp
    simp [lambdaEntry, hnot]
  rw [hsum_eq, Finset.sum_congr rfl hpair_val]
  have hsplit := Finset.sum_ite (s := outPairs56) (p := fun p => pairToLine p ∈ outsideViolatedLines f)
    (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
  rw [hsplit]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one, mul_one]
  have hcomp : (outPairs56.filter fun p => pairToLine p ∉ outsideViolatedLines f).card +
      (outPairs56.filter fun p => pairToLine p ∈ outsideViolatedLines f).card = outPairs56.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  rw [hfiber] at hcomp ⊢
  rw [hout_card] at hcomp
  have hcompR : ((outPairs56.filter fun p => pairToLine p ∉ outsideViolatedLines f).card : ℝ) =
      1512 - 2 * ((outsideViolatedLines f).card : ℝ) := by
    have : (outPairs56.filter fun p => pairToLine p ∉ outsideViolatedLines f).card +
        2 * (outsideViolatedLines f).card = 1512 := hcomp
    have hcast : (((outPairs56.filter fun p => pairToLine p ∉ outsideViolatedLines f).card +
        2 * (outsideViolatedLines f).card : ℕ) : ℝ) = (1512 : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  rw [hcompR]; push_cast; ring

/-! ### Part 3. Universal `28 × 28` Kramers Block Symmetry, `MTree`, & Cut Soundness -/

/-- Lower-half outside index `0..27` (`O_0`). -/
def loIdx (i : Fin 28) : Fin 56 := ⟨i.1, by omega⟩

/-- Upper-half Kramers-paired outside index `28..55` (`O_1 = O_0 ⊕ X_0`). -/
def hiIdx (i : Fin 28) : Fin 56 := ⟨i.1 + 28, by omega⟩

private lemma kramers_block_pairs_ok :
    (List.finRange 28).all (fun i =>
      (List.finRange 28).all (fun j =>
        let p0 := o56Code (loIdx i); let p1 := o56Code (hiIdx i)
        let q0 := o56Code (loIdx j); let q1 := o56Code (hiIdx j)
        (p1 == p0 ^^^ 1) && (q1 == q0 ^^^ 1) &&
        (comm4 p0 q0 == comm4 p1 q1) &&
        (comm4 p1 q0 == comm4 p0 q1) &&
        (comm4 p0 q0 == comm4 q0 p0) &&
        (comm4 p0 q1 == comm4 q0 p1) &&
        (!(i != j && comm4 p0 q0) ||
          ((lineNeg4 p0 q0 == lineNeg4 p1 q1) && (lineNeg4 p0 q0 == lineNeg4 q0 p0))) &&
        (!comm4 p0 q1 ||
          ((lineNeg4 p1 q0 == !lineNeg4 p0 q1) && (lineNeg4 p0 q1 == !lineNeg4 q0 p1))) &&
        (i != j || !comm4 p0 q1))) = true := by
  decide +kernel

/-- **Universal `28 × 28` Kramers Block Symmetry of `Λ_ym`:**
    For EVERY 63-bit mask `ym : ℕ` (all `2^63` assignments simultaneously) and all `i, j : Fin 28`,
    `B_00 = B_11` (symmetric) and `B_10 = -B_01` (skew-symmetric, `0` on diagonal). -/
theorem lambda_kramers_block (ym : ℕ) (i j : Fin 28) :
    lambdaEntry ym (hiIdx i) (hiIdx j) = lambdaEntry ym (loIdx i) (loIdx j) ∧
    lambdaEntry ym (hiIdx i) (loIdx j) = -lambdaEntry ym (loIdx i) (hiIdx j) ∧
    lambdaEntry ym (loIdx j) (loIdx i) = lambdaEntry ym (loIdx i) (loIdx j) ∧
    lambdaEntry ym (loIdx j) (hiIdx i) = -lambdaEntry ym (loIdx i) (hiIdx j) ∧
    lambdaEntry ym (loIdx i) (hiIdx i) = 0 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp kramers_block_pairs_ok i (List.mem_finRange i))
    j (List.mem_finRange j)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp1, hq1⟩, hc00⟩, hc10⟩, hcs0⟩, hcs1⟩, hln00⟩, hln01⟩, hdiag⟩ := h
  have hxor00 : o56Code (hiIdx i) ^^^ o56Code (hiIdx j) = o56Code (loIdx i) ^^^ o56Code (loIdx j) := by
    rw [hp1, hq1]
    calc (o56Code (loIdx i) ^^^ 1) ^^^ (o56Code (loIdx j) ^^^ 1)
        = (o56Code (loIdx i) ^^^ o56Code (loIdx j)) ^^^ (1 ^^^ 1) := by
            simp only [Nat.xor_assoc, Nat.xor_comm 1]
      _ = o56Code (loIdx i) ^^^ o56Code (loIdx j) := by simp
  have hxor10 : o56Code (hiIdx i) ^^^ o56Code (loIdx j) = o56Code (loIdx i) ^^^ o56Code (hiIdx j) := by
    rw [hp1, hq1]
    simp only [Nat.xor_assoc, Nat.xor_comm 1]
  have hxor0s : o56Code (loIdx j) ^^^ o56Code (loIdx i) = o56Code (loIdx i) ^^^ o56Code (loIdx j) :=
    Nat.xor_comm _ _
  have hxor1s : o56Code (loIdx j) ^^^ o56Code (hiIdx i) = o56Code (loIdx i) ^^^ o56Code (hiIdx j) := by
    rw [Nat.xor_comm, hxor10]
  have hne_lh : ∀ a b : Fin 28, loIdx a ≠ hiIdx b := fun a b heq => by
    have := congrArg Fin.val heq; simp [loIdx, hiIdx] at this; omega
  have hne_hl : ∀ a b : Fin 28, hiIdx a ≠ loIdx b := fun a b heq => (hne_lh b a heq.symm).elim
  have hhi_iff : hiIdx i ≠ hiIdx j ↔ loIdx i ≠ loIdx j := by
    simp [loIdx, hiIdx, Fin.ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold lambdaEntry
    by_cases hij : loIdx i ≠ loIdx j ∧ comm4 (o56Code (loIdx i)) (o56Code (loIdx j)) = true
    · have hij' : hiIdx i ≠ hiIdx j ∧ comm4 (o56Code (hiIdx i)) (o56Code (hiIdx j)) = true :=
        ⟨hhi_iff.mpr hij.1, hc00 ▸ hij.2⟩
      have hneij : i ≠ j := fun h => hij.1 (by rw [h])
      have hcond : (i != j && comm4 (o56Code (loIdx i)) (o56Code (loIdx j))) = true := by
        simp [hneij, hij.2]
      simp only [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hln00
      simp only [hij.1, hij.2, hij'.1, hij'.2, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, hxor00, hln00.1]
    · have hij' : ¬ (hiIdx i ≠ hiIdx j ∧ comm4 (o56Code (hiIdx i)) (o56Code (hiIdx j)) = true) := by
        rwa [hhi_iff, ← hc00]
      simp [hij, hij']
  · unfold lambdaEntry
    by_cases hc : comm4 (o56Code (loIdx i)) (o56Code (hiIdx j)) = true
    · have hc' : comm4 (o56Code (hiIdx i)) (o56Code (loIdx j)) = true := hc10.trans hc
      simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hln01
      simp only [hne_lh i j, hne_hl i j, ne_eq, not_false_eq_true, hc, hc', and_self,
        ↓reduceIte, hxor10, hln01.1]
      cases bitAt ym (sCodeToW (o56Code (loIdx i) ^^^ o56Code (hiIdx j)) - 1) <;>
        cases lineNeg4 (o56Code (loIdx i)) (o56Code (hiIdx j)) <;> decide
    · have hc' : comm4 (o56Code (hiIdx i)) (o56Code (loIdx j)) ≠ true := by rwa [hc10]
      simp [hc, hc']
  · unfold lambdaEntry
    by_cases hij : loIdx i ≠ loIdx j ∧ comm4 (o56Code (loIdx i)) (o56Code (loIdx j)) = true
    · have hij' : loIdx j ≠ loIdx i ∧ comm4 (o56Code (loIdx j)) (o56Code (loIdx i)) = true :=
        ⟨hij.1.symm, hcs0 ▸ hij.2⟩
      have hneij : i ≠ j := fun h => hij.1 (by rw [h])
      have hcond : (i != j && comm4 (o56Code (loIdx i)) (o56Code (loIdx j))) = true := by
        simp [hneij, hij.2]
      simp only [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hln00
      simp only [hij.1, hij.2, hij'.1, hij'.2, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte, hxor0s, hln00.2]
    · have hij' : ¬ (loIdx j ≠ loIdx i ∧ comm4 (o56Code (loIdx j)) (o56Code (loIdx i)) = true) := by
        rwa [ne_comm, ← hcs0]
      simp [hij, hij']
  · unfold lambdaEntry
    by_cases hc : comm4 (o56Code (loIdx i)) (o56Code (hiIdx j)) = true
    · have hc' : comm4 (o56Code (loIdx j)) (o56Code (hiIdx i)) = true := hcs1 ▸ hc
      simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hln01
      simp only [hne_lh i j, hne_lh j i, ne_eq, not_false_eq_true, hc, hc', and_self,
        ↓reduceIte, hxor1s]
      have hflip : lineNeg4 (o56Code (loIdx j)) (o56Code (hiIdx i)) =
          !lineNeg4 (o56Code (loIdx i)) (o56Code (hiIdx j)) := by
        cases h1 : lineNeg4 (o56Code (loIdx i)) (o56Code (hiIdx j)) <;>
          cases h2 : lineNeg4 (o56Code (loIdx j)) (o56Code (hiIdx i)) <;> simp_all
      rw [hflip]
      cases bitAt ym (sCodeToW (o56Code (loIdx i) ^^^ o56Code (hiIdx j)) - 1) <;>
        cases lineNeg4 (o56Code (loIdx i)) (o56Code (hiIdx j)) <;> decide
    · have hc' : comm4 (o56Code (loIdx j)) (o56Code (hiIdx i)) ≠ true := by rwa [← hcs1]
      simp [hc, hc']
  · have hself := List.all_eq_true.mp (List.all_eq_true.mp kramers_block_pairs_ok i (List.mem_finRange i))
      i (List.mem_finRange i)
    simp only [Bool.and_eq_true, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at hself
    unfold lambdaEntry
    simp [hself.2]

/-- Binary tree of depth 5 (`32` slots) for `28 × 28` integer matrix assembly. -/
inductive MTree (α : Type) where
  /-- Leaf storing one entry. -/
  | leaf : α → MTree α
  /-- Internal node splitting on the low bit of the index. -/
  | node : MTree α → MTree α → MTree α

/-- Constant complete binary tree of depth `d`. -/
def MTree.mkConst {α : Type} (x : α) : ℕ → MTree α
  | 0 => .leaf x
  | d + 1 => let c := MTree.mkConst x d; .node c c

/-- Lookup slot `idx` in an `MTree`. -/
def MTree.get {α : Type} (dflt : α) : MTree α → ℕ → α
  | .leaf x, _ => x
  | .node l r, idx => if idx % 2 == 0 then l.get dflt (idx / 2) else r.get dflt (idx / 2)

/-- Functional point update at slot `idx` in an `MTree`. -/
def MTree.modify {α : Type} (f : α → α) : MTree α → ℕ → MTree α
  | .leaf x, _ => .leaf (f x)
  | .node l r, idx =>
    if idx % 2 == 0 then .node (l.modify f (idx / 2)) r else .node l (r.modify f (idx / 2))

/-- Exact complete-tree depth predicate for `MTree`. -/
def MTree.HasDepth {α : Type} : ℕ → MTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

private lemma MTree.hasDepth_mkConst {α : Type} (x : α) (d : ℕ) : (MTree.mkConst x d).HasDepth d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma MTree.hasDepth_modify {α : Type} {d : ℕ} {t : MTree α} (ht : t.HasDepth d)
    (f : α → α) (idx : ℕ) : (t.modify f idx).HasDepth d := by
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
      dsimp only [MTree.modify]
      split_ifs
      · exact ⟨ih hl _, hr⟩
      · exact ⟨hl, ih hr _⟩

private lemma MTree.get_modify {α : Type} {d : ℕ} {t : MTree α} (ht : t.HasDepth d)
    (dflt : α) (f : α → α) {i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.modify f i).get dflt j = if i = j then f (t.get dflt j) else t.get dflt j := by
  induction d generalizing t i j with
  | zero =>
    cases t with
    | leaf _ =>
      have hij : i = j := by omega
      simp [MTree.modify, MTree.get, hij]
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
      · simp only [MTree.modify, MTree.get, hmi, hmj, beq_self_eq_true, ↓reduceIte]
        rw [ih hl hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]
      · have hne : i ≠ j := by omega
        simp [MTree.modify, MTree.get, hmi, hmj, hne]
      · have hne : i ≠ j := by omega
        simp [MTree.modify, MTree.get, hmi, hmj, hne]
      · simp only [MTree.modify, MTree.get, hmi, hmj, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        rw [ih hr hi2 hj2]
        have hiff : i / 2 = j / 2 ↔ i = j := by omega
        simp [hiff]

/-- Matrix lookup at `(i, j)` in a 2-level `MTree (MTree ℤ)`. -/
def getMat (m : MTree (MTree ℤ)) (i j : ℕ) : ℤ :=
  (m.get (MTree.mkConst 0 5) i).get 0 j

/-- Add signed integer `delta` to entry `(i, j)` of an `MTree (MTree ℤ)`. -/
def addMat (m : MTree (MTree ℤ)) (i j : ℕ) (delta : ℤ) : MTree (MTree ℤ) :=
  m.modify (fun row => row.modify (fun cur => cur + delta) j) i

/-- Depth-`5 × 5` matrix well-formedness predicate. -/
def MatWellFormed (m : MTree (MTree ℤ)) : Prop :=
  m.HasDepth 5 ∧ ∀ i < 32, (m.get (MTree.mkConst 0 5) i).HasDepth 5

private lemma matWellFormed_mkZero :
    MatWellFormed (MTree.mkConst (MTree.mkConst (0 : ℤ) 5) 5) := by
  refine ⟨MTree.hasDepth_mkConst _ 5, fun i _ => ?_⟩
  have hget : ∀ d (x : MTree ℤ) k, (MTree.mkConst x d).get x k = x := by
    intro d x; induction d with
    | zero => intro k; rfl
    | succ d ih => intro k; simp only [MTree.mkConst, MTree.get]; split_ifs <;> exact ih _
  rw [hget]
  exact MTree.hasDepth_mkConst 0 5

private lemma matWellFormed_addMat {m : MTree (MTree ℤ)} (hm : MatWellFormed m)
    {i j : ℕ} (hi : i < 32) (delta : ℤ) : MatWellFormed (addMat m i j delta) := by
  unfold addMat
  refine ⟨MTree.hasDepth_modify hm.1 _ _, fun r hr => ?_⟩
  rw [MTree.get_modify hm.1 _ _ hi hr]
  split_ifs
  · exact MTree.hasDepth_modify (hm.2 r hr) _ _
  · exact hm.2 r hr

private lemma getMat_addMat {m : MTree (MTree ℤ)} (hm : MatWellFormed m)
    {i j r c : ℕ} (hi : i < 32) (hj : j < 32) (hr : r < 32) (hc : c < 32) (delta : ℤ) :
    getMat (addMat m i j delta) r c = getMat m r c + if i = r ∧ j = c then delta else 0 := by
  unfold getMat addMat
  rw [MTree.get_modify hm.1 _ _ hi hr]
  by_cases hir : i = r
  · subst hir
    rw [ite_eq_left rfl, MTree.get_modify (hm.2 i hr) 0 _ hj hc]
    by_cases hjc : j = c
    · subst hjc; simp
    · simp [hjc]
  · simp [hir]

/-- Symmetrized Kramers edge addition for a pair `(a, b)` in `0..55` with signed weight `sw`:
    adds `sw` to `M[a, b], M[b, a]` AND its `J`-image to `M[J a, J b], M[J b, J a]` inside `(H_re, H_im)`. -/
def addEdgeKram (a b : ℕ) (sw : ℤ) (hre him : MTree (MTree ℤ)) :
    MTree (MTree ℤ) × MTree (MTree ℤ) :=
  let ba := a / 28; let a0 := a % 28
  let bb := b / 28; let b0 := b % 28
  if ba == bb then
    (addMat (addMat hre a0 b0 sw) b0 a0 sw, him)
  else if ba == 0 then
    (hre, addMat (addMat him a0 b0 sw) b0 a0 (-sw))
  else
    (hre, addMat (addMat him a0 b0 (-sw)) b0 a0 sw)

/-- Bias `+65536` converting integer `H_re, H_im` entries in `(-65536, 65536)` to pure `Nat`. -/
def hBias : ℕ := 65536

/-- Kronecker base `B1 = 2^44`. -/
def B1 : ℕ := 17592186044416

/-- Kronecker shift `B27 = B1 ^ 27 = 2^1188`. -/
def B27 : ℕ := B1 ^ 27

/-- Entry bias `SHIFT = 2^17 = 131072` for signed Cholesky entries `a_t ∈ (-2^17, 2^17)`. -/
def SHIFT : ℕ := 131072

/-- Constant `56 * SHIFT^2` used in the pure-`Nat` real dot-product identity. -/
def shift2x56 : ℕ := 56 * SHIFT * SHIFT

/-- Pure-`Nat` absolute difference `|x - y|`. -/
def diffAbs (x y : ℕ) : ℕ := if x ≤ y then y - x else x - y

private def buildColLoop (ym Q mu : ℕ) (i' p0 : ℕ) (di : ℤ) (o0t : MTree ℕ) :
    ℕ → MTree ℤ → MTree ℤ → MTree ℤ × MTree ℤ
  | 0, rRe, rIm => (rRe, rIm)
  | j' + 1, rRe, rIm =>
    let q0 := o0t.get 0 j'
    let q1 := q0 ^^^ 1
    let vRe : ℤ :=
      if i' == j' then (mu : ℤ) - di
      else if comm4 p0 q0 then
        let w := sCodeToW (p0 ^^^ q0)
        let lamNeg := bitAt ym (w - 1) ^^ lineNeg4 p0 q0
        if lamNeg then (Q : ℤ) else -(Q : ℤ)
      else 0
    let vIm : ℤ :=
      if comm4 p0 q1 then
        let w := sCodeToW (p0 ^^^ q1)
        let lamNeg := bitAt ym (w - 1) ^^ lineNeg4 p0 q1
        if lamNeg then (Q : ℤ) else -(Q : ℤ)
      else 0
    buildColLoop ym Q mu i' p0 di o0t j'
      (rRe.modify (fun _ => vRe) j') (rIm.modify (fun _ => vIm) j')

private def buildRowLoop (ym Q mu : ℕ) (o0t : MTree ℕ) (dt : MTree ℤ) (k : ℕ) :
    ℕ → MTree (MTree ℤ) → MTree (MTree ℤ) → MTree (MTree ℤ) × MTree (MTree ℤ)
  | 0, hre, him => (hre, him)
  | i' + 1, hre, him =>
    let p0 := o0t.get 0 i'
    let di := dt.get 0 i'
    let (rRe, rIm) := buildColLoop ym Q mu i' p0 di o0t k (MTree.mkConst 0 5) (MTree.mkConst 0 5)
    buildRowLoop ym Q mu o0t dt k i' (hre.modify (fun _ => rRe) i') (him.modify (fun _ => rIm) i')

/-- Assemble the base `28 × 28` Kramers-Hermitian integer matrices `(H0_re, H0_im)` for
    `M_0 = mu · I - Q · Λ_ym - diag(d, d)`. -/
def buildBaseMats (ym Q mu : ℕ) (d28B : List ℕ) : MTree (MTree ℤ) × MTree (MTree ℤ) :=
  let o0t := (o0Codes.foldl (fun (i, t) c => (i + 1, t.modify (fun _ => c) i))
    (0, MTree.mkConst 0 5)).2
  let dt := (d28B.foldl (fun (i, t) v => (i + 1, t.modify (fun _ => (v : ℤ) - (hBias : ℤ)) i))
    (0, MTree.mkConst (0 : ℤ) 5)).2
  buildRowLoop ym Q mu o0t dt 28 28
    (MTree.mkConst (MTree.mkConst 0 5) 5) (MTree.mkConst (MTree.mkConst 0 5) 5)

private def applyCutsGo (cs : List ℕ) (ok : Bool) (sw : ℕ) (hr hi : MTree (MTree ℤ)) :
    Bool × ℕ × MTree (MTree ℤ) × MTree (MTree ℤ) :=
  match cs with
  | [] => (ok, sw, hr, hi)
  | hc :: rest =>
    let i := hc % 64; let j := (hc / 64) % 64; let k := (hc / 4096) % 64
    let sb := (hc / 262144) % 8; let w := hc / 2097152
    let s1 := (sb % 2 == 1); let s2 := ((sb / 2) % 2 == 1); let s3 := ((sb / 4) % 2 == 1)
    let good := ok && (i < 56) && (j < 56) && (k < 56) && (i != j) && (j != k) && (i != k) &&
      (0 < w) && (s1 ^^ s2 ^^ s3)
    let w1 : ℤ := if s1 then -(w : ℤ) else (w : ℤ)
    let w2 : ℤ := if s2 then -(w : ℤ) else (w : ℤ)
    let w3 : ℤ := if s3 then -(w : ℤ) else (w : ℤ)
    let (hr1, hi1) := addEdgeKram i j w1 hr hi
    let (hr2, hi2) := addEdgeKram j k w2 hr1 hi1
    let (hr3, hi3) := addEdgeKram i k w3 hr2 hi2
    applyCutsGo rest good (sw + w) hr3 hi3

/-- Apply all symmetrized frustrated-triangle cuts `c + J(c)` to `(hre, him)`. -/
def applyCuts (cuts : List ℕ) (hre him : MTree (MTree ℤ)) :
    Bool × ℕ × MTree (MTree ℤ) × MTree (MTree ℤ) :=
  applyCutsGo cuts true 0 hre him

private def unpackRevSumGo : ℕ → ℕ → ℕ → ℕ → Bool → Bool × ℕ × ℕ
  | 0, rem, rev, s, ok => (ok && (rem == 0), rev, s)
  | t' + 1, rem, rev, s, ok =>
    let x := rem % B1
    unpackRevSumGo t' (rem / B1) (rev * B1 + x) (s + x) (ok && (x < 2 * SHIFT))

/-- Unpack a forward base-`2^44` Kronecker row `p`, verifying every lane `< 2^18` and no high
    overflow, returning `(ok, reversedRow, laneSum)`. -/
def unpackRevSum (p : ℕ) : Bool × ℕ × ℕ :=
  unpackRevSumGo 28 p 0 0 true

private def unpackAllGo : List ℕ → Bool → List ℕ → List ℕ → Bool × List ℕ × List ℕ
  | [], ok, revs, sums => (ok, revs.reverse, sums.reverse)
  | p :: rest, ok, revs, sums =>
    let (pok, rev, s) := unpackRevSum p
    unpackAllGo rest (ok && pok) (rev :: revs) (s :: sums)

/-- Unpack all 28 forward Kronecker rows into `(ok, revRows, laneSums)`. -/
def unpackAll (ps : List ℕ) : Bool × List ℕ × List ℕ :=
  unpackAllGo ps true [] []

private def checkRowGo (K2 K2_BIAS i afi bfi sai sbi : ℕ) (rRe rIm : MTree ℤ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | _, ar :: ars', br :: brs', sa :: sas', sb :: sbs', ok, dPos, dNeg, off =>
    let hr := rRe.get 0 (28 - (ars'.length + 1))
    let hi := rIm.get 0 (28 - (ars'.length + 1))
    let inRng := decide (-(hBias : ℤ) ≤ hr ∧ hr < (hBias : ℤ) ∧
      -(hBias : ℤ) ≤ hi ∧ hi < (hBias : ℤ))
    let hrU := (hr + (hBias : ℤ)).toNat
    let hiU := (hi + (hBias : ℤ)).toNat
    let aa := ((afi * ar) / B27) % B1
    let bb := ((bfi * br) / B27) % B1
    let posRe := K2 * hrU + SHIFT * (sai + sa + sbi + sb)
    let negRe := K2_BIAS + aa + bb + shift2x56
    let j := 28 - (ars'.length + 1)
    if j == i then
      checkRowGo K2 K2_BIAS i afi bfi sai sbi rRe rIm (j + 1) ars' brs' sas' sbs'
        (ok && inRng) posRe negRe off
    else
      let ba := ((bfi * ar) / B27) % B1
      let ab := ((afi * br) / B27) % B1
      let posIm := K2 * hiU + ab + SHIFT * (sbi + sa)
      let negIm := K2_BIAS + ba + SHIFT * (sai + sb)
      checkRowGo K2 K2_BIAS i afi bfi sai sbi rRe rIm (j + 1) ars' brs' sas' sbs'
        (ok && inRng) dPos dNeg (off + diffAbs posRe negRe + diffAbs posIm negIm)
  | _, _, _, _, _, ok, dPos, dNeg, off => ok && decide (dNeg + off ≤ dPos)

/-- Check strict diagonal dominance of row `i` of `K^2 M_H - (A + i B)(A + i B)^*` in pure `Nat`. -/
def checkRow (K2 K2_BIAS i afi bfi sai sbi : ℕ) (arL brL saL sbL : List ℕ)
    (rRe rIm : MTree ℤ) : Bool :=
  checkRowGo K2 K2_BIAS i afi bfi sai sbi rRe rIm 0 arL brL saL sbL true 0 0 0

private def checkRowsLoop (K2 K2_BIAS : ℕ) (arL brL saL sbL : List ℕ)
    (hre him : MTree (MTree ℤ)) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | i, af :: afs', bf :: bfs', sa :: sas', sb :: sbs' =>
    checkRow K2 K2_BIAS i af bf sa sb arL brL saL sbL
      (hre.get (MTree.mkConst 0 5) i) (him.get (MTree.mkConst 0 5) i) &&
    checkRowsLoop K2 K2_BIAS arL brL saL sbL hre him (i + 1) afs' bfs' sas' sbs'
  | _, _, _, _, _ => true

/-- Top-level pure-kernel verifier for one `28 × 28` Kramers-Hermitian orbit certificate `c`. -/
def checkOrbCert28 (c : OrbCert28) : Bool :=
  if !(0 < c.Q && 0 < c.K && 1 ≤ c.targetF && c.targetF ≤ 379 &&
       c.d28Biased.length == 28 && c.Af.length == 28 && c.Bf.length == 28) then false
  else if !(c.d28Biased.all (· ≤ 2 * hBias) && c.d28Biased.foldl (· + ·) 0 == 28 * hBias) then false
  else if !(secViolCount c.ym == c.nSec) then false
  else
    let (hre0, him0) := buildBaseMats c.ym c.Q c.mu c.d28Biased
    let (cok, swHalf, hre, him) := applyCuts c.halfCuts hre0 him0
    if !(cok && 56 * c.mu + 4 * swHalf < 4 * c.Q * (378 - (c.targetF - 1))) then false
    else
      let (aok, arL, saL) := unpackAll c.Af
      let (bok, brL, sbL) := unpackAll c.Bf
      if !(aok && bok) then false
      else
        let K2 := c.K * c.K
        checkRowsLoop K2 (K2 * hBias) arL brL saL sbL hre him 0 c.Af c.Bf saL sbL

/-! ### Part 4. Algebraic Soundness of `28 × 28` Kramers-Hermitian Kronecker Cholesky -/

/-- Kramers-paired quadratic form `y^T [[Hre, Him], [-Him, Hre]] y` for `y = (y0, y1)`. -/
def kramQuad (Hre Him : Fin 28 → Fin 28 → ℝ) (y0 y1 : Fin 28 → ℝ) : ℝ :=
  (∑ i : Fin 28, ∑ j : Fin 28, Hre i j * (y0 i * y0 j + y1 i * y1 j)) +
  (∑ i : Fin 28, ∑ j : Fin 28, Him i j * (y0 i * y1 j - y1 i * y0 j))

private lemma tri_cut_le_one {s1 s2 s3 y1 y2 y3 : ℝ}
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hprod : s1 * s2 * s3 = -1)
    (hy1 : y1 = 1 ∨ y1 = -1) (hy2 : y2 = 1 ∨ y2 = -1) (hy3 : y3 = 1 ∨ y3 = -1) :
    s1 * y1 * y2 + s2 * y2 * y3 + s3 * y1 * y3 ≤ 1 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases hy3 with rfl | rfl <;>
    linarith

private lemma kramQuad_add_edge (Hre Him : MTree (MTree ℤ)) (hreWF : MatWellFormed Hre)
    (himWF : MatWellFormed Him) {a b : ℕ} (ha : a < 56) (hb : b < 56) (sw : ℤ)
    (y0 y1 : Fin 28 → ℝ) :
    let y : Fin 56 → ℝ := fun idx =>
      if h : idx.1 < 28 then y0 ⟨idx.1, h⟩ else y1 ⟨idx.1 - 28, by omega⟩
    let yJ : Fin 56 → ℝ := fun idx =>
      if h : idx.1 < 28 then y1 ⟨idx.1, h⟩ else -y0 ⟨idx.1 - 28, by omega⟩
    let res := addEdgeKram a b sw Hre Him
    kramQuad (fun i j => (getMat res.1 i.1 j.1 : ℝ)) (fun i j => (getMat res.2 i.1 j.1 : ℝ)) y0 y1 =
      kramQuad (fun i j => (getMat Hre i.1 j.1 : ℝ)) (fun i j => (getMat Him i.1 j.1 : ℝ)) y0 y1 +
      2 * (sw : ℝ) * (y ⟨a, ha⟩ * y ⟨b, hb⟩ + yJ ⟨a, ha⟩ * yJ ⟨b, hb⟩) := by
  intro y yJ res
  have ha0 : a % 28 < 28 := Nat.mod_lt _ (by decide)
  have hb0 : b % 28 < 28 := Nat.mod_lt _ (by decide)
  have ha0_32 : a % 28 < 32 := by omega
  have hb0_32 : b % 28 < 32 := by omega
  have hsum_single : ∀ (p q : Fin 28) (g : Fin 28 → Fin 28 → ℝ) (c : ℝ),
      ∑ i : Fin 28, ∑ j : Fin 28, (if p.1 = i.1 ∧ q.1 = j.1 then c else 0) * g i j = c * g p q := by
    intro p q g c
    have h1 : ∀ i : Fin 28,
        ∑ j : Fin 28, (if p.1 = i.1 ∧ q.1 = j.1 then c else 0) * g i j =
        if p = i then c * g p q else 0 := by
      intro i
      by_cases hpi : p = i
      · subst hpi
        have hrew : ∀ j : Fin 28,
            (if p.1 = p.1 ∧ q.1 = j.1 then c else 0) * g p j =
            if q = j then c * g p q else 0 := fun j => by
          by_cases hqj : q = j
          · subst hqj; simp
          · have hne : q.1 ≠ j.1 := fun h => hqj (Fin.ext h)
            simp [hqj, hne]
        rw [Finset.sum_congr rfl fun j _ => hrew j]
        simp
      · have hne : p.1 ≠ i.1 := fun h => hpi (Fin.ext h)
        simp [hpi, hne]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hba : a / 28 = 0 ∨ a / 28 = 1 := by omega
  have hbb : b / 28 = 0 ∨ b / 28 = 1 := by omega
  rcases hba with hba | hba <;> rcases hbb with hbb | hbb
  · -- Case `a < 28, b < 28`
    have ha28 : a < 28 := by omega
    have hb28 : b < 28 := by omega
    have hae : a % 28 = a := Nat.mod_eq_of_lt ha28
    have hbe : b % 28 = b := Nat.mod_eq_of_lt hb28
    have hres_re : ∀ i j : Fin 28, (getMat res.1 i.1 j.1 : ℝ) = (getMat Hre i.1 j.1 : ℝ) +
        (if a = i.1 ∧ b = j.1 then (sw : ℝ) else 0) + (if b = i.1 ∧ a = j.1 then (sw : ℝ) else 0) := by
      intro i j
      dsimp only [res, addEdgeKram]
      simp only [hba, hbb, beq_self_eq_true, ↓reduceIte, hae, hbe]
      rw [getMat_addMat (matWellFormed_addMat hreWF (by omega) sw) (by omega) (by omega) (by omega) (by omega),
        getMat_addMat hreWF (by omega) (by omega) (by omega) (by omega)]
      push_cast; split_ifs <;> ring
    have hres_im : ∀ i j : Fin 28, (getMat res.2 i.1 j.1 : ℝ) = (getMat Him i.1 j.1 : ℝ) := by
      intro i j; dsimp only [res, addEdgeKram]; simp [hba, hbb]
    unfold kramQuad
    simp_rw [hres_re, hres_im, add_mul, Finset.sum_add_distrib]
    rw [hsum_single ⟨a, ha28⟩ ⟨b, hb28⟩ _ (sw : ℝ), hsum_single ⟨b, hb28⟩ ⟨a, ha28⟩ _ (sw : ℝ)]
    simp only [y, yJ, dite_eq_left ha28, dite_eq_left hb28]
    ring
  · -- Case `a < 28, b ≥ 28`
    have ha28 : a < 28 := by omega
    have hb28 : ¬ b < 28 := by omega
    have hae : a % 28 = a := Nat.mod_eq_of_lt ha28
    have hbe : b % 28 = b - 28 := by omega
    have hres_re : ∀ i j : Fin 28, (getMat res.1 i.1 j.1 : ℝ) = (getMat Hre i.1 j.1 : ℝ) := by
      intro i j; dsimp only [res, addEdgeKram]; simp [hba, hbb]
    have hres_im : ∀ i j : Fin 28, (getMat res.2 i.1 j.1 : ℝ) = (getMat Him i.1 j.1 : ℝ) +
        (if a = i.1 ∧ b - 28 = j.1 then (sw : ℝ) else 0) +
        (if b - 28 = i.1 ∧ a = j.1 then -(sw : ℝ) else 0) := by
      intro i j
      dsimp only [res, addEdgeKram]
      simp only [hba, hbb, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, hae, hbe]
      rw [getMat_addMat (matWellFormed_addMat himWF (by omega) sw) (by omega) (by omega) (by omega) (by omega),
        getMat_addMat himWF (by omega) (by omega) (by omega) (by omega)]
      push_cast; split_ifs <;> ring
    unfold kramQuad
    simp_rw [hres_re, hres_im, add_mul, Finset.sum_add_distrib]
    rw [hsum_single ⟨a, ha28⟩ ⟨b - 28, by omega⟩ _ (sw : ℝ),
      hsum_single ⟨b - 28, by omega⟩ ⟨a, ha28⟩ _ (-(sw : ℝ))]
    simp only [y, yJ, dite_eq_left ha28, dite_eq_right hb28]
    ring
  · -- Case `a ≥ 28, b < 28`
    have ha28 : ¬ a < 28 := by omega
    have hb28 : b < 28 := by omega
    have hae : a % 28 = a - 28 := by omega
    have hbe : b % 28 = b := Nat.mod_eq_of_lt hb28
    have hres_re : ∀ i j : Fin 28, (getMat res.1 i.1 j.1 : ℝ) = (getMat Hre i.1 j.1 : ℝ) := by
      intro i j; dsimp only [res, addEdgeKram]; simp [hba, hbb]
    have hres_im : ∀ i j : Fin 28, (getMat res.2 i.1 j.1 : ℝ) = (getMat Him i.1 j.1 : ℝ) +
        (if a - 28 = i.1 ∧ b = j.1 then -(sw : ℝ) else 0) +
        (if b = i.1 ∧ a - 28 = j.1 then (sw : ℝ) else 0) := by
      intro i j
      dsimp only [res, addEdgeKram]
      simp only [hba, hbb, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hae, hbe]
      rw [getMat_addMat (matWellFormed_addMat himWF (by omega) (-sw)) (by omega) (by omega) (by omega) (by omega),
        getMat_addMat himWF (by omega) (by omega) (by omega) (by omega)]
      push_cast; split_ifs <;> ring
    unfold kramQuad
    simp_rw [hres_re, hres_im, add_mul, Finset.sum_add_distrib]
    rw [hsum_single ⟨a - 28, by omega⟩ ⟨b, hb28⟩ _ (-(sw : ℝ)),
      hsum_single ⟨b, hb28⟩ ⟨a - 28, by omega⟩ _ (sw : ℝ)]
    simp only [y, yJ, dite_eq_right ha28, dite_eq_left hb28]
    ring
  · -- Case `a ≥ 28, b ≥ 28`
    have ha28 : ¬ a < 28 := by omega
    have hb28 : ¬ b < 28 := by omega
    have hae : a % 28 = a - 28 := by omega
    have hbe : b % 28 = b - 28 := by omega
    have hres_re : ∀ i j : Fin 28, (getMat res.1 i.1 j.1 : ℝ) = (getMat Hre i.1 j.1 : ℝ) +
        (if a - 28 = i.1 ∧ b - 28 = j.1 then (sw : ℝ) else 0) +
        (if b - 28 = i.1 ∧ a - 28 = j.1 then (sw : ℝ) else 0) := by
      intro i j
      dsimp only [res, addEdgeKram]
      simp only [hba, hbb, beq_self_eq_true, ↓reduceIte, hae, hbe]
      rw [getMat_addMat (matWellFormed_addMat hreWF (by omega) sw) (by omega) (by omega) (by omega) (by omega),
        getMat_addMat hreWF (by omega) (by omega) (by omega) (by omega)]
      push_cast; split_ifs <;> ring
    have hres_im : ∀ i j : Fin 28, (getMat res.2 i.1 j.1 : ℝ) = (getMat Him i.1 j.1 : ℝ) := by
      intro i j; dsimp only [res, addEdgeKram]; simp [hba, hbb]
    unfold kramQuad
    simp_rw [hres_re, hres_im, add_mul, Finset.sum_add_distrib]
    rw [hsum_single ⟨a - 28, by omega⟩ ⟨b - 28, by omega⟩ _ (sw : ℝ),
      hsum_single ⟨b - 28, by omega⟩ ⟨a - 28, by omega⟩ _ (sw : ℝ)]
    simp only [y, yJ, dite_eq_right ha28, dite_eq_right hb28]
    ring

private lemma addEdgeKram_wf_symm {Hre Him : MTree (MTree ℤ)} (hreWF : MatWellFormed Hre)
    (himWF : MatWellFormed Him)
    (hSym : ∀ i j : Fin 28, getMat Hre j.1 i.1 = getMat Hre i.1 j.1)
    (hSkew : ∀ i j : Fin 28, getMat Him j.1 i.1 = -getMat Him i.1 j.1)
    {a b : ℕ} (_ha : a < 56) (_hb : b < 56) (sw : ℤ) :
    let res := addEdgeKram a b sw Hre Him
    MatWellFormed res.1 ∧ MatWellFormed res.2 ∧
    (∀ i j : Fin 28, getMat res.1 j.1 i.1 = getMat res.1 i.1 j.1) ∧
    (∀ i j : Fin 28, getMat res.2 j.1 i.1 = -getMat res.2 i.1 j.1) := by
  have ha0 : a % 28 < 32 := by omega
  have hb0 : b % 28 < 32 := by omega
  dsimp only [addEdgeKram]
  split_ifs
  · refine ⟨matWellFormed_addMat (matWellFormed_addMat hreWF ha0 sw) hb0 sw, himWF, ?_, hSkew⟩
    intro i j
    rw [getMat_addMat (matWellFormed_addMat hreWF ha0 sw) hb0 ha0 (by omega) (by omega),
      getMat_addMat hreWF ha0 hb0 (by omega) (by omega),
      getMat_addMat (matWellFormed_addMat hreWF ha0 sw) hb0 ha0 (by omega) (by omega),
      getMat_addMat hreWF ha0 hb0 (by omega) (by omega), hSym i j]
    split_ifs <;> omega
  · refine ⟨hreWF, matWellFormed_addMat (matWellFormed_addMat himWF ha0 sw) hb0 (-sw), hSym, ?_⟩
    intro i j
    rw [getMat_addMat (matWellFormed_addMat himWF ha0 sw) hb0 ha0 (by omega) (by omega),
      getMat_addMat himWF ha0 hb0 (by omega) (by omega),
      getMat_addMat (matWellFormed_addMat himWF ha0 sw) hb0 ha0 (by omega) (by omega),
      getMat_addMat himWF ha0 hb0 (by omega) (by omega), hSkew i j]
    split_ifs <;> omega
  · refine ⟨hreWF, matWellFormed_addMat (matWellFormed_addMat himWF ha0 (-sw)) hb0 sw, hSym, ?_⟩
    intro i j
    rw [getMat_addMat (matWellFormed_addMat himWF ha0 (-sw)) hb0 ha0 (by omega) (by omega),
      getMat_addMat himWF ha0 hb0 (by omega) (by omega),
      getMat_addMat (matWellFormed_addMat himWF ha0 (-sw)) hb0 ha0 (by omega) (by omega),
      getMat_addMat himWF ha0 hb0 (by omega) (by omega), hSkew i j]
    split_ifs <;> omega

private lemma applyCutsGo_spec (cs : List ℕ) (ok : Bool) (sw : ℕ)
    (Hre Him : MTree (MTree ℤ)) (hreWF : MatWellFormed Hre) (himWF : MatWellFormed Him)
    (hSym : ∀ i j : Fin 28, getMat Hre j.1 i.1 = getMat Hre i.1 j.1)
    (hSkew : ∀ i j : Fin 28, getMat Him j.1 i.1 = -getMat Him i.1 j.1)
    (y0 y1 : Fin 28 → ℝ)
    (hy0 : ∀ i, y0 i = 1 ∨ y0 i = -1) (hy1 : ∀ i, y1 i = 1 ∨ y1 i = -1) :
    (applyCutsGo cs ok sw Hre Him).1 = true →
    ok = true ∧
    MatWellFormed (applyCutsGo cs ok sw Hre Him).2.2.1 ∧
    MatWellFormed (applyCutsGo cs ok sw Hre Him).2.2.2 ∧
    (∀ i j : Fin 28, getMat (applyCutsGo cs ok sw Hre Him).2.2.1 j.1 i.1 =
      getMat (applyCutsGo cs ok sw Hre Him).2.2.1 i.1 j.1) ∧
    (∀ i j : Fin 28, getMat (applyCutsGo cs ok sw Hre Him).2.2.2 j.1 i.1 =
      -getMat (applyCutsGo cs ok sw Hre Him).2.2.2 i.1 j.1) ∧
    kramQuad (fun i j => (getMat (applyCutsGo cs ok sw Hre Him).2.2.1 i.1 j.1 : ℝ))
      (fun i j => (getMat (applyCutsGo cs ok sw Hre Him).2.2.2 i.1 j.1 : ℝ)) y0 y1 ≤
    kramQuad (fun i j => (getMat Hre i.1 j.1 : ℝ))
      (fun i j => (getMat Him i.1 j.1 : ℝ)) y0 y1 +
      4 * (((applyCutsGo cs ok sw Hre Him).2.1 : ℝ) - (sw : ℝ)) := by
  induction cs generalizing ok sw Hre Him with
  | nil =>
    intro hres
    exact ⟨hres, hreWF, himWF, hSym, hSkew, by simp [applyCutsGo]⟩
  | cons hc rest ih =>
    intro hres
    dsimp only [applyCutsGo] at hres ⊢
    have hfalse : ∀ cs' sw' hr' hi', (applyCutsGo cs' false sw' hr' hi').1 = false := by
      intro cs'; induction cs' with
      | nil => intros; rfl
      | cons _ _ ih' => intros; simp only [applyCutsGo, Bool.false_and]; exact ih' ..
    set i := hc % 64; set j := (hc / 64) % 64; set k := (hc / 4096) % 64
    set sb := (hc / 262144) % 8; set w := hc / 2097152
    set s1 := (sb % 2 == 1); set s2 := ((sb / 2) % 2 == 1); set s3 := ((sb / 4) % 2 == 1)
    have hgood : (ok && decide (i < 56) && decide (j < 56) && decide (k < 56) &&
        (i != j) && (j != k) && (i != k) && decide (0 < w) && (s1 ^^ s2 ^^ s3)) = true := by
      by_contra h
      have hf := Bool.eq_false_iff.mpr h
      rw [hf, hfalse] at hres
      exact Bool.false_ne_true hres
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgood
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok, hi56⟩, hj56⟩, hk56⟩, _⟩, _⟩, _⟩, _⟩, hpar⟩ := hgood
    set w1 : ℤ := if s1 then -(w : ℤ) else (w : ℤ)
    set w2 : ℤ := if s2 then -(w : ℤ) else (w : ℤ)
    set w3 : ℤ := if s3 then -(w : ℤ) else (w : ℤ)
    obtain ⟨hwf1a, hwf1b, hsy1, hsk1⟩ := addEdgeKram_wf_symm hreWF himWF hSym hSkew hi56 hj56 w1
    obtain ⟨hwf2a, hwf2b, hsy2, hsk2⟩ := addEdgeKram_wf_symm hwf1a hwf1b hsy1 hsk1 hj56 hk56 w2
    obtain ⟨hwf3a, hwf3b, hsy3, hsk3⟩ := addEdgeKram_wf_symm hwf2a hwf2b hsy2 hsk2 hi56 hk56 w3
    obtain ⟨_, hwfa, hwfb, hsyf, hskf, hq_rest⟩ :=
      ih _ (sw + w) _ _ hwf3a hwf3b hsy3 hsk3 hres
    refine ⟨hok, hwfa, hwfb, hsyf, hskf, ?_⟩
    have hq1 := kramQuad_add_edge Hre Him hreWF himWF hi56 hj56 w1 y0 y1
    have hq2 := kramQuad_add_edge _ _ hwf1a hwf1b hj56 hk56 w2 y0 y1
    have hq3 := kramQuad_add_edge _ _ hwf2a hwf2b hi56 hk56 w3 y0 y1
    -- Both `y` and `yJ` are `±1`-valued, and `(sgn1, sgn2, sgn3)` has product `-1`.
    let y : Fin 56 → ℝ := fun idx =>
      if h : idx.1 < 28 then y0 ⟨idx.1, h⟩ else y1 ⟨idx.1 - 28, by omega⟩
    let yJ : Fin 56 → ℝ := fun idx =>
      if h : idx.1 < 28 then y1 ⟨idx.1, h⟩ else -y0 ⟨idx.1 - 28, by omega⟩
    have hy_pm : ∀ idx : Fin 56, y idx = 1 ∨ y idx = -1 := fun idx => by
      dsimp only [y]; split_ifs
      · exact hy0 _
      · exact hy1 _
    have hyJ_pm : ∀ idx : Fin 56, yJ idx = 1 ∨ yJ idx = -1 := fun idx => by
      dsimp only [yJ]; split_ifs
      · exact hy1 _
      · rcases hy0 ⟨idx.1 - 28, by omega⟩ with h | h <;> [exact Or.inr (by rw [h]); exact Or.inl (by rw [h]; ring)]
    let r1 : ℝ := if s1 then -1 else 1
    let r2 : ℝ := if s2 then -1 else 1
    let r3 : ℝ := if s3 then -1 else 1
    have hr_prod : r1 * r2 * r3 = -1 := by
      dsimp only [r1, r2, r3]
      have hpar' : (s1 ^^ s2) ≠ s3 := hpar
      revert hpar'
      generalize s1 = b1; generalize s2 = b2; generalize s3 = b3
      cases b1 <;> cases b2 <;> cases b3 <;> intro h <;>
        first | exact (h rfl).elim | norm_num
    have ht1 : r1 * y ⟨i, hi56⟩ * y ⟨j, hj56⟩ + r2 * y ⟨j, hj56⟩ * y ⟨k, hk56⟩ +
        r3 * y ⟨i, hi56⟩ * y ⟨k, hk56⟩ ≤ 1 :=
      tri_cut_le_one (by dsimp only [r1]; split_ifs <;> simp)
        (by dsimp only [r2]; split_ifs <;> simp) (by dsimp only [r3]; split_ifs <;> simp)
        hr_prod (hy_pm _) (hy_pm _) (hy_pm _)
    have ht2 : r1 * yJ ⟨i, hi56⟩ * yJ ⟨j, hj56⟩ + r2 * yJ ⟨j, hj56⟩ * yJ ⟨k, hk56⟩ +
        r3 * yJ ⟨i, hi56⟩ * yJ ⟨k, hk56⟩ ≤ 1 :=
      tri_cut_le_one (by dsimp only [r1]; split_ifs <;> simp)
        (by dsimp only [r2]; split_ifs <;> simp) (by dsimp only [r3]; split_ifs <;> simp)
        hr_prod (hyJ_pm _) (hyJ_pm _) (hyJ_pm _)
    have hw1_eq : (w1 : ℝ) = (w : ℝ) * r1 := by dsimp only [w1, r1]; split_ifs <;> push_cast <;> ring
    have hw2_eq : (w2 : ℝ) = (w : ℝ) * r2 := by dsimp only [w2, r2]; split_ifs <;> push_cast <;> ring
    have hw3_eq : (w3 : ℝ) = (w : ℝ) * r3 := by dsimp only [w3, r3]; split_ifs <;> push_cast <;> ring
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hstep_le :
        2 * (w1 : ℝ) * (y ⟨i, hi56⟩ * y ⟨j, hj56⟩ + yJ ⟨i, hi56⟩ * yJ ⟨j, hj56⟩) +
        2 * (w2 : ℝ) * (y ⟨j, hj56⟩ * y ⟨k, hk56⟩ + yJ ⟨j, hj56⟩ * yJ ⟨k, hk56⟩) +
        2 * (w3 : ℝ) * (y ⟨i, hi56⟩ * y ⟨k, hk56⟩ + yJ ⟨i, hi56⟩ * yJ ⟨k, hk56⟩) ≤ 4 * (w : ℝ) := by
      rw [hw1_eq, hw2_eq, hw3_eq]
      nlinarith
    have hq_cast : ((sw + w : ℕ) : ℝ) = (sw : ℝ) + (w : ℝ) := Nat.cast_add sw w
    rw [hq_cast] at hq_rest
    linarith

/-! ### Part 5. Kronecker Dot-Product Identity & Real Sum-of-Squares + Gershgorin PSD -/

private lemma sum_lt_pow_of_lt {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (j : ℕ)
    (hg : ∀ i < j, g i < B) : ∑ i ∈ Finset.range j, g i * B ^ i < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hlow := ih fun i hi => hg i (by omega)
    have hgj : g j ≤ B - 1 := Nat.le_sub_one_of_lt (hg j (by omega))
    have hmul : g j * B ^ j ≤ (B - 1) * B ^ j := Nat.mul_le_mul_right _ hgj
    have hpow : B ^ (j + 1) = B ^ j + (B - 1) * B ^ j := by
      rw [Nat.pow_succ']
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hB) with ⟨b, rfl⟩
      simp [Nat.succ_mul]; ring
    omega

private lemma base_digit_eq {B M j : ℕ} (hB : 0 < B) (g : ℕ → ℕ)
    (hg : ∀ i < M, g i < B) (hj : j < M) :
    ((∑ i ∈ Finset.range M, g i * B ^ i) / B ^ j) % B = g j := by
  have hsplit : Finset.range M = Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) M) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range j) ({j} ∪ Finset.Ico (j + 1) M) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega
  have hd2 : Disjoint ({j} : Finset ℕ) (Finset.Ico (j + 1) M) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_singleton, Finset.mem_Ico] at hi1 hi2; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hlow := sum_lt_pow_of_lt hB g j (fun i hi => hg i (by omega))
  have hhigh : ∑ i ∈ Finset.Ico (j + 1) M, g i * B ^ i =
      B ^ j * (B * ∑ i ∈ Finset.Ico (j + 1) M, g i * B ^ (i - (j + 1))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hp : B ^ j * B * B ^ (i - (j + 1)) = B ^ i := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    calc g i * B ^ i = g i * (B ^ j * B * B ^ (i - (j + 1))) := by rw [hp]
      _ = B ^ j * B * (g i * B ^ (i - (j + 1))) := by ring
  rw [hhigh]
  have hcomb : (∑ i ∈ Finset.range j, g i * B ^ i) +
      (g j * B ^ j + B ^ j * (B * ∑ i ∈ Finset.Ico (j + 1) M, g i * B ^ (i - (j + 1)))) =
      (∑ i ∈ Finset.range j, g i * B ^ i) +
      B ^ j * (g j + B * ∑ i ∈ Finset.Ico (j + 1) M, g i * B ^ (i - (j + 1))) := by ring
  rw [hcomb, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg j hj)]

/-- Extract lane `t < 28` from a forward Kronecker-packed `Nat`. -/
def kronLane (p : ℕ) (t : Fin 28) : ℕ := (p / B1 ^ t.1) % B1

private lemma unpackRevSumGo_spec (n rem rev s : ℕ) (ok : Bool) :
    (unpackRevSumGo n rem rev s ok).1 = true →
    ok = true ∧
    (∀ k < n, (rem / B1 ^ k) % B1 < 2 * SHIFT) ∧
    rem = ∑ k ∈ Finset.range n, ((rem / B1 ^ k) % B1) * B1 ^ k ∧
    (unpackRevSumGo n rem rev s ok).2.1 =
      rev * B1 ^ n + ∑ k ∈ Finset.range n, ((rem / B1 ^ k) % B1) * B1 ^ (n - 1 - k) ∧
    (unpackRevSumGo n rem rev s ok).2.2 =
      s + ∑ k ∈ Finset.range n, (rem / B1 ^ k) % B1 := by
  induction n generalizing rem rev s ok with
  | zero =>
    intro hres
    simp only [unpackRevSumGo, Bool.and_eq_true, beq_iff_eq] at hres
    exact ⟨hres.1, fun k hk => by omega, by simpa using hres.2, by simp [unpackRevSumGo],
      by simp [unpackRevSumGo]⟩
  | succ n ih =>
    intro hres
    dsimp only [unpackRevSumGo] at hres ⊢
    obtain ⟨hok', hlt, hrem, hrev, hsum⟩ :=
      ih (rem / B1) (rev * B1 + rem % B1) (s + rem % B1) (ok && decide (rem % B1 < 2 * SHIFT)) hres
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok'
    have hdiv_pow : ∀ k, (rem / B1) / B1 ^ k = rem / B1 ^ (k + 1) := fun k => by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    refine ⟨hok'.1, ?_, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hok'.2
      | succ k' => simpa [hdiv_pow] using hlt k' (by omega)
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, mul_one, ← hdiv_pow]
      have hmul : ∑ k ∈ Finset.range n, ((rem / B1) / B1 ^ k % B1) * B1 ^ (k + 1) =
          B1 * ∑ k ∈ Finset.range n, ((rem / B1) / B1 ^ k % B1) * B1 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.pow_succ']; ring
      rw [hmul, ← hrem]
      exact (Nat.div_add_mod rem B1).symm
    · rw [hrev, Finset.sum_range_succ']
      simp only [Nat.div_one, pow_zero, ← hdiv_pow, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      have hsub_eq : ∀ k ∈ Finset.range n,
          ((rem / B1) / B1 ^ k % B1) * B1 ^ (n - (k + 1)) =
          ((rem / B1) / B1 ^ k % B1) * B1 ^ (n - 1 - k) := fun k _ => by
        congr 2; omega
      rw [Finset.sum_congr rfl hsub_eq, Nat.pow_succ']
      ring
    · rw [hsum, Finset.sum_range_succ']
      simp only [Nat.div_one, pow_zero, ← hdiv_pow]
      omega

private lemma kron28_dot_eq {p q : ℕ}
    (hp : (unpackRevSum p).1 = true) (hq : (unpackRevSum q).1 = true) :
    ((p * (unpackRevSum q).2.1) / B27) % B1 = ∑ t : Fin 28, kronLane p t * kronLane q t := by
  obtain ⟨_, hpl, hpeq, _, _⟩ := unpackRevSumGo_spec 28 p 0 0 true hp
  obtain ⟨_, hql, _, hqrev, _⟩ := unpackRevSumGo_spec 28 q 0 0 true hq
  simp only [zero_mul, zero_add] at hqrev
  let u : ℕ → ℕ := fun k => (p / B1 ^ k) % B1
  let v : ℕ → ℕ := fun k => (q / B1 ^ k) % B1
  -- Product `p * rev(q) = ∑_{s ∈ range 55} C_s * B1^s` with `C_s < B1` and `C_27 = ∑_{t<28} u t * v t`.
  let C : ℕ → ℕ := fun s =>
    ∑ t1 ∈ Finset.range 28, ∑ t2 ∈ Finset.range 28,
      if t1 + (27 - t2) = s then u t1 * v t2 else 0
  have hprod : p * (unpackRevSum q).2.1 = ∑ s ∈ Finset.range 55, C s * B1 ^ s := by
    change p * (unpackRevSumGo 28 q 0 0 true).2.1 = _
    rw [hpeq, hqrev, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hstep : ∀ t1 ∈ Finset.range 28,
        ∑ t2 ∈ Finset.range 28, u t1 * B1 ^ t1 * (v t2 * B1 ^ (27 - t2)) =
        ∑ t2 ∈ Finset.range 28, ∑ s ∈ Finset.range 55,
          (if t1 + (27 - t2) = s then u t1 * v t2 else 0) * B1 ^ s := by
      intro t1 ht1
      refine Finset.sum_congr rfl fun t2 ht2 => ?_
      have h1 : t1 < 28 := Finset.mem_range.mp ht1
      have h2 : t2 < 28 := Finset.mem_range.mp ht2
      have hs55 : t1 + (27 - t2) ∈ Finset.range 55 := Finset.mem_range.mpr (by omega)
      have hite : ∀ s ∈ Finset.range 55,
          (if t1 + (27 - t2) = s then u t1 * v t2 else 0) * B1 ^ s =
          if t1 + (27 - t2) = s then u t1 * v t2 * B1 ^ s else 0 := fun s _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq, ite_eq_left hs55, Nat.pow_add]
      ring
    rw [Finset.sum_congr rfl hstep]
    dsimp only [C]
    simp_rw [Finset.sum_mul]
    trans ∑ t1 ∈ Finset.range 28, ∑ s ∈ Finset.range 55, ∑ t2 ∈ Finset.range 28,
        (if t1 + (27 - t2) = s then u t1 * v t2 else 0) * B1 ^ s
    · exact Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
    · exact Finset.sum_comm
  have hC_lt : ∀ s < 55, C s < B1 := by
    intro s _
    have hle : C s ≤ ∑ t1 ∈ Finset.range 28, (2 * SHIFT) * (2 * SHIFT) := by
      refine Finset.sum_le_sum fun t1 ht1 => ?_
      have ht1' : t1 < 28 := Finset.mem_range.mp ht1
      have hrow : ∑ t2 ∈ Finset.range 28, (if t1 + (27 - t2) = s then u t1 * v t2 else 0) ≤
          (2 * SHIFT) * (2 * SHIFT) := by
        by_cases hex : ∃ t2 ∈ Finset.range 28, t1 + (27 - t2) = s
        · obtain ⟨t2₀, ht2₀, heq₀⟩ := hex
          have huniq : ∀ t2 ∈ Finset.range 28, t1 + (27 - t2) = s ↔ t2 = t2₀ := fun t2 ht2 => by
            have := Finset.mem_range.mp ht2; have := Finset.mem_range.mp ht2₀; omega
          have hrew : ∀ t2 ∈ Finset.range 28,
              (if t1 + (27 - t2) = s then u t1 * v t2 else 0) =
              if t2 = t2₀ then u t1 * v t2₀ else 0 := fun t2 ht2 => by
            by_cases h : t2 = t2₀
            · subst h; simp [heq₀]
            · have hne : t1 + (27 - t2) ≠ s := fun hh => h ((huniq t2 ht2).mp hh)
              simp [h, hne]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq', ite_eq_left ht2₀]
          exact Nat.le_of_lt (Nat.mul_lt_mul'' (hpl t1 ht1') (hql t2₀ (Finset.mem_range.mp ht2₀)))
        · push Not at hex
          have hz : ∀ t2 ∈ Finset.range 28, (if t1 + (27 - t2) = s then u t1 * v t2 else 0) = 0 :=
            fun t2 ht2 => ite_eq_right (hex t2 ht2)
          rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
          exact Nat.zero_le _
      exact hrow
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have hnum : 28 * ((2 * SHIFT) * (2 * SHIFT)) < B1 := by decide
    omega
  have hC27 : C 27 = ∑ t : Fin 28, kronLane p t * kronLane q t := by
    change C 27 = ∑ t : Fin 28, u t.1 * v t.1
    rw [Fin.sum_univ_eq_sum_range (fun t => u t * v t) 28]
    dsimp only [C]
    refine Finset.sum_congr rfl fun t1 ht1 => ?_
    have h1 : t1 < 28 := Finset.mem_range.mp ht1
    have hrew : ∀ t2 ∈ Finset.range 28,
        (if t1 + (27 - t2) = 27 then u t1 * v t2 else 0) =
        if t1 = t2 then u t1 * v t1 else 0 := fun t2 ht2 => by
      have h2 : t2 < 28 := Finset.mem_range.mp ht2
      have hiff : t1 + (27 - t2) = 27 ↔ t1 = t2 := by omega
      by_cases h : t1 = t2
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h]
      · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq, ite_eq_left ht1]
  rw [hprod, B27, base_digit_eq (by decide) C hC_lt (by omega), hC27]

private lemma kram_sos_gershgorin_nonneg {K : ℕ} (hK : 0 < K)
    (Hre Him : Fin 28 → Fin 28 → ℝ)
    (hSym : ∀ i j, Hre j i = Hre i j) (hSkew : ∀ i j, Him j i = -Him i j)
    (A B : Fin 28 → Fin 28 → ℝ)
    (hDD : ∀ i : Fin 28,
      ∑ j ∈ Finset.univ.erase i,
        (|(K : ℝ) ^ 2 * Hre i j - ∑ t : Fin 28, (A i t * A j t + B i t * B j t)| +
         |(K : ℝ) ^ 2 * Him i j - ∑ t : Fin 28, (B i t * A j t - A i t * B j t)|) ≤
      (K : ℝ) ^ 2 * Hre i i - ∑ t : Fin 28, (A i t * A i t + B i t * B i t))
    (y0 y1 : Fin 28 → ℝ) :
    0 ≤ kramQuad Hre Him y0 y1 := by
  let Rre : Fin 28 → Fin 28 → ℝ := fun i j =>
    (K : ℝ) ^ 2 * Hre i j - ∑ t : Fin 28, (A i t * A j t + B i t * B j t)
  let Rim : Fin 28 → Fin 28 → ℝ := fun i j =>
    (K : ℝ) ^ 2 * Him i j - ∑ t : Fin 28, (B i t * A j t - A i t * B j t)
  have hRre_sym : ∀ i j, Rre j i = Rre i j := fun i j => by
    dsimp only [Rre]; rw [hSym i j]; congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  have hRim_skew : ∀ i j, Rim j i = -Rim i j := fun i j => by
    dsimp only [Rim]; rw [hSkew i j]
    have : ∑ t : Fin 28, (B j t * A i t - A j t * B i t) =
        -(∑ t : Fin 28, (B i t * A j t - A i t * B j t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [this]; ring
  have hRim_diag : ∀ i, Rim i i = 0 := fun i => by
    have := hRim_skew i i; linarith
  -- Step 1: `K^2 * kramQuad Hre Him y0 y1 = SOS + kramQuad Rre Rim y0 y1`.
  have hsos :
      (K : ℝ) ^ 2 * kramQuad Hre Him y0 y1 =
      (∑ t : Fin 28, ((∑ i : Fin 28, (A i t * y0 i - B i t * y1 i)) ^ 2 +
                      (∑ i : Fin 28, (B i t * y0 i + A i t * y1 i)) ^ 2)) +
      kramQuad Rre Rim y0 y1 := by
    have hexp :
        ∑ t : Fin 28, ((∑ i : Fin 28, (A i t * y0 i - B i t * y1 i)) ^ 2 +
                       (∑ i : Fin 28, (B i t * y0 i + A i t * y1 i)) ^ 2) =
        (∑ i : Fin 28, ∑ j : Fin 28, (∑ t : Fin 28, (A i t * A j t + B i t * B j t)) *
          (y0 i * y0 j + y1 i * y1 j)) +
        (∑ i : Fin 28, ∑ j : Fin 28, (∑ t : Fin 28, (B i t * A j t - A i t * B j t)) *
          (y0 i * y1 j - y1 i * y0 j)) := by
      have hL : ∑ t : Fin 28, ((∑ i : Fin 28, (A i t * y0 i - B i t * y1 i)) ^ 2 +
          (∑ i : Fin 28, (B i t * y0 i + A i t * y1 i)) ^ 2) =
          ∑ t : Fin 28, ∑ i : Fin 28, ∑ j : Fin 28,
            ((A i t * y0 i - B i t * y1 i) * (A j t * y0 j - B j t * y1 j) +
             (B i t * y0 i + A i t * y1 i) * (B j t * y0 j + A j t * y1 j)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hL, Finset.sum_comm]
      have hswap2 : ∀ i : Fin 28,
          ∑ t : Fin 28, ∑ j : Fin 28,
            ((A i t * y0 i - B i t * y1 i) * (A j t * y0 j - B j t * y1 j) +
             (B i t * y0 i + A i t * y1 i) * (B j t * y0 j + A j t * y1 j)) =
          ∑ j : Fin 28, ∑ t : Fin 28,
            ((A i t * A j t + B i t * B j t) * (y0 i * y0 j + y1 i * y1 j) +
             (B i t * A j t - A i t * B j t) * (y0 i * y1 j - y1 i * y0 j)) := fun i => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      rw [Finset.sum_congr rfl fun i _ => hswap2 i]
      have hsep : ∀ i j : Fin 28,
          ∑ t : Fin 28, ((A i t * A j t + B i t * B j t) * (y0 i * y0 j + y1 i * y1 j) +
            (B i t * A j t - A i t * B j t) * (y0 i * y1 j - y1 i * y0 j)) =
          (∑ t : Fin 28, (A i t * A j t + B i t * B j t)) * (y0 i * y0 j + y1 i * y1 j) +
          (∑ t : Fin 28, (B i t * A j t - A i t * B j t)) * (y0 i * y1 j - y1 i * y0 j) := fun i j => by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsep i j]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hexp]
    unfold kramQuad
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    dsimp only [Rre, Rim]
    have hsplit_re :
        (∑ i : Fin 28, ∑ j : Fin 28, (K : ℝ) ^ 2 * (Hre i j * (y0 i * y0 j + y1 i * y1 j))) =
        (∑ i : Fin 28, ∑ j : Fin 28, (∑ t : Fin 28, (A i t * A j t + B i t * B j t)) *
          (y0 i * y0 j + y1 i * y1 j)) +
        (∑ i : Fin 28, ∑ j : Fin 28,
          ((K : ℝ) ^ 2 * Hre i j - ∑ t : Fin 28, (A i t * A j t + B i t * B j t)) *
          (y0 i * y0 j + y1 i * y1 j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsplit_im :
        (∑ i : Fin 28, ∑ j : Fin 28, (K : ℝ) ^ 2 * (Him i j * (y0 i * y1 j - y1 i * y0 j))) =
        (∑ i : Fin 28, ∑ j : Fin 28, (∑ t : Fin 28, (B i t * A j t - A i t * B j t)) *
          (y0 i * y1 j - y1 i * y0 j)) +
        (∑ i : Fin 28, ∑ j : Fin 28,
          ((K : ℝ) ^ 2 * Him i j - ∑ t : Fin 28, (B i t * A j t - A i t * B j t)) *
          (y0 i * y1 j - y1 i * y0 j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_re, hsplit_im]
    ring
  -- Step 2: `kramQuad Rre Rim y0 y1 ≥ 0` by real Gershgorin / AM-GM (`2 a b ≥ -(a^2 + b^2)`).
  have hR_nn : 0 ≤ kramQuad Rre Rim y0 y1 := by
    have ham : ∀ r a b : ℝ, -(|r| * ((a ^ 2 + b ^ 2) / 2)) ≤ r * (a * b) := fun r a b => by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr]
        have hsq : 0 ≤ r * (a + b) ^ 2 := mul_nonneg hr (sq_nonneg _)
        nlinarith
      · rw [abs_of_neg hr]
        have hsq : 0 ≤ (-r) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        nlinarith
    have hoff : ∀ i : Fin 28, ∀ j ∈ Finset.univ.erase i,
        -(|Rre i j| * ((y0 i ^ 2 + y0 j ^ 2) / 2 + (y1 i ^ 2 + y1 j ^ 2) / 2) +
          |Rim i j| * ((y0 i ^ 2 + y1 j ^ 2) / 2 + (y1 i ^ 2 + y0 j ^ 2) / 2)) ≤
        Rre i j * (y0 i * y0 j + y1 i * y1 j) + Rim i j * (y0 i * y1 j - y1 i * y0 j) := by
      intro i j _
      have h1 := ham (Rre i j) (y0 i) (y0 j)
      have h2 := ham (Rre i j) (y1 i) (y1 j)
      have h3 := ham (Rim i j) (y0 i) (y1 j)
      have h4 := ham (-Rim i j) (y1 i) (y0 j)
      rw [abs_neg] at h4
      linarith
    have hsplit : kramQuad Rre Rim y0 y1 =
        (∑ i : Fin 28, Rre i i * (y0 i ^ 2 + y1 i ^ 2)) +
        ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
          (Rre i j * (y0 i * y0 j + y1 i * y1 j) + Rim i j * (y0 i * y1 j - y1 i * y0 j)) := by
      unfold kramQuad
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ i : Fin 28,
          (∑ j : Fin 28, Rre i j * (y0 i * y0 j + y1 i * y1 j)) +
          (∑ j : Fin 28, Rim i j * (y0 i * y1 j - y1 i * y0 j)) =
          Rre i i * (y0 i ^ 2 + y1 i ^ 2) +
          ∑ j ∈ Finset.univ.erase i,
            (Rre i j * (y0 i * y0 j + y1 i * y1 j) + Rim i j * (y0 i * y1 j - y1 i * y0 j)) := by
        intro i
        rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hRim_diag i]
        ring
      simp_rw [hrow, Finset.sum_add_distrib]
    have hlb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j hj => hoff i j hj
    -- Symmetrize the `|Rre i j|` and `|Rim i j|` sums over `i ≠ j`!
    have hsym_abs :
        ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
          (|Rre i j| * ((y0 i ^ 2 + y0 j ^ 2) / 2 + (y1 i ^ 2 + y1 j ^ 2) / 2) +
           |Rim i j| * ((y0 i ^ 2 + y1 j ^ 2) / 2 + (y1 i ^ 2 + y0 j ^ 2) / 2)) =
        ∑ i : Fin 28, (∑ j ∈ Finset.univ.erase i, (|Rre i j| + |Rim i j|)) * (y0 i ^ 2 + y1 i ^ 2) := by
      have hzero_diag : ∀ f : Fin 28 → Fin 28 → ℝ, (∀ i, f i i = 0) →
          ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i : Fin 28, ∑ j : Fin 28, f i j := by
        intro f hf
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hf i, zero_add]
      have hswap : ∀ (c : Fin 28 → Fin 28 → ℝ), (∀ i j, c j i = c i j) →
          ∀ (p q : Fin 28 → ℝ),
          ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * ((p i + p j) / 2) =
          ∑ i : Fin 28, (∑ j ∈ Finset.univ.erase i, c i j) * p i := by
        intro c hc p _
        have h1 : ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * ((p i + p j) / 2) =
            (∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * (p i / 2)) +
            (∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * (p j / 2)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * (p j / 2) =
            ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i, c i j * (p i / 2) := by
          let g : Fin 28 → Fin 28 → ℝ := fun i j => if i = j then 0 else c i j * (p j / 2)
          have hg1 : ∀ i, ∑ j ∈ Finset.univ.erase i, c i j * (p j / 2) = ∑ j : Fin 28, g i j := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [g, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => by
              have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              simp [hne]
          rw [Finset.sum_congr rfl fun i _ => hg1 i, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [g, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ j := Finset.ne_of_mem_erase hi
            simp [hne, hc i j]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hc1 : ∀ i j, |Rre j i| = |Rre i j| := fun i j => by rw [hRre_sym i j]
      have hc2 : ∀ i j, |Rim j i| = |Rim i j| := fun i j => by rw [hRim_skew i j, abs_neg]
      have hs1 := hswap (fun i j => |Rre i j|) hc1 (fun i => y0 i ^ 2 + y1 i ^ 2) (fun _ => 0)
      have hs2 := hswap (fun i j => |Rim i j|) hc2 (fun i => y0 i ^ 2 + y1 i ^ 2) (fun _ => 0)
      have hlhs :
          ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
            (|Rre i j| * ((y0 i ^ 2 + y0 j ^ 2) / 2 + (y1 i ^ 2 + y1 j ^ 2) / 2) +
             |Rim i j| * ((y0 i ^ 2 + y1 j ^ 2) / 2 + (y1 i ^ 2 + y0 j ^ 2) / 2)) =
          (∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
            |Rre i j| * (((y0 i ^ 2 + y1 i ^ 2) + (y0 j ^ 2 + y1 j ^ 2)) / 2)) +
          (∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
            |Rim i j| * (((y0 i ^ 2 + y1 i ^ 2) + (y0 j ^ 2 + y1 j ^ 2)) / 2)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs, hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib, add_mul]
    have hneg_lb : -(∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
        (|Rre i j| * ((y0 i ^ 2 + y0 j ^ 2) / 2 + (y1 i ^ 2 + y1 j ^ 2) / 2) +
         |Rim i j| * ((y0 i ^ 2 + y1 j ^ 2) / 2 + (y1 i ^ 2 + y0 j ^ 2) / 2))) ≤
        ∑ i : Fin 28, ∑ j ∈ Finset.univ.erase i,
          (Rre i j * (y0 i * y0 j + y1 i * y1 j) + Rim i j * (y0 i * y1 j - y1 i * y0 j)) := by
      rw [← Finset.sum_neg_distrib]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Finset.sum_neg_distrib])) hlb
    rw [hsym_abs] at hneg_lb
    have hdd_sum : 0 ≤ ∑ i : Fin 28,
        (Rre i i - ∑ j ∈ Finset.univ.erase i, (|Rre i j| + |Rim i j|)) * (y0 i ^ 2 + y1 i ^ 2) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hDD i)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hdd_sum
    linarith
  have hsos_nn : 0 ≤ ∑ t : Fin 28, ((∑ i : Fin 28, (A i t * y0 i - B i t * y1 i)) ^ 2 +
      (∑ i : Fin 28, (B i t * y0 i + A i t * y1 i)) ^ 2) :=
    Finset.sum_nonneg fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  nlinarith

/-! ### Part 6. Linking `buildBaseMats` & `checkRow` to `q7minus_orbit_cert_sound` -/

private lemma buildColLoop_spec (ym Q mu i' p0 : ℕ) (di : ℤ) (o0t : MTree ℕ)
    (n : ℕ) (hn : n ≤ 28) (rRe rIm : MTree ℤ) (hreD : rRe.HasDepth 5) (himD : rIm.HasDepth 5) :
    let res := buildColLoop ym Q mu i' p0 di o0t n rRe rIm
    res.1.HasDepth 5 ∧ res.2.HasDepth 5 ∧
    (∀ j < n,
      res.1.get 0 j =
        (if i' == j then (mu : ℤ) - di
         else if comm4 p0 (o0t.get 0 j) then
           if bitAt ym (sCodeToW (p0 ^^^ o0t.get 0 j) - 1) ^^ lineNeg4 p0 (o0t.get 0 j)
           then (Q : ℤ) else -(Q : ℤ)
         else 0) ∧
      res.2.get 0 j =
        (if comm4 p0 (o0t.get 0 j ^^^ 1) then
           if bitAt ym (sCodeToW (p0 ^^^ (o0t.get 0 j ^^^ 1)) - 1) ^^ lineNeg4 p0 (o0t.get 0 j ^^^ 1)
           then (Q : ℤ) else -(Q : ℤ)
         else 0)) ∧
    (∀ j, n ≤ j → j < 32 → res.1.get 0 j = rRe.get 0 j ∧ res.2.get 0 j = rIm.get 0 j) := by
  induction n generalizing rRe rIm with
  | zero => exact ⟨hreD, himD, fun j hj => by omega, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    dsimp only [buildColLoop]
    have hn32 : n < 2 ^ 5 := by omega
    obtain ⟨h1, h2, hlt, hge⟩ := ih (by omega) _ _
      (MTree.hasDepth_modify hreD _ _) (MTree.hasDepth_modify himD _ _)
    refine ⟨h1, h2, ?_, ?_⟩
    · intro j hj
      by_cases hjn : j < n
      · exact hlt j hjn
      · have heq : j = n := by omega
        subst heq
        obtain ⟨hr1, hr2⟩ := hge j (le_refl j) hn32
        rw [hr1, hr2, MTree.get_modify hreD 0 _ hn32 hn32, MTree.get_modify himD 0 _ hn32 hn32]
        simp
    · intro j hnj hj32
      have hne : n ≠ j := by omega
      obtain ⟨hr1, hr2⟩ := hge j (by omega) hj32
      rw [hr1, hr2, MTree.get_modify hreD 0 _ hn32 hj32, MTree.get_modify himD 0 _ hn32 hj32]
      simp [hne]

private lemma matWellFormed_setRow {m : MTree (MTree ℤ)} (hm : MatWellFormed m)
    {row : MTree ℤ} (hrow : row.HasDepth 5) {n : ℕ} (hn : n < 2 ^ 5) :
    MatWellFormed (m.modify (fun _ => row) n) := by
  refine ⟨MTree.hasDepth_modify hm.1 _ _, fun r hr => ?_⟩
  rw [MTree.get_modify hm.1 _ _ hn hr]; split_ifs
  · exact hrow
  · exact hm.2 r hr

private lemma buildRowLoop_spec (ym Q mu : ℕ) (o0t : MTree ℕ) (dt : MTree ℤ)
    (k : ℕ) (hk : k ≤ 28) (n : ℕ) (hn : n ≤ 28) (hre him : MTree (MTree ℤ))
    (hreWF : MatWellFormed hre) (himWF : MatWellFormed him) :
    let res := buildRowLoop ym Q mu o0t dt k n hre him
    MatWellFormed res.1 ∧ MatWellFormed res.2 ∧
    (∀ i < n, ∀ j < k,
      getMat res.1 i j =
        (if i == j then (mu : ℤ) - dt.get 0 i
         else if comm4 (o0t.get 0 i) (o0t.get 0 j) then
           if bitAt ym (sCodeToW (o0t.get 0 i ^^^ o0t.get 0 j) - 1) ^^
             lineNeg4 (o0t.get 0 i) (o0t.get 0 j)
           then (Q : ℤ) else -(Q : ℤ)
         else 0) ∧
      getMat res.2 i j =
        (if comm4 (o0t.get 0 i) (o0t.get 0 j ^^^ 1) then
           if bitAt ym (sCodeToW (o0t.get 0 i ^^^ (o0t.get 0 j ^^^ 1)) - 1) ^^
             lineNeg4 (o0t.get 0 i) (o0t.get 0 j ^^^ 1)
           then (Q : ℤ) else -(Q : ℤ)
         else 0)) ∧
    (∀ i, n ≤ i → i < 32 → ∀ j < 32,
      getMat res.1 i j = getMat hre i j ∧ getMat res.2 i j = getMat him i j) := by
  induction n generalizing hre him with
  | zero => exact ⟨hreWF, himWF, fun i hi => by omega, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    dsimp only [buildRowLoop]
    have hn32 : n < 2 ^ 5 := by omega
    obtain ⟨hc1, hc2, hclt, _⟩ := buildColLoop_spec ym Q mu n (o0t.get 0 n) (dt.get 0 n) o0t k
      hk (MTree.mkConst 0 5) (MTree.mkConst 0 5)
      (MTree.hasDepth_mkConst 0 5) (MTree.hasDepth_mkConst 0 5)
    generalize buildColLoop ym Q mu n (o0t.get 0 n) (dt.get 0 n) o0t k
      (MTree.mkConst 0 5) (MTree.mkConst 0 5) = col at hc1 hc2 hclt ⊢
    rcases col with ⟨rRe, rIm⟩
    obtain ⟨hw1, hw2, hlt, hge⟩ := ih (by omega)
      (hre.modify (fun _ => rRe) n) (him.modify (fun _ => rIm) n)
      (matWellFormed_setRow hreWF hc1 hn32) (matWellFormed_setRow himWF hc2 hn32)
    refine ⟨hw1, hw2, ?_, ?_⟩
    · intro i hi j hj
      by_cases hin : i < n
      · exact hlt i hin j hj
      · have heq : i = n := by omega
        subst heq
        obtain ⟨hr1, hr2⟩ := hge i (le_refl i) hn32 j (by omega)
        unfold getMat at hr1 hr2 ⊢
        rw [hr1, hr2, MTree.get_modify hreWF.1 _ _ hn32 hn32, MTree.get_modify himWF.1 _ _ hn32 hn32]
        simp only [↓reduceIte]
        exact hclt j hj
    · intro i hni hi32 j hj32
      have hne : n ≠ i := by omega
      obtain ⟨hr1, hr2⟩ := hge i (by omega) hi32 j hj32
      unfold getMat at hr1 hr2 ⊢
      rw [hr1, hr2, MTree.get_modify hreWF.1 _ _ hn32 hi32, MTree.get_modify himWF.1 _ _ hn32 hi32]
      simp [hne]

private lemma foldl_tree_load {α β : Type} (f : α → β) (xs : List α) (i0 : ℕ) (dflt : β)
    (t : MTree β) (ht : t.HasDepth 5) (hlen : i0 + xs.length ≤ 32) :
    let res := xs.foldl (fun (i, tr) v => (i + 1, tr.modify (fun _ => f v) i)) (i0, t)
    res.1 = i0 + xs.length ∧ res.2.HasDepth 5 ∧
    (∀ k (hk : k < xs.length), res.2.get dflt (i0 + k) = f xs[k]) ∧
    (∀ j < i0, res.2.get dflt j = t.get dflt j) := by
  induction xs generalizing i0 t with
  | nil => exact ⟨by simp, ht, fun k hk => by simp at hk, fun _ _ => rfl⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hi32 : i0 < 2 ^ 5 := by simp at hlen; omega
    obtain ⟨h1, h2, h3, h4⟩ := ih (i0 + 1) _ (MTree.hasDepth_modify ht _ _) (by simp at hlen; omega)
    refine ⟨by simp only [List.length_cons]; rw [h1]; omega, h2, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [add_zero, List.getElem_cons_zero]
        rw [h4 i0 (by omega), MTree.get_modify ht dflt _ hi32 hi32, ite_eq_left rfl]
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hidx : i0 + (k' + 1) = (i0 + 1) + k' := by omega
        rw [hidx]; simpa using h3 k' hk'
    · intro j hj
      have hj32 : j < 2 ^ 5 := by omega
      have hne : i0 ≠ j := by omega
      rw [h4 j (by omega), MTree.get_modify ht dflt _ hi32 hj32, ite_eq_right hne]

private lemma buildBaseMats_spec (ym Q mu : ℕ) (d28B : List ℕ) (hdlen : d28B.length = 28) :
    let res := buildBaseMats ym Q mu d28B
    MatWellFormed res.1 ∧ MatWellFormed res.2 ∧
    (∀ i j : Fin 28,
      getMat res.1 i.1 j.1 =
        (if i = j then (mu : ℤ) - ((d28B[i.1]'(by omega) : ℤ) - (hBias : ℤ)) else 0) -
          (Q : ℤ) * lambdaEntry ym (loIdx i) (loIdx j) ∧
      getMat res.2 i.1 j.1 = -(Q : ℤ) * lambdaEntry ym (loIdx i) (hiIdx j)) := by
  have ho0_len : o0Codes.length = 28 := by decide
  obtain ⟨_, _, ho0_get, _⟩ := foldl_tree_load id o0Codes 0 0 (MTree.mkConst 0 5)
    (MTree.hasDepth_mkConst 0 5) (by omega)
  obtain ⟨_, _, hdt_get, _⟩ := foldl_tree_load (fun v : ℕ => (v : ℤ) - (hBias : ℤ)) d28B 0 0
    (MTree.mkConst 0 5) (MTree.hasDepth_mkConst 0 5) (by omega)
  obtain ⟨hw1, hw2, hget, _⟩ := buildRowLoop_spec ym Q mu _ _ 28 (le_refl 28) 28 (le_refl 28)
    _ _ matWellFormed_mkZero matWellFormed_mkZero
  refine ⟨hw1, hw2, fun i j => ?_⟩
  obtain ⟨hr, hi⟩ := hget i.1 i.2 j.1 j.2
  have hoi : (o0Codes.foldl (fun (i, t) c => (i + 1, t.modify (fun _ => c) i))
      (0, MTree.mkConst 0 5)).2.get 0 i.1 = o56Code (loIdx i) := by
    have h1 := ho0_get i.1 (by omega)
    simp only [zero_add, id_eq] at h1
    rw [h1]
    simp only [o56Code, loIdx, i.2, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (l := o0Codes) (by omega)]; rfl
  have hoj : (o0Codes.foldl (fun (i, t) c => (i + 1, t.modify (fun _ => c) i))
      (0, MTree.mkConst 0 5)).2.get 0 j.1 = o56Code (loIdx j) := by
    have h1 := ho0_get j.1 (by omega)
    simp only [zero_add, id_eq] at h1
    rw [h1]
    simp only [o56Code, loIdx, j.2, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (l := o0Codes) (by omega)]; rfl
  have hoj1 : o56Code (loIdx j) ^^^ 1 = o56Code (hiIdx j) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp kramers_block_pairs_ok i (List.mem_finRange i))
      j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hq1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    exact hq1.symm
  have hdi : (d28B.foldl (fun (i, t) v => (i + 1, t.modify (fun _ => (v : ℤ) - (hBias : ℤ)) i))
      (0, MTree.mkConst 0 5)).2.get 0 i.1 = (d28B[i.1]'(by omega) : ℤ) - (hBias : ℤ) := by
    simpa using hdt_get i.1 (by omega)
  have hne_lh : loIdx i ≠ hiIdx j := fun heq => by
    have := congrArg Fin.val heq; simp [loIdx, hiIdx] at this; omega
  constructor
  · dsimp only [buildBaseMats]
    rw [hr, hoi, hoj, hdi]
    unfold lambdaEntry
    by_cases hij : i = j
    · subst hij
      simp [loIdx]
    · have hne_val : (i.1 == j.1) = false := beq_eq_false_iff_ne.mpr (fun h => hij (Fin.ext h))
      have hne_lo : loIdx i ≠ loIdx j := fun h => hij (Fin.ext (by simpa [loIdx] using congrArg Fin.val h))
      simp only [hij, ↓reduceIte, hne_val, Bool.false_eq_true, zero_sub, hne_lo, ne_eq,
        not_false_eq_true, true_and]
      cases hcm : comm4 (o56Code (loIdx i)) (o56Code (loIdx j))
      · simp
      · simp only [↓reduceIte]
        cases bitAt ym (sCodeToW (o56Code (loIdx i) ^^^ o56Code (loIdx j)) - 1) <;>
          cases lineNeg4 (o56Code (loIdx i)) (o56Code (loIdx j)) <;> simp
  · dsimp only [buildBaseMats]
    rw [hi, hoi, hoj, hoj1]
    unfold lambdaEntry
    simp only [hne_lh, ne_eq, not_false_eq_true, true_and]
    cases hcm : comm4 (o56Code (loIdx i)) (o56Code (hiIdx j))
    · simp
    · simp only [↓reduceIte]
      cases bitAt ym (sCodeToW (o56Code (loIdx i) ^^^ o56Code (hiIdx j)) - 1) <;>
        cases lineNeg4 (o56Code (loIdx i)) (o56Code (hiIdx j)) <;> simp

private lemma unpackAllGo_spec (ps : List ℕ) (ok : Bool) (revs sums : List ℕ) :
    (unpackAllGo ps ok revs sums).1 = true →
    ok = true ∧
    (∀ p ∈ ps, (unpackRevSum p).1 = true) ∧
    (unpackAllGo ps ok revs sums).2.1 = revs.reverse ++ ps.map (fun p => (unpackRevSum p).2.1) ∧
    (unpackAllGo ps ok revs sums).2.2 = sums.reverse ++ ps.map (fun p => (unpackRevSum p).2.2) := by
  induction ps generalizing ok revs sums with
  | nil =>
    intro hres
    exact ⟨hres, (fun _ h => nomatch h), by simp [unpackAllGo], by simp [unpackAllGo]⟩
  | cons p rest ih =>
    intro hres
    dsimp only [unpackAllGo] at hres ⊢
    obtain ⟨hok', hall, hrv, hsm⟩ := ih (ok && (unpackRevSum p).1)
      ((unpackRevSum p).2.1 :: revs) ((unpackRevSum p).2.2 :: sums) hres
    rw [Bool.and_eq_true] at hok'
    refine ⟨hok'.1, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hok'.2
      · exact hall x hxr
    · rw [hrv]; simp [List.reverse_cons, List.append_assoc]
    · rw [hsm]; simp [List.reverse_cons, List.append_assoc]

private lemma diffAbs_cast (x y : ℕ) : (diffAbs x y : ℝ) = |(x : ℝ) - (y : ℝ)| := by
  unfold diffAbs
  split_ifs with h
  · have hR : (x : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have hgt : y ≤ x := by omega
    have hR : (y : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hgt
    rw [Nat.cast_sub hgt, abs_of_nonneg (by linarith)]

private lemma checkRowGo_spec (K : ℕ) (i : Fin 28) (Af Bf : List ℕ)
    (hAfLen : Af.length = 28) (hBfLen : Bf.length = 28)
    (hAfOk : ∀ p ∈ Af, (unpackRevSum p).1 = true)
    (hBfOk : ∀ p ∈ Bf, (unpackRevSum p).1 = true)
    (rRe rIm : MTree ℤ)
    (m : ℕ) (hm : m ≤ 28)
    (ars brs sas sbs : List ℕ)
    (hars : ars = (Af.drop (28 - m)).map (fun p => (unpackRevSum p).2.1))
    (hbrs : brs = (Bf.drop (28 - m)).map (fun p => (unpackRevSum p).2.1))
    (hsas : sas = (Af.drop (28 - m)).map (fun p => (unpackRevSum p).2.2))
    (hsbs : sbs = (Bf.drop (28 - m)).map (fun p => (unpackRevSum p).2.2))
    (ok : Bool) (dPos dNeg off : ℕ) :
    let afi := Af[i.1]'(by omega)
    let bfi := Bf[i.1]'(by omega)
    let sai := (unpackRevSum afi).2.2
    let sbi := (unpackRevSum bfi).2.2
    let A : Fin 28 → Fin 28 → ℝ := fun r t => (kronLane (Af[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ)
    let B : Fin 28 → Fin 28 → ℝ := fun r t => (kronLane (Bf[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ)
    let Rre : Fin 28 → ℝ := fun j =>
      (K : ℝ) ^ 2 * ((rRe.get (0 : ℤ) j.1 : ℤ) : ℝ) - ∑ t : Fin 28, (A i t * A j t + B i t * B j t)
    let Rim : Fin 28 → ℝ := fun j =>
      (K : ℝ) ^ 2 * ((rIm.get (0 : ℤ) j.1 : ℤ) : ℝ) - ∑ t : Fin 28, (B i t * A j t - A i t * B j t)
    checkRowGo (K * K) (K * K * hBias) i.1 afi bfi sai sbi rRe rIm (28 - m)
      ars brs sas sbs ok dPos dNeg off = true →
    ok = true ∧
    (off : ℝ) + (∑ j ∈ Finset.univ.filter (fun j : Fin 28 => 28 - m ≤ j.1 ∧ j ≠ i),
        (|Rre j| + |Rim j|)) + (if i.1 < 28 - m then (dNeg : ℝ) else 0) ≤
      (if i.1 < 28 - m then (dPos : ℝ) else Rre i) := by
  dsimp only
  induction m generalizing ars brs sas sbs ok dPos dNeg off with
  | zero =>
    intro hres
    have hdropA : Af.drop 28 = [] := List.drop_eq_nil_of_le (by omega)
    have hdropB : Bf.drop 28 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropA] at hars hsas; rw [hdropB] at hbrs hsbs
    subst hars; subst hbrs; subst hsas; subst hsbs
    simp only [List.map_nil, checkRowGo, Bool.and_eq_true, decide_eq_true_eq] at hres
    have hi28 : i.1 < 28 := i.2
    have hfilt : (Finset.univ.filter fun j : Fin 28 => 28 ≤ j.1 ∧ j ≠ i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := j.2; omega
    simp only [Nat.sub_zero, hfilt, Finset.sum_empty, add_zero, hi28, ↓reduceIte]
    exact ⟨hres.1, by exact_mod_cast (show off + dNeg ≤ dPos by omega)⟩
  | succ m ih =>
    intro hres
    set j0 := 28 - (m + 1)
    have hj0_lt : j0 < 28 := by omega
    let jFin : Fin 28 := ⟨j0, hj0_lt⟩
    have hdropA : Af.drop j0 = Af[j0]'(by omega) :: Af.drop (28 - m) := by
      have h1 : 28 - m = j0 + 1 := by omega
      rw [h1]; exact List.drop_eq_getElem_cons (by omega)
    have hdropB : Bf.drop j0 = Bf[j0]'(by omega) :: Bf.drop (28 - m) := by
      have h1 : 28 - m = j0 + 1 := by omega
      rw [h1]; exact List.drop_eq_getElem_cons (by omega)
    rw [hdropA, List.map_cons] at hars hsas
    rw [hdropB, List.map_cons] at hbrs hsbs
    have hlen_tail : ((Af.drop (28 - m)).map (fun p => (unpackRevSum p).2.1)).length = m := by
      simp [hAfLen]; omega
    have hj_idx : 28 - (((Af.drop (28 - m)).map (fun p => (unpackRevSum p).2.1)).length + 1) = j0 := by
      rw [hlen_tail]
    -- Compute exact real identities for `posRe - negRe = Rre jFin` and `posIm - negIm = Rim jFin`!
    set afi := Af[i.1]'(by omega); set bfi := Bf[i.1]'(by omega)
    set afj := Af[j0]'(by omega); set bfj := Bf[j0]'(by omega)
    have hafi_ok : (unpackRevSum afi).1 = true := hAfOk afi (List.getElem_mem _)
    have hbfi_ok : (unpackRevSum bfi).1 = true := hBfOk bfi (List.getElem_mem _)
    have hafj_ok : (unpackRevSum afj).1 = true := hAfOk afj (List.getElem_mem _)
    have hbfj_ok : (unpackRevSum bfj).1 = true := hBfOk bfj (List.getElem_mem _)
    have haa := kron28_dot_eq hafi_ok hafj_ok
    have hbb := kron28_dot_eq hbfi_ok hbfj_ok
    have hba := kron28_dot_eq hbfi_ok hafj_ok
    have hab := kron28_dot_eq hafi_ok hbfj_ok
    have hsum_eq : ∀ p, (unpackRevSum p).1 = true →
        ((unpackRevSum p).2.2 : ℝ) = ∑ t : Fin 28, (kronLane p t : ℝ) := fun p hp => by
      obtain ⟨_, _, _, _, hs⟩ := unpackRevSumGo_spec 28 p 0 0 true hp
      have hs' : (unpackRevSum p).2.2 = ∑ t : Fin 28, kronLane p t := by
        unfold kronLane
        rw [Fin.sum_univ_eq_sum_range (fun k => (p / B1 ^ k) % B1) 28]
        simpa [unpackRevSum] using hs
      exact_mod_cast hs'
    have hdot_real : ∀ p q, (unpackRevSum p).1 = true → (unpackRevSum q).1 = true →
        ∑ t : Fin 28, ((kronLane p t : ℝ) - (SHIFT : ℝ)) * ((kronLane q t : ℝ) - (SHIFT : ℝ)) =
        (((p * (unpackRevSum q).2.1) / B27 % B1 : ℕ) : ℝ) -
        (SHIFT : ℝ) * (((unpackRevSum p).2.2 : ℝ) + ((unpackRevSum q).2.2 : ℝ)) +
        28 * (SHIFT : ℝ) ^ 2 := fun p q hp hq => by
      have hkd := kron28_dot_eq hp hq
      have hkdR : (((p * (unpackRevSum q).2.1) / B27 % B1 : ℕ) : ℝ) =
          ∑ t : Fin 28, (kronLane p t : ℝ) * (kronLane q t : ℝ) := by
        rw [hkd]; push_cast; rfl
      rw [hkdR, hsum_eq p hp, hsum_eq q hq]
      have hexp : ∀ t : Fin 28,
          ((kronLane p t : ℝ) - (SHIFT : ℝ)) * ((kronLane q t : ℝ) - (SHIFT : ℝ)) =
          (kronLane p t : ℝ) * (kronLane q t : ℝ) -
          (SHIFT : ℝ) * (kronLane p t : ℝ) - (SHIFT : ℝ) * (kronLane q t : ℝ) + (SHIFT : ℝ) ^ 2 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    -- Specialize `checkRowGo` one step!
    subst hars; subst hbrs; subst hsas; subst hsbs
    dsimp only [checkRowGo] at hres
    rw [hj_idx] at hres
    set hr := rRe.get 0 j0; set hi := rIm.get 0 j0
    set inRng := decide (-(hBias : ℤ) ≤ hr ∧ hr < (hBias : ℤ) ∧
      -(hBias : ℤ) ≤ hi ∧ hi < (hBias : ℤ))
    set hrU := (hr + (hBias : ℤ)).toNat; set hiU := (hi + (hBias : ℤ)).toNat
    set posRe := K * K * hrU + SHIFT * ((unpackRevSum afi).2.2 + (unpackRevSum afj).2.2 +
      (unpackRevSum bfi).2.2 + (unpackRevSum bfj).2.2)
    set negRe := K * K * hBias + (afi * (unpackRevSum afj).2.1) / B27 % B1 +
      (bfi * (unpackRevSum bfj).2.1) / B27 % B1 + shift2x56
    set posIm := K * K * hiU + (afi * (unpackRevSum bfj).2.1) / B27 % B1 +
      SHIFT * ((unpackRevSum bfi).2.2 + (unpackRevSum afj).2.2)
    set negIm := K * K * hBias + (bfi * (unpackRevSum afj).2.1) / B27 % B1 +
      SHIFT * ((unpackRevSum afi).2.2 + (unpackRevSum bfj).2.2)
    have hre_diff : inRng = true →
        (posRe : ℝ) - (negRe : ℝ) =
        (K : ℝ) ^ 2 * (hr : ℝ) -
          ∑ t : Fin 28, (((kronLane afi t : ℝ) - (SHIFT : ℝ)) * ((kronLane afj t : ℝ) - (SHIFT : ℝ)) +
            ((kronLane bfi t : ℝ) - (SHIFT : ℝ)) * ((kronLane bfj t : ℝ) - (SHIFT : ℝ))) := by
      intro hin
      simp only [inRng, decide_eq_true_eq] at hin
      have hhrU : (hrU : ℝ) = (hr : ℝ) + (hBias : ℝ) := by
        have hnn : 0 ≤ hr + (hBias : ℤ) := by omega
        have h1 : (hrU : ℤ) = hr + (hBias : ℤ) := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [Finset.sum_add_distrib, hdot_real afi afj hafi_ok hafj_ok,
        hdot_real bfi bfj hbfi_ok hbfj_ok]
      dsimp only [posRe, negRe, shift2x56]
      push_cast; rw [hhrU]; ring
    have him_diff : inRng = true →
        (posIm : ℝ) - (negIm : ℝ) =
        (K : ℝ) ^ 2 * (hi : ℝ) -
          ∑ t : Fin 28, (((kronLane bfi t : ℝ) - (SHIFT : ℝ)) * ((kronLane afj t : ℝ) - (SHIFT : ℝ)) -
            ((kronLane afi t : ℝ) - (SHIFT : ℝ)) * ((kronLane bfj t : ℝ) - (SHIFT : ℝ))) := by
      intro hin
      simp only [inRng, decide_eq_true_eq] at hin
      have hhiU : (hiU : ℝ) = (hi : ℝ) + (hBias : ℝ) := by
        have hnn : 0 ≤ hi + (hBias : ℤ) := by omega
        have h1 : (hiU : ℤ) = hi + (hBias : ℤ) := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [Finset.sum_sub_distrib, hdot_real bfi afj hbfi_ok hafj_ok,
        hdot_real afi bfj hafi_ok hbfj_ok]
      dsimp only [posIm, negIm]
      push_cast; rw [hhiU]; ring
    have hstep_idx : j0 + 1 = 28 - m := by omega
    rw [hstep_idx] at hres
    by_cases hjeq : j0 = i.1
    · have hbeq : (j0 == i.1) = true := beq_iff_eq.mpr hjeq
      rw [hbeq] at hres; simp only [↓reduceIte] at hres
      obtain ⟨hok', hih⟩ := ih (by omega) _ _ _ _ rfl rfl rfl rfl (ok && inRng) posRe negRe off hres
      rw [Bool.and_eq_true] at hok'
      have hfilt_eq : (Finset.univ.filter fun j : Fin 28 => j0 ≤ j.1 ∧ j ≠ i) =
          (Finset.univ.filter fun j : Fin 28 => 28 - m ≤ j.1 ∧ j ≠ i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, hne⟩; exact ⟨by have : j.1 ≠ i.1 := fun h => hne (Fin.ext h); omega, hne⟩
        · rintro ⟨h1, hne⟩; exact ⟨by omega, hne⟩
      have hi_lt1 : ¬ i.1 < j0 := by omega
      have hi_lt2 : i.1 < 28 - m := by omega
      simp only [hi_lt2, ↓reduceIte] at hih
      simp only [hfilt_eq, hi_lt1, ↓reduceIte]
      have hre_i := hre_diff hok'.2
      have hjeqF : jFin = i := Fin.ext hjeq
      have hafi_eq : afj = afi := by simp [afj, afi, hjeq]
      have hbfi_eq : bfj = bfi := by simp [bfj, bfi, hjeq]
      have hhr_i : hr = rRe.get 0 i.1 := by simp [hr, hjeq]
      rw [hafi_eq, hbfi_eq, hhr_i] at hre_i
      refine ⟨hok'.1, ?_⟩
      linarith
    · have hbeq : (j0 == i.1) = false := beq_eq_false_iff_ne.mpr hjeq
      rw [hbeq] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
      obtain ⟨hok', hih⟩ := ih (by omega) _ _ _ _ rfl rfl rfl rfl (ok && inRng) dPos dNeg
        (off + diffAbs posRe negRe + diffAbs posIm negIm) hres
      rw [Bool.and_eq_true] at hok'
      have hjF_ne : jFin ≠ i := fun h => hjeq (congrArg Fin.val h)
      have hfilt_eq : (Finset.univ.filter fun j : Fin 28 => j0 ≤ j.1 ∧ j ≠ i) =
          insert jFin (Finset.univ.filter fun j : Fin 28 => 28 - m ≤ j.1 ∧ j ≠ i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, hne⟩
          by_cases hjj : j.1 = j0
          · exact Or.inl (Fin.ext hjj)
          · exact Or.inr ⟨by omega, hne⟩
        · rintro (rfl | ⟨h1, hne⟩)
          · exact ⟨le_refl _, hjF_ne⟩
          · exact ⟨by omega, hne⟩
      have hjF_notMem : jFin ∉ Finset.univ.filter (fun j : Fin 28 => 28 - m ≤ j.1 ∧ j ≠ i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have h1 : 28 - m ≤ j0 := h.1
        omega
      have hi_iff : i.1 < j0 ↔ i.1 < 28 - m := by omega
      rw [hfilt_eq, Finset.sum_insert hjF_notMem]
      simp only [hi_iff]
      have hre_j := hre_diff hok'.2
      have him_j := him_diff hok'.2
      have hd1 := diffAbs_cast posRe negRe
      have hd2 := diffAbs_cast posIm negIm
      rw [hre_j] at hd1; rw [him_j] at hd2
      have hcast_off : ((off + diffAbs posRe negRe + diffAbs posIm negIm : ℕ) : ℝ) =
          (off : ℝ) + (diffAbs posRe negRe : ℝ) + (diffAbs posIm negIm : ℝ) := by push_cast; ring
      rw [hcast_off, hd1, hd2] at hih
      exact ⟨hok'.1, by linarith⟩

private lemma checkRowsLoop_spec (K : ℕ) (Af Bf : List ℕ)
    (hAfLen : Af.length = 28) (hBfLen : Bf.length = 28)
    (hAfOk : ∀ p ∈ Af, (unpackRevSum p).1 = true)
    (hBfOk : ∀ p ∈ Bf, (unpackRevSum p).1 = true)
    (hre him : MTree (MTree ℤ))
    (m : ℕ) (hm : m ≤ 28)
    (afs bfs sas sbs : List ℕ)
    (hafs : afs = Af.drop (28 - m)) (hbfs : bfs = Bf.drop (28 - m))
    (hsas : sas = (Af.drop (28 - m)).map (fun p => (unpackRevSum p).2.2))
    (hsbs : sbs = (Bf.drop (28 - m)).map (fun p => (unpackRevSum p).2.2)) :
    checkRowsLoop (K * K) (K * K * hBias)
      (Af.map fun p => (unpackRevSum p).2.1) (Bf.map fun p => (unpackRevSum p).2.1)
      (Af.map fun p => (unpackRevSum p).2.2) (Bf.map fun p => (unpackRevSum p).2.2)
      hre him (28 - m) afs bfs sas sbs = true →
    ∀ i : Fin 28, 28 - m ≤ i.1 →
      let A : Fin 28 → Fin 28 → ℝ := fun r t => (kronLane (Af[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ)
      let B : Fin 28 → Fin 28 → ℝ := fun r t => (kronLane (Bf[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ)
      ∑ j ∈ Finset.univ.erase i,
        (|(K : ℝ) ^ 2 * (getMat hre i.1 j.1 : ℝ) - ∑ t : Fin 28, (A i t * A j t + B i t * B j t)| +
         |(K : ℝ) ^ 2 * (getMat him i.1 j.1 : ℝ) - ∑ t : Fin 28, (B i t * A j t - A i t * B j t)|) ≤
      (K : ℝ) ^ 2 * (getMat hre i.1 i.1 : ℝ) - ∑ t : Fin 28, (A i t * A i t + B i t * B i t) := by
  induction m generalizing afs bfs sas sbs with
  | zero => intro _ i hi; have := i.2; omega
  | succ m ih =>
    intro hres i hi
    set i0 := 28 - (m + 1)
    have hi0_lt : i0 < 28 := by omega
    have hdropA : Af.drop i0 = Af[i0]'(by omega) :: Af.drop (28 - m) := by
      have : 28 - m = i0 + 1 := by omega
      rw [this]; exact List.drop_eq_getElem_cons (by omega)
    have hdropB : Bf.drop i0 = Bf[i0]'(by omega) :: Bf.drop (28 - m) := by
      have : 28 - m = i0 + 1 := by omega
      rw [this]; exact List.drop_eq_getElem_cons (by omega)
    rw [hdropA] at hafs hsas
    rw [hdropB] at hbfs hsbs
    rw [List.map_cons] at hsas hsbs
    subst hafs; subst hbfs; subst hsas; subst hsbs
    simp only [checkRowsLoop, Bool.and_eq_true] at hres
    have hstep : i0 + 1 = 28 - m := by omega
    rw [hstep] at hres
    by_cases hieq : i.1 = i0
    · have hiF : i = ⟨i0, hi0_lt⟩ := Fin.ext hieq
      subst hiF
      have hcr := checkRowGo_spec K ⟨i0, hi0_lt⟩ Af Bf hAfLen hBfLen hAfOk hBfOk
        (hre.get (MTree.mkConst 0 5) i0) (him.get (MTree.mkConst 0 5) i0)
        28 (le_refl 28) _ _ _ _ rfl rfl rfl rfl true 0 0 0 hres.1
      have hfilt : (Finset.univ.filter fun j : Fin 28 => 0 ≤ j.1 ∧ j ≠ ⟨i0, hi0_lt⟩) =
          Finset.univ.erase ⟨i0, hi0_lt⟩ := by
        ext j; simp [Finset.mem_erase]
      have h0lt : ¬ i0 < 0 := by omega
      have hcr2 := hcr.2
      simp only [Nat.sub_self, hfilt, h0lt, ↓reduceIte, Nat.cast_zero, zero_add, add_zero] at hcr2
      exact hcr2
    · exact ih (by omega) _ _ _ _ rfl rfl rfl rfl hres.2 i (by omega)

private lemma sum_fin_getElem {n : ℕ} (xs : List ℕ) (hlen : xs.length = n) :
    ∑ i : Fin n, xs[i.1]'(by omega) = xs.sum := by
  rw [← List.sum_ofFn (f := fun i : Fin n => xs[i.1]'(by omega))]
  congr 1
  exact List.ext_getElem (by simp [hlen]) fun k hk1 _ => List.getElem_ofFn hk1

/-- **Master Soundness Theorem (`q7minus_orbit_cert_sound`):**
    If an orbit certificate `c : OrbCert28` passes the pure-kernel checker `checkOrbCert28 c = true`,
    then EVERY `±1` assignment `f : Pt 4 → ℝ` on `Q⁻(7,2) = ellipticPoints 4 (Y0 4)` agreeing with
    `c.ym` on the `63`-point `W(5,2)` section `S63` violates at least `c.nSec + c.targetF` contexts! -/
theorem q7minus_orbit_cert_sound (c : OrbCert28) (hok : checkOrbCert28 c = true)
    (f : Pt 4 → ℝ) (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask c.ym f) :
    c.nSec + c.targetF ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card := by
  rw [← E4_def] at hf ⊢
  unfold checkOrbCert28 at hok
  split_ifs at hok with h1 h2 h3
  rcases hbm : buildBaseMats c.ym c.Q c.mu c.d28Biased with ⟨hre0, him0⟩
  rw [hbm] at hok; dsimp only at hok
  rcases hcut : applyCuts c.halfCuts hre0 him0 with ⟨cok, swHalf, hre, him⟩
  rw [hcut] at hok; dsimp only at hok
  rcases hua : unpackAll c.Af with ⟨aok, arL, saL⟩
  rcases hub : unpackAll c.Bf with ⟨bok, brL, sbL⟩
  rw [hua, hub] at hok; dsimp only at hok
  split_ifs at hok with h4 h5
  have hbasic : 0 < c.Q ∧ 0 < c.K ∧ 1 ≤ c.targetF ∧ c.targetF ≤ 379 ∧
      c.d28Biased.length = 28 ∧ c.Af.length = 28 ∧ c.Bf.length = 28 := by
    have hb : (0 < c.Q && 0 < c.K && 1 ≤ c.targetF && c.targetF ≤ 379 &&
        c.d28Biased.length == 28 && c.Af.length == 28 && c.Bf.length == 28) = true := by
      cases h : (0 < c.Q && 0 < c.K && 1 ≤ c.targetF && c.targetF ≤ 379 &&
        c.d28Biased.length == 28 && c.Af.length == 28 && c.Bf.length == 28)
      · simp [h] at h1
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    exact ⟨hb.1.1.1.1.1.1, hb.1.1.1.1.1.2, hb.1.1.1.1.2, hb.1.1.1.2, hb.1.1.2, hb.1.2, hb.2⟩
  obtain ⟨hQpos, hKpos, htF1, htF379, hdLen, hAfLen, hBfLen⟩ := hbasic
  have hdSum : c.d28Biased.foldl (· + ·) 0 = 28 * hBias := by
    have hb : (c.d28Biased.all (· ≤ 2 * hBias) && c.d28Biased.foldl (· + ·) 0 == 28 * hBias) = true := by
      cases h : (c.d28Biased.all (· ≤ 2 * hBias) && c.d28Biased.foldl (· + ·) 0 == 28 * hBias)
      · simp [h] at h2
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact hb.2
  have hsec_eq : secViolCount c.ym = c.nSec := by
    have hb : (secViolCount c.ym == c.nSec) = true := by
      cases h : (secViolCount c.ym == c.nSec)
      · simp [h] at h3
      · rfl
    exact beq_iff_eq.mp hb
  have hcut_ok : cok = true ∧ 56 * c.mu + 4 * swHalf < 4 * c.Q * (378 - (c.targetF - 1)) := by
    have hb : (cok && decide (56 * c.mu + 4 * swHalf < 4 * c.Q * (378 - (c.targetF - 1)))) = true := by
      cases h : (cok && decide (56 * c.mu + 4 * swHalf < 4 * c.Q * (378 - (c.targetF - 1))))
      · simp [h] at h4
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb
  have hunp_ok : aok = true ∧ bok = true := by
    have hb : (aok && bok) = true := by
      cases h : (aok && bok)
      · simp [h] at h5
      · rfl
    exact Bool.and_eq_true _ _ |>.mp hb
  -- Unpack `Af, Bf` specs
  have hua_eq : unpackAllGo c.Af true [] [] = (aok, arL, saL) := hua
  have hub_eq : unpackAllGo c.Bf true [] [] = (bok, brL, sbL) := hub
  have ha_spec := unpackAllGo_spec c.Af true [] [] (by rw [hua_eq]; exact hunp_ok.1)
  have hb_spec := unpackAllGo_spec c.Bf true [] [] (by rw [hub_eq]; exact hunp_ok.2)
  rw [hua_eq] at ha_spec; rw [hub_eq] at hb_spec
  obtain ⟨_, hAfOk, hAr_eq, hAs_eq⟩ := ha_spec
  obtain ⟨_, hBfOk, hBr_eq, hBs_eq⟩ := hb_spec
  simp only [List.reverse_nil, List.nil_append] at hAr_eq hAs_eq hBr_eq hBs_eq
  -- Extract base matrix specs + symmetry/skew-symmetry
  have hbm_spec := buildBaseMats_spec c.ym c.Q c.mu c.d28Biased hdLen
  rw [hbm] at hbm_spec
  obtain ⟨hbw1, hbw2, hbget⟩ := hbm_spec
  have hbSym : ∀ i j : Fin 28, getMat hre0 j.1 i.1 = getMat hre0 i.1 j.1 := by
    intro i j
    rw [(hbget j i).1, (hbget i j).1, (lambda_kramers_block c.ym i j).2.2.1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hbSkew : ∀ i j : Fin 28, getMat him0 j.1 i.1 = -getMat him0 i.1 j.1 := by
    intro i j
    rw [(hbget j i).2, (hbget i j).2, (lambda_kramers_block c.ym i j).2.2.2.1]
    ring
  -- Define `y0, y1 : Fin 28 → ℝ` from `f` on `O56`.
  let y : Fin 56 → ℝ := fun a => f (ptOfCode 4 (o56Code a))
  let y0 : Fin 28 → ℝ := fun i => y (loIdx i)
  let y1 : Fin 28 → ℝ := fun i => y (hiIdx i)
  have hy_pm : ∀ a : Fin 56, y a = 1 ∨ y a = -1 := by
    intro a
    have ho := o56_geometry_ok
    simp only [Bool.and_eq_true] at ho
    have ha := List.all_eq_true.mp ho.1.1.1.2 a (List.mem_finRange a)
    simp only [Bool.and_eq_true, decide_eq_true_eq, bitAt_eq_testBit] at ha
    have hO : ptOfCode 4 (o56Code a) ∈ O56 := by
      rw [O56_eq_cfg]; exact (ptOfCode_mem_cfg ha.1.1.2).mpr ha.1.2
    exact hf _ (mem_O56_iff.mp hO).1
  have hy0_pm : ∀ i, y0 i = 1 ∨ y0 i = -1 := fun i => hy_pm (loIdx i)
  have hy1_pm : ∀ i, y1 i = 1 ∨ y1 i = -1 := fun i => hy_pm (hiIdx i)
  -- Apply cut soundness & symmetry preservation.
  have hcut_eq : applyCutsGo c.halfCuts true 0 hre0 him0 = (cok, swHalf, hre, him) := hcut
  have hcut_spec := applyCutsGo_spec c.halfCuts true 0 hre0 him0 hbw1 hbw2 hbSym hbSkew
    y0 y1 hy0_pm hy1_pm (by rw [hcut_eq]; exact hcut_ok.1)
  rw [hcut_eq] at hcut_spec
  obtain ⟨_, _, _, hSymF, hSkewF, hcut_le⟩ := hcut_spec
  -- Apply Kronecker Gershgorin-Cholesky PSD bound `0 ≤ kramQuad H_re H_im y0 y1`!
  have hrows := checkRowsLoop_spec c.K c.Af c.Bf hAfLen hBfLen hAfOk hBfOk
    hre him 28 (le_refl 28) c.Af c.Bf saL sbL
    (by simp) (by simp) (by simpa using hAs_eq) (by simpa using hBs_eq)
    (by simpa [hAr_eq, hBr_eq, hAs_eq, hBs_eq] using hok)
  have hpsd : 0 ≤ kramQuad (fun i j => (getMat hre i.1 j.1 : ℝ))
      (fun i j => (getMat him i.1 j.1 : ℝ)) y0 y1 :=
    kram_sos_gershgorin_nonneg hKpos
      (fun i j => (getMat hre i.1 j.1 : ℝ))
      (fun i j => (getMat him i.1 j.1 : ℝ))
      (fun i j => by exact_mod_cast hSymF i j)
      (fun i j => by exact_mod_cast hSkewF i j)
      (fun r t => (kronLane (c.Af[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ))
      (fun r t => (kronLane (c.Bf[r.1]'(by omega)) t : ℝ) - (SHIFT : ℝ))
      (fun i => hrows i (Nat.zero_le _)) y0 y1
  -- Evaluate `kramQuad` on `baseMats`: equals `56 * mu - Q * y^T Λ_ym y`!
  have hd_sum_zero : ∑ i : Fin 28, (((c.d28Biased[i.1]'(by omega) : ℤ) - (hBias : ℤ) : ℤ) : ℝ) = 0 := by
    have hfold : ∀ (xs : List ℕ) (init : ℕ), xs.foldl (· + ·) init = init + xs.sum := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons x r ih => intro init; simp [List.foldl_cons, ih]; omega
    have hsumN : c.d28Biased.sum = 28 * hBias := by simpa [hfold] using hdSum
    have hfin_sum : ∑ i : Fin 28, c.d28Biased[i.1]'(by omega) = 28 * hBias := by
      rw [sum_fin_getElem c.d28Biased hdLen, hsumN]
    have hfinR : ∑ i : Fin 28, (c.d28Biased[i.1]'(by omega) : ℝ) = 28 * (hBias : ℝ) := by
      exact_mod_cast hfin_sum
    simp only [Int.cast_sub, Int.cast_natCast, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfinR]
    ring
  have hbase_quad :
      kramQuad (fun i j => (getMat hre0 i.1 j.1 : ℝ))
        (fun i j => (getMat him0 i.1 j.1 : ℝ)) y0 y1 =
      56 * (c.mu : ℝ) - (c.Q : ℝ) * ∑ a : Fin 56, ∑ b : Fin 56, (lambdaEntry c.ym a b : ℝ) * y a * y b := by
    -- Split `∑ a, ∑ b : Fin 56` into 4 blocks of `28 × 28` using `lambda_kramers_block`!
    have hsplit56 : ∀ g : Fin 56 → ℝ,
        ∑ a : Fin 56, g a = (∑ i : Fin 28, g (loIdx i)) + ∑ i : Fin 28, g (hiIdx i) := fun g => by
      have h := Fin.sum_univ_add (a := 28) (b := 28) g
      convert h using 2
      · refine Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext rfl)
      · refine Finset.sum_congr rfl fun i _ => congrArg g (Fin.ext (by simp [hiIdx]))
    have hlam_sum :
        ∑ a : Fin 56, ∑ b : Fin 56, (lambdaEntry c.ym a b : ℝ) * y a * y b =
        (∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j + y1 i * y1 j)) +
        (∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j - y1 i * y0 j)) := by
      rw [hsplit56]
      simp_rw [hsplit56]
      simp only [Finset.sum_add_distrib]
      have h11 : ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (hiIdx i) (hiIdx j) : ℝ) * y (hiIdx i) * y (hiIdx j) =
          ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y1 i * y1 j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [(lambda_kramers_block c.ym i j).1]; dsimp only [y1]; ring
      have h10 : ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (hiIdx i) (loIdx j) : ℝ) * y (hiIdx i) * y (loIdx j) =
          ∑ i : Fin 28, ∑ j : Fin 28, -(lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y1 i * y0 j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [(lambda_kramers_block c.ym i j).2.1]; push_cast; dsimp only [y0, y1]; ring
      rw [h11, h10]
      have h00 : ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * y (loIdx i) * y (loIdx j) =
          ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [y0]; ring
      have h01 : ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * y (loIdx i) * y (hiIdx j) =
          ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [y0, y1]; ring
      rw [h00, h01]
      have ha : (∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j)) +
          (∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y1 i * y1 j)) =
          ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j + y1 i * y1 j) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hb : (∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j)) +
          (∑ i : Fin 28, ∑ j : Fin 28, -(lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y1 i * y0 j)) =
          ∑ i : Fin 28, ∑ j : Fin 28, (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j - y1 i * y0 j) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hlam_sum]
    unfold kramQuad
    have hre_part : ∑ i : Fin 28, ∑ j : Fin 28, (getMat hre0 i.1 j.1 : ℝ) * (y0 i * y0 j + y1 i * y1 j) =
        56 * (c.mu : ℝ) - (c.Q : ℝ) * ∑ i : Fin 28, ∑ j : Fin 28,
          (lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j + y1 i * y1 j) := by
      have h1 : ∀ i j : Fin 28,
          (getMat hre0 i.1 j.1 : ℝ) * (y0 i * y0 j + y1 i * y1 j) =
          (if i = j then ((c.mu : ℝ) - (((c.d28Biased[i.1]'(by omega) : ℤ) - (hBias : ℤ) : ℤ) : ℝ)) *
            (y0 i * y0 i + y1 i * y1 i) else 0) -
          (c.Q : ℝ) * ((lambdaEntry c.ym (loIdx i) (loIdx j) : ℝ) * (y0 i * y0 j + y1 i * y1 j)) := by
        intro i j
        rw [(hbget i j).1]; push_cast
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      have hdiag2 : ∀ i : Fin 28, y0 i * y0 i + y1 i * y1 i = 2 := fun i => by
        rcases hy0_pm i with h | h <;> rcases hy1_pm i with h' | h' <;> rw [h, h'] <;> norm_num
      simp_rw [hdiag2, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hd_sum_zero, zero_mul,
        sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have him_part : ∑ i : Fin 28, ∑ j : Fin 28, (getMat him0 i.1 j.1 : ℝ) * (y0 i * y1 j - y1 i * y0 j) =
        -(c.Q : ℝ) * ∑ i : Fin 28, ∑ j : Fin 28,
          (lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j - y1 i * y0 j) := by
      have h1 : ∀ i j : Fin 28,
          (getMat him0 i.1 j.1 : ℝ) * (y0 i * y1 j - y1 i * y0 j) =
          -(c.Q : ℝ) * ((lambdaEntry c.ym (loIdx i) (hiIdx j) : ℝ) * (y0 i * y1 j - y1 i * y0 j)) := by
        intro i j; rw [(hbget i j).2]; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum]
    rw [hre_part, him_part]; ring
  -- Combine `0 ≤ kramQuad H ≤ 56*mu - Q*(1512 - 4*outViol) + 4*swHalf` with strict inequality!
  have hfour := four_mul_outViol_eq c.ym f hf hM
  have hsec_v := sec_viol_eq c.ym f hM
  have hsplit_v := violatedLines_E4_card_split f
  have hstrictR : (56 * (c.mu : ℝ) + 4 * (swHalf : ℝ)) <
      4 * (c.Q : ℝ) * (378 - ((c.targetF - 1 : ℕ) : ℝ)) := by
    have hcast : ((56 * c.mu + 4 * swHalf : ℕ) : ℝ) <
        ((4 * c.Q * (378 - (c.targetF - 1)) : ℕ) : ℝ) := Nat.cast_lt.mpr hcut_ok.2
    have hle378 : c.targetF - 1 ≤ 378 := by omega
    push_cast [Nat.cast_sub hle378] at hcast
    linarith
  have hQ_posR : (0 : ℝ) < (c.Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hout_gt : ((c.targetF - 1 : ℕ) : ℝ) < ((outsideViolatedLines f).card : ℝ) := by
    have hcomb : (c.Q : ℝ) * (1512 - 4 * ((outsideViolatedLines f).card : ℝ)) ≤
        56 * (c.mu : ℝ) + 4 * (swHalf : ℝ) := by
      have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      rw [hbase_quad, hfour, h0, sub_zero] at hcut_le
      linarith
    nlinarith
  have hout_nat : c.targetF - 1 < (outsideViolatedLines f).card := Nat.cast_lt.mp hout_gt
  omega

/-! ### Part 7. Kernel-Verified Sharp Equality Orbits (`41` Hoggar & `24` Tri-420; Target 37) -/

private lemma orb41_cert_ok : checkOrbCert28 orbCert41 = true := by decide +kernel

private lemma orb24_cert_ok : checkOrbCert28 orbCert24 = true := by decide +kernel

/-- **Orbit 41 (Hoggar `W(5,2)` orbit, `n = 63`, `eig` method):**
    Every `±1` extension `f` of the Hoggar `W(5,2)` representative to `Q⁻(7,2)` violates at least
    `63 + 252 = 315` contexts (exact equality attained by the CSS witness). -/
theorem orb41_hoggar_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert41.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert41 orb41_cert_ok f hf hM

/-- **Orbit 24 (second tight `W(5,2)` orbit, `n = 87`, `tri` method with `420` cuts):**
    Every `±1` extension `f` of the `n = 87` representative to `Q⁻(7,2)` violates at least
    `87 + 228 = 315` contexts (exact equality attained). -/
theorem orb24_tri420_ge_315 (f : Pt 4 → ℝ)
    (hf : ∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1)
    (hM : MatchesSectionMask orbCert24.ym f) :
    315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card :=
  q7minus_orbit_cert_sound orbCert24 orb24_cert_ok f hf hM

/-- **Theorem 30 Headline Conjunction (Target 37 — 6-Kernel Comparator):**
    Unites (i) Universal `28 × 28` Kramers block symmetry of `Λ_ym` for all `2^63` masks `ym`,
    (ii) the general pure-integer Kronecker-Cholesky + frustrated-triangle soundness theorem
    `q7minus_orbit_cert_sound`, and (iii) kernel-checked `≥ 315` lower bounds for BOTH sharp
    equality orbits (Orbit `41` Hoggar `n = 63, F ≥ 252` and Orbit `24` `n = 87, F ≥ 228, 420` cuts).
    All `42/42` `Sp(6,2)` orbits (`n ≤ 92`) are kernel-verified via the same soundness theorem in
    `Q7MinusVerify{A,B,C,D}.lean` and `VerifyQ7Minus42.lean`. -/
theorem theorem_30_kramers28_soundness_and_sharp_orbits :
    (∀ (ym : ℕ) (i j : Fin 28),
      lambdaEntry ym (hiIdx i) (hiIdx j) = lambdaEntry ym (loIdx i) (loIdx j) ∧
      lambdaEntry ym (hiIdx i) (loIdx j) = -lambdaEntry ym (loIdx i) (hiIdx j)) ∧
    (∀ (c : OrbCert28), checkOrbCert28 c = true →
      ∀ (f : Pt 4 → ℝ), (∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
        MatchesSectionMask c.ym f →
        c.nSec + c.targetF ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card) ∧
    (∀ (f : Pt 4 → ℝ), (∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
      MatchesSectionMask orbCert41.ym f →
      315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card) ∧
    (∀ (f : Pt 4 → ℝ), (∀ u ∈ ellipticPoints 4 (Y0 4 (by norm_num)), f u = 1 ∨ f u = -1) →
      MatchesSectionMask orbCert24.ym f →
      315 ≤ (violatedLines (ellipticPoints 4 (Y0 4 (by norm_num))) f).card) :=
  ⟨fun ym i j => ⟨(lambda_kramers_block ym i j).1, (lambda_kramers_block ym i j).2.1⟩,
   fun c hok f hf hM => q7minus_orbit_cert_sound c hok f hf hM,
   orb41_hoggar_ge_315,
   orb24_tri420_ge_315⟩

end HoggarBound.Q7MinusKernelCerts
