import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The matrices for three given orders

The matrices `A`, `B` of grp.obey.three-orders.proof, Steps 1 to 4: the orders of `A`, `B`, `AB` up to
sign, the trace of the commutator, and the infinite order of the commutator. The finite groups of
Step 5 are in `TriangleCounts.lean`, and the theorem is in `TraceOfCommutator.lean`.
-/

namespace Arche.Lessons.Next.N2Obey.ThreeOrders
open Matrix Complex

/-- The relators `a ^ l`, `b ^ m`, `(a b) ^ n`. -/
def rels (l m n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {.of 0 ^ l, .of 1 ^ m, (.of 0 * .of 1) ^ n}

/-- The group `T = ⟨a, b | a ^ l, b ^ m, (a b) ^ n⟩`. -/
abbrev T (l m n : ℕ) := PresentedGroup (rels l m n)

/-- The generator `a` of `T`. -/
def a (l m n : ℕ) : T l m n := PresentedGroup.of 0
/-- The generator `b` of `T`. -/
def b (l m n : ℕ) : T l m n := PresentedGroup.of 1

lemma a_pow (l m n : ℕ) : a l m n ^ l = 1 :=
  PresentedGroup.one_of_mem (rels := rels l m n) (x := .of 0 ^ l) (by simp [rels])
lemma b_pow (l m n : ℕ) : b l m n ^ m = 1 :=
  PresentedGroup.one_of_mem (rels := rels l m n) (x := .of 1 ^ m) (by simp [rels])
lemma ab_pow (l m n : ℕ) : (a l m n * b l m n) ^ n = 1 :=
  PresentedGroup.one_of_mem (rels := rels l m n) (x := (.of 0 * .of 1) ^ n) (by simp [rels])

/-- Von Dyck's theorem for `T`. -/
def toGroup {H : Type*} [Group H] {l m n : ℕ} (x y : H) (hx : x ^ l = 1) (hy : y ^ m = 1)
    (hxy : (x * y) ^ n = 1) : T l m n →* H :=
  PresentedGroup.toGroup (f := ![x, y]) (by
    rintro r (rfl | rfl | rfl) <;> simp [hx, hy, hxy])

section
variable {H : Type*} [Group H] {l m n : ℕ} (x y : H) (hx : x ^ l = 1) (hy : y ^ m = 1)
    (hxy : (x * y) ^ n = 1)
@[simp] lemma toGroup_a : toGroup x y hx hy hxy (a l m n) = x := PresentedGroup.toGroup.of _
@[simp] lemma toGroup_b : toGroup x y hx hy hxy (b l m n) = y := PresentedGroup.toGroup.of _
end

/-! ### Step 1: powers of a matrix that is similar to a diagonal one -/

/-- The complex `2 × 2` matrices. -/
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

lemma similar_pow {X P : M} {μ ν : ℂ} (h : X * P = P * diagonal ![μ, ν]) (k : ℕ) :
    X ^ k * P = P * diagonal ![μ ^ k, ν ^ k] := by
  have := (SemiconjBy.pow_right (show SemiconjBy P (diagonal ![μ, ν]) X from h.symm) k).eq
  rw [← this, diagonal_pow]
  congr 2
  ext i; fin_cases i <;> rfl

/-- If `X` is similar to the diagonal matrix with the entries `μ` and `ν`, then `X ^ k = c` holds
exactly if `μ ^ k = c` and `ν ^ k = c`. -/
lemma similar_scalar {X P : M} {μ ν : ℂ} (hP : P.det ≠ 0) (h : X * P = P * diagonal ![μ, ν])
    (k : ℕ) (c : ℂ) : X ^ k = c • 1 ↔ μ ^ k = c ∧ ν ^ k = c := by
  have u : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hP.isUnit
  have e : X ^ k = c • 1 ↔ diagonal ![μ ^ k, ν ^ k] = (c • 1 : M) := by
    rw [← u.mul_left_inj, similar_pow h, ← u.mul_right_inj (b := diagonal _)]
    simp
  rw [e]
  constructor
  · intro q
    exact ⟨by simpa using congrFun (congrFun q 0) 0, by simpa using congrFun (congrFun q 1) 1⟩
  · rintro ⟨p, q⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, q]

/-- For two reciprocal eigenvalues `μ`, `μ⁻¹` such that `μ²` is a primitive root of unity of order
`l`, the power `X ^ k` is `1` or `-1` exactly if `l` divides `k`. -/
lemma similar_order {X P : M} {μ : ℂ} {l : ℕ} (hP : P.det ≠ 0) (h : X * P = P * diagonal ![μ, μ⁻¹])
    (hμ : IsPrimitiveRoot (μ ^ 2) l) (k : ℕ) : (X ^ k = 1 ∨ X ^ k = -1) ↔ l ∣ k := by
  have h1 := similar_scalar hP h k 1
  have h2 := similar_scalar hP h k (-1)
  rw [one_smul] at h1
  rw [neg_smul, one_smul] at h2
  rw [h1, h2, ← hμ.pow_eq_one_iff_dvd, ← pow_mul, mul_comm, pow_mul, sq (μ ^ k),
    mul_self_eq_one_iff]
  constructor
  · rintro (q | q)
    exacts [.inl q.1, .inr q.1]
  · rintro (q | q)
    · exact .inl ⟨q, by simp [q]⟩
    · exact .inr ⟨q, by rw [inv_pow, q]; norm_num⟩

/-! ### The two matrices -/

/-- The number `e ^ (iπ/l)`. -/
noncomputable def root (l : ℕ) : ℂ := exp ((Real.pi / l : ℝ) * I)

/-- The number `x = 2 cos (π/l)`. -/
noncomputable def twoCos (l : ℕ) : ℝ := 2 * Real.cos (Real.pi / l)

/-- The number `w = -e ^ (iπ/n)`. -/
noncomputable def w (n : ℕ) : ℂ := -root n

lemma root_ne (l : ℕ) : root l ≠ 0 := exp_ne_zero _
lemma w_ne (n : ℕ) : w n ≠ 0 := neg_ne_zero.2 (root_ne n)

lemma root_add (l : ℕ) : root l + (root l)⁻¹ = twoCos l := by
  rw [root, twoCos, ← exp_neg, ofReal_mul, ofReal_cos, Complex.cos]
  push_cast
  ring_nf

lemma w_add (n : ℕ) : w n + (w n)⁻¹ = -twoCos n := by
  rw [w, ← root_add, inv_neg]; ring

lemma root_sq {l : ℕ} (hl : 2 ≤ l) : IsPrimitiveRoot (root l ^ 2) l := by
  have e : root l ^ 2 = exp (2 * Real.pi * I / l) := by
    rw [root, ← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  exact isPrimitiveRoot_exp l (by omega)

lemma w_sq {n : ℕ} (hn : 2 ≤ n) : IsPrimitiveRoot (w n ^ 2) n := by
  rw [w, neg_sq]; exact root_sq hn

/-- The power `(e ^ (iπ/l)) ^ l` is `-1`. -/
lemma root_pow {l : ℕ} (hl : 2 ≤ l) : root l ^ l = -1 := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  rw [root, ← exp_natCast_mul, ← exp_pi_mul_I]; congr 1; push_cast; field_simp

/-- As `μ² ≠ 1`, the two eigenvalues `μ` and `μ⁻¹` are different. -/
lemma ne_inv {μ : ℂ} (h0 : μ ≠ 0) {l : ℕ} (hl : 2 ≤ l) (h : IsPrimitiveRoot (μ ^ 2) l) : μ ≠ μ⁻¹ := by
  intro e
  refine h.ne_one (by omega) ?_
  rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ h0

/-- The matrix `A`. -/
noncomputable def A (l : ℕ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(twoCos l : ℂ), -1; 1, 0], by simp [det_fin_two]⟩

/-- The matrix `B`. -/
noncomputable def B (m n : ℕ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, w n; -(w n)⁻¹, (twoCos m : ℂ)], by simp [det_fin_two, w_ne]⟩

lemma AB_eq (l m n : ℕ) : (A l * B m n : SpecialLinearGroup (Fin 2) ℂ).1 =
    !![(w n)⁻¹, twoCos l * w n - twoCos m; 0, w n] := by
  rw [SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; ring

lemma BA_eq (l m n : ℕ) : (B m n * A l : SpecialLinearGroup (Fin 2) ℂ).1 =
    !![w n, 0; twoCos m - twoCos l * (w n)⁻¹, (w n)⁻¹] := by
  rw [SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; ring

/-- `A` is similar to the diagonal matrix with the entries `e ^ (iα)` and `e ^ (-iα)`. -/
lemma A_similar {l : ℕ} (hl : 2 ≤ l) : ∃ P : M, P.det ≠ 0 ∧
    (A l).1 * P = P * diagonal ![root l, (root l)⁻¹] := by
  have h0 := root_ne l
  refine ⟨!![root l, (root l)⁻¹; 1, 1], ?_, ?_⟩
  · simpa [det_fin_two, sub_eq_zero] using ne_inv h0 hl (root_sq hl)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, ← root_add] <;> field_simp <;> ring

/-- `B` is similar to the diagonal matrix with the entries `e ^ (iβ)` and `e ^ (-iβ)`. -/
lemma B_similar {m : ℕ} (n : ℕ) (hm : 2 ≤ m) : ∃ P : M, P.det ≠ 0 ∧
    (B m n).1 * P = P * diagonal ![root m, (root m)⁻¹] := by
  have h0 := root_ne m
  have hw := w_ne n
  refine ⟨!![w n, w n; root m, (root m)⁻¹], ?_, ?_⟩
  · rw [det_fin_two_of, ← mul_sub]
    exact mul_ne_zero hw (sub_ne_zero.2 (ne_inv h0 hm (root_sq hm)).symm)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, ← root_add] <;> field_simp <;> ring

/-- `AB` is similar to the diagonal matrix with the entries `w` and `w⁻¹`. -/
lemma AB_similar (l m : ℕ) {n : ℕ} (hn : 2 ≤ n) : ∃ P : M, P.det ≠ 0 ∧
    (A l * B m n : SpecialLinearGroup (Fin 2) ℂ).1 * P = P * diagonal ![w n, (w n)⁻¹] := by
  have hw := w_ne n
  refine ⟨!![twoCos l * w n - twoCos m, 1; w n - (w n)⁻¹, 0], ?_, ?_⟩
  · simpa [det_fin_two, sub_eq_zero] using (ne_inv hw hn (w_sq hn)).symm
  · rw [AB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring

/-- Step 1: `A ^ k = ±1` exactly if `l` divides `k`. -/
theorem A_order {l : ℕ} (hl : 2 ≤ l) (k : ℕ) : ((A l).1 ^ k = 1 ∨ (A l).1 ^ k = -1) ↔ l ∣ k := by
  obtain ⟨P, hP, h⟩ := A_similar hl
  exact similar_order hP h (root_sq hl) k

/-- Step 1: `B ^ k = ±1` exactly if `m` divides `k`. -/
theorem B_order {m : ℕ} (n : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ((B m n).1 ^ k = 1 ∨ (B m n).1 ^ k = -1) ↔ m ∣ k := by
  obtain ⟨P, hP, h⟩ := B_similar n hm
  exact similar_order hP h (root_sq hm) k

/-- Step 1: `(AB) ^ k = ±1` exactly if `n` divides `k`. -/
theorem AB_order (l m : ℕ) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((A l * B m n).1 ^ k = 1 ∨ (A l * B m n).1 ^ k = -1) ↔ n ∣ k := by
  obtain ⟨P, hP, h⟩ := AB_similar l m hn
  exact similar_order hP h (w_sq hn) k

/-! ### Steps 2 and 3: the trace of the commutator -/

/-- The commutator `C = A B A⁻¹ B⁻¹`. -/
noncomputable def C (l m n : ℕ) : SpecialLinearGroup (Fin 2) ℂ := A l * B m n * (A l)⁻¹ * (B m n)⁻¹

/-- Step 2: `tr C = x² + y² + z² - xyz - 2` with `z = w + w⁻¹`. -/
theorem trace_C (l m n : ℕ) : (C l m n).1.trace =
    (twoCos l : ℂ) ^ 2 + twoCos m ^ 2 + (w n + (w n)⁻¹) ^ 2
      - twoCos l * twoCos m * (w n + (w n)⁻¹) - 2 := by
  have hw := w_ne n
  have e : C l m n = (A l * B m n) * (B m n * A l)⁻¹ := by simp [C, mul_assoc]
  rw [e, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, AB_eq, BA_eq, adjugate_fin_two_of,
    trace_fin_two]
  simp
  field_simp
  ring

/-- Step 3: the sum with three cosines is a product of four. -/
theorem four_cosines (α β γ : ℝ) :
    4 * (Real.cos α ^ 2 + Real.cos β ^ 2 + Real.cos γ ^ 2
      + 2 * Real.cos α * Real.cos β * Real.cos γ - 1) =
    16 * Real.cos ((α + β + γ) / 2) * Real.cos ((α + β + γ) / 2 - α)
      * Real.cos ((α + β + γ) / 2 - β) * Real.cos ((α + β + γ) / 2 - γ) := by
  have h1 : 2 * Real.cos ((α + β + γ) / 2) * Real.cos ((α + β + γ) / 2 - α)
      = Real.cos (β + γ) + Real.cos α := by
    rw [Real.cos_add_cos]; ring_nf
  have h2 : 2 * Real.cos ((α + β + γ) / 2 - β) * Real.cos ((α + β + γ) / 2 - γ)
      = Real.cos α + Real.cos (β - γ) := by
    rw [Real.cos_add_cos]; ring_nf
  have h3 : Real.cos (β + γ) * Real.cos (β - γ) = Real.cos β ^ 2 + Real.cos γ ^ 2 - 1 := by
    rw [Real.cos_add, Real.cos_sub]
    linear_combination (-Real.sin γ ^ 2) * Real.sin_sq_add_cos_sq β
      + (Real.cos β ^ 2 - 1) * Real.sin_sq_add_cos_sq γ
  have h4 : Real.cos (β + γ) + Real.cos (β - γ) = 2 * Real.cos β * Real.cos γ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  linear_combination (-4 * (2 * Real.cos ((α + β + γ) / 2 - β) * Real.cos ((α + β + γ) / 2 - γ))) * h1
    - 4 * (Real.cos (β + γ) + Real.cos α) * h2 - 4 * h3 - 4 * Real.cos α * h4

/-- Steps 2 and 3: the trace of the commutator as a real number. -/
theorem trace_C_real (l m n : ℕ) : (C l m n).1.trace =
    ((2 + 4 * (Real.cos (Real.pi / l) ^ 2 + Real.cos (Real.pi / m) ^ 2 + Real.cos (Real.pi / n) ^ 2
      + 2 * Real.cos (Real.pi / l) * Real.cos (Real.pi / m) * Real.cos (Real.pi / n) - 1) : ℝ) : ℂ) := by
  rw [trace_C, w_add]
  simp only [twoCos]
  push_cast
  ring

/-- Step 3: if `1/l + 1/m + 1/n ≤ 1`, the trace of the commutator is at least `2`. -/
theorem two_le_trace {l m n : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : (1 / l + 1 / m + 1 / n : ℚ) ≤ 1) : ∃ t : ℝ, (C l m n).1.trace = t ∧ 2 ≤ t := by
  refine ⟨_, trace_C_real l m n, ?_⟩
  rw [four_cosines]
  have pos {k : ℕ} (hk : 2 ≤ k) : 0 < Real.pi / k :=
    div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < k))
  have pl := pos hl; have pm := pos hm; have pn := pos hn
  have sum : Real.pi / l + Real.pi / m + Real.pi / n ≤ Real.pi := by
    have h' : (1 / l + 1 / m + 1 / n : ℝ) ≤ 1 := by
      have := (Rat.cast_le (K := ℝ)).2 h
      push_cast at this; exact this
    calc _ = Real.pi * (1 / l + 1 / m + 1 / n : ℝ) := by ring
      _ ≤ Real.pi * 1 := by gcongr
      _ = _ := mul_one _
  generalize Real.pi / l = α at *
  generalize Real.pi / m = β at *
  generalize Real.pi / n = γ at *
  have c0 : 0 ≤ Real.cos ((α + β + γ) / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have c1 : 0 < Real.cos ((α + β + γ) / 2 - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < Real.cos ((α + β + γ) / 2 - β) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c3 : 0 < Real.cos ((α + β + γ) / 2 - γ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have : 0 ≤ 16 * Real.cos ((α + β + γ) / 2) * Real.cos ((α + β + γ) / 2 - α)
      * Real.cos ((α + β + γ) / 2 - β) * Real.cos ((α + β + γ) / 2 - γ) := by positivity
  linarith

/-! ### Step 4: the powers of the commutator never come back -/

/-- `C ≠ 1`, because `AB` and `BA` are different. -/
theorem C_ne_one (l m : ℕ) {n : ℕ} (hn : 2 ≤ n) : (C l m n).1 ≠ 1 := by
  intro h
  have h' : C l m n = 1 := Subtype.ext h
  have e : A l * B m n = B m n * A l := by
    rw [C, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
    exact h'
  have := congrFun (congrFun (congrArg Subtype.val e) 0) 0
  rw [AB_eq, BA_eq] at this
  exact ne_inv (w_ne n) hn (w_sq hn) (by simpa using this.symm)

/-- Step 4: if a matrix `X ≠ 1` with the determinant `1` has a real trace that is at least `2`, then
no power `X ^ k` with `k ≥ 1` is `1` or `-1`. -/
theorem never_back {X : M} (hd : X.det = 1) {t : ℝ} (ht : X.trace = t) (h2 : 2 ≤ t) (h1 : X ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) : X ^ k ≠ 1 ∧ X ^ k ≠ -1 := by
  rw [det_fin_two] at hd
  rw [trace_fin_two] at ht
  rcases h2.lt_or_eq with h2 | rfl
  · -- a real eigenvalue `r > 1`
    obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 1 < r ∧ r ^ 2 - t * r + 1 = 0 := by
      have q : 0 ≤ t ^ 2 - 4 := by nlinarith
      have s := Real.sq_sqrt q
      have s0 := Real.sqrt_nonneg (t ^ 2 - 4)
      exact ⟨(t + √(t ^ 2 - 4)) / 2, by linarith, by linear_combination s / 4⟩
    have e' : (r : ℂ) ^ 2 - t * r + 1 = 0 := by exact_mod_cast e
    have sing : (X - (r : ℂ) • 1).det = 0 := by
      rw [det_fin_two]
      simp
      linear_combination hd - r * ht + e'
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 sing
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    have pow : ∀ j : ℕ, X ^ j *ᵥ v = (r : ℂ) ^ j • v := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, pow_succ']
    have big : 1 < r ^ k := one_lt_pow₀ hr (by omega)
    constructor <;> intro q <;> have := pow k <;> rw [q] at this
    · rw [one_mulVec] at this
      have := smul_left_injective ℂ v0 (show (1 : ℂ) • v = (r : ℂ) ^ k • v by rw [one_smul]; exact this)
      have : (1 : ℝ) = r ^ k := by exact_mod_cast this
      linarith
    · rw [neg_mulVec, one_mulVec] at this
      have := smul_left_injective ℂ v0 (show (-1 : ℂ) • v = (r : ℂ) ^ k • v by rw [neg_one_smul]; exact this)
      have : (-1 : ℝ) = r ^ k := by exact_mod_cast this
      linarith
  · -- `X = 1 + N` with `N ≠ 0` and `N² = 0`
    obtain ⟨N, rfl⟩ : ∃ N, X = 1 + N := ⟨X - 1, by simp⟩
    have N0 : N ≠ 0 := by rintro rfl; simp at h1
    simp at hd ht
    have tr : N 0 0 + N 1 1 = 0 := by linear_combination ht
    have dt : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by linear_combination hd - tr
    have sq : N * N = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination N 0 0 * tr - dt
      · linear_combination N 0 1 * tr
      · linear_combination N 1 0 * tr
      · linear_combination N 1 1 * tr - dt
    have pow : ∀ j : ℕ, (1 + N) ^ j = 1 + (j : ℂ) • N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, sq]
        push_cast; module
    rw [pow]
    constructor
    · intro q
      have : (k : ℂ) • N = 0 := by simpa using q
      rcases smul_eq_zero.1 this with z | z
      · have : k = 0 := by exact_mod_cast z
        omega
      · exact N0 z
    · intro q
      have q := congrArg trace q
      simp [trace_fin_two] at q
      have : (2 : ℂ) = -2 := by linear_combination q - k * tr
      norm_num at this

/-! ### The group of matrices up to sign -/

/-- The subgroup `{1, -1}`. -/
def signs : Subgroup (SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {X | X.1 = 1 ∨ X.1 = -1}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy) <;> simp [hx, hy]
  inv_mem' := by
    rintro x (hx | hx)
    · obtain rfl : x = 1 := Subtype.ext hx
      simp
    · obtain rfl : x = -1 := Subtype.ext hx
      right; rw [inv_neg]; simp

instance : signs.Normal where
  conj_mem := by
    rintro x (hx | hx) g
    · obtain rfl : x = 1 := Subtype.ext hx
      simp
    · obtain rfl : x = -1 := Subtype.ext hx
      have : g * -1 * g⁻¹ = -1 := by simp
      rw [this]; exact .inr rfl

/-- The complex `2 × 2` matrices with the determinant `1`, divided by `{1, -1}`. -/
abbrev PSL := SpecialLinearGroup (Fin 2) ℂ ⧸ signs

/-- The class `±X`. -/
def pm : SpecialLinearGroup (Fin 2) ℂ →* PSL := QuotientGroup.mk' signs

lemma pm_eq_one {X : SpecialLinearGroup (Fin 2) ℂ} : pm X = 1 ↔ X.1 = 1 ∨ X.1 = -1 :=
  QuotientGroup.eq_one_iff X

lemma pm_order {X : SpecialLinearGroup (Fin 2) ℂ} {l : ℕ}
    (h : ∀ k : ℕ, (X.1 ^ k = 1 ∨ X.1 ^ k = -1) ↔ l ∣ k) : orderOf (pm X) = l := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ((h _).1 ?_)
  · rw [← map_pow, pm_eq_one]; simpa using (h l).2 dvd_rfl
  · have := pow_orderOf_eq_one (pm X)
    rw [← map_pow, pm_eq_one] at this
    simpa using this

lemma pm_pow {X : SpecialLinearGroup (Fin 2) ℂ} {l : ℕ}
    (h : ∀ k : ℕ, (X.1 ^ k = 1 ∨ X.1 ^ k = -1) ↔ l ∣ k) : pm X ^ l = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 (pm_order h).dvd

/-- The homomorphism from `T` with `a ↦ ±A`, `b ↦ ±B`. -/
noncomputable def toPSL {l m n : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n) : T l m n →* PSL :=
  toGroup (pm (A l)) (pm (B m n)) (pm_pow (A_order hl)) (pm_pow (B_order n hm))
    (by rw [← map_mul]; exact pm_pow (AB_order l m hn))

/-- Part (a): in `T` the elements `a`, `b`, `ab` have exactly the orders `l`, `m`, `n`. -/
theorem orders {l m n : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    orderOf (a l m n) = l ∧ orderOf (b l m n) = m ∧ orderOf (a l m n * b l m n) = n := by
  refine ⟨Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (a_pow l m n)) ?_,
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (b_pow l m n)) ?_,
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (ab_pow l m n)) ?_⟩
  · have := orderOf_map_dvd (toPSL hl hm hn) (a l m n)
    rwa [toPSL, toGroup_a, pm_order (A_order hl)] at this
  · have := orderOf_map_dvd (toPSL hl hm hn) (b l m n)
    rwa [toPSL, toGroup_b, pm_order (B_order n hm)] at this
  · have := orderOf_map_dvd (toPSL hl hm hn) (a l m n * b l m n)
    rwa [toPSL, map_mul, toGroup_a, toGroup_b, ← map_mul, pm_order (AB_order l m hn)] at this

/-- Part (b): if `1/l + 1/m + 1/n ≤ 1`, the commutator has infinite order, and `T` is infinite. -/
theorem commutator_infinite {l m n : ℕ} (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : (1 / l + 1 / m + 1 / n : ℚ) ≤ 1) :
    ¬ IsOfFinOrder (a l m n * b l m n * (a l m n)⁻¹ * (b l m n)⁻¹) ∧ Infinite (T l m n) := by
  have key : ¬ IsOfFinOrder (a l m n * b l m n * (a l m n)⁻¹ * (b l m n)⁻¹) := by
    intro fin
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have e := congrArg (toPSL hl hm hn) e
    simp only [toPSL, map_pow, map_mul, map_inv, toGroup_a, toGroup_b, map_one] at e
    simp only [← map_inv, ← map_mul, ← map_pow] at e
    rw [pm_eq_one] at e
    obtain ⟨t, ht, h2⟩ := two_le_trace hl hm hn h
    obtain ⟨p, q⟩ := never_back (C l m n).2 ht h2 (C_ne_one l m hn) hk
    exact e.elim p q
  refine ⟨key, not_finite_iff_infinite.1 fun _ => key (isOfFinOrder_of_finite _)⟩

end Arche.Lessons.Next.N2Obey.ThreeOrders
