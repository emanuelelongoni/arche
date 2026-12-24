import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# A finite sum of squares of cotangents

The numbers `cot² (kπ/N)`, for `N = 2m + 1` and `1 ≤ k ≤ m`, are the roots of one polynomial,
which comes from the imaginary part of `(cos x + i sin x)^N`.
-/

namespace Arche.Lessons.ClassicalNumbers.CotangentSum

open Polynomial Finset

/-- The polynomial `P(t) = ∑ (-1)^j (N choose 2j+1) t^(m-j)` with `N = 2m + 1`. -/
noncomputable def P (m : ℕ) : ℝ[X] :=
  ∑ j ∈ range (m + 1), C ((-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ)) * X ^ (m - j)

/-- The angle `kπ/N`. -/
noncomputable def angle (m k : ℕ) : ℝ := k * Real.pi / (2 * m + 1)

lemma sum_pairs {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), a k = ∑ j ∈ range n, (a (2 * j) + a (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, add_assoc]

/-- Step 1, first half: `sin Nx` is the imaginary part of `(cos x + i sin x)^N`, expanded by
the binomial theorem. -/
theorem sin_multiple (m : ℕ) (x : ℝ) :
    Real.sin ((2 * m + 1 : ℕ) * x) = ∑ j ∈ range (m + 1),
      (-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
        (Real.cos x ^ (2 * (m - j)) * Real.sin x ^ (2 * j + 1)) := by
  have moivre : (Complex.cos x + Complex.sin x * Complex.I) ^ (2 * m + 1) =
      Complex.cos ((2 * m + 1 : ℕ) * x) + Complex.sin ((2 * m + 1 : ℕ) * x) * Complex.I :=
    Complex.cos_add_sin_mul_I_pow _ _
  have im : Real.sin ((2 * m + 1 : ℕ) * x) =
      ((Complex.cos x + Complex.sin x * Complex.I) ^ (2 * m + 1)).im := by
    rw [moivre]
    have h₁ : Complex.cos ((2 * m + 1 : ℕ) * x) = (Real.cos ((2 * m + 1 : ℕ) * x) : ℂ) := by
      push_cast; rfl
    have h₂ : Complex.sin ((2 * m + 1 : ℕ) * x) = (Real.sin ((2 * m + 1 : ℕ) * x) : ℂ) := by
      push_cast; rfl
    rw [h₁, h₂, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    ring
  rw [im, add_comm (Complex.cos x), add_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    sum_pairs, Complex.im_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have even : (Complex.sin x * Complex.I) ^ (2 * j) * Complex.cos x ^ (2 * m + 1 - 2 * j) *
      ((2 * m + 1).choose (2 * j) : ℂ) =
      (((-1) ^ j * Real.sin x ^ (2 * j) * Real.cos x ^ (2 * m + 1 - 2 * j) *
        ((2 * m + 1).choose (2 * j) : ℝ) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast
    ring
  have odd : (Complex.sin x * Complex.I) ^ (2 * j + 1) *
      Complex.cos x ^ (2 * m + 1 - (2 * j + 1)) * ((2 * m + 1).choose (2 * j + 1) : ℂ) =
      (((-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) *
        (Real.cos x ^ (2 * (m - j)) * Real.sin x ^ (2 * j + 1)) : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq,
      show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega]
    push_cast
    ring
  rw [even, odd, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
  ring

/-- Step 1: `sin Nx / sin^N x = P(cot² x)`. -/
theorem quotient (m : ℕ) {x : ℝ} (h₀ : 0 < x) (h₁ : x < Real.pi / 2) :
    Real.sin ((2 * m + 1 : ℕ) * x) / Real.sin x ^ (2 * m + 1) = (P m).eval (Real.cot x ^ 2) := by
  have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith [Real.pi_pos])).ne'
  rw [sin_multiple, sum_div, P, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : Real.sin x ^ (2 * m + 1) = Real.sin x ^ (2 * (m - j)) * Real.sin x ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [eval_mul, eval_C, eval_pow, eval_X, Real.cot_eq_cos_div_sin, ← pow_mul, div_pow, e]
  field_simp

/-- The coefficients of `P`. -/
lemma coeff_P (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    (P m).coeff (m - j) = (-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) := by
  rw [P, finsetSum_coeff, sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
  · intro i hi hij
    have := mem_range.mp hi
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

/-- Step 2: the coefficient of `t^m` is `N`. -/
lemma coeff_top (m : ℕ) : (P m).coeff m = 2 * m + 1 := by
  simpa using coeff_P m (Nat.zero_le m)

/-- Step 2: `P` has the degree `m`. -/
lemma natDegree_P (m : ℕ) : (P m).natDegree = m := by
  apply le_antisymm
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · apply le_natDegree_of_ne_zero
    rw [coeff_top]
    positivity

lemma angle_pos {m k : ℕ} (hk : 1 ≤ k) : 0 < angle m k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.pi_pos
  unfold angle
  positivity

lemma angle_lt {m k : ℕ} (hk : k ≤ m) : angle m k < Real.pi / 2 := by
  have : (k : ℝ) ≤ m := by exact_mod_cast hk
  unfold angle
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [Real.pi_pos]

/-- The cotangent is positive between `0` and `π/2`. -/
lemma cot_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < Real.pi / 2) : 0 < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩)
    (Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith))

/-- The cotangent is strictly decreasing between `0` and `π/2`. -/
lemma cot_lt {x y : ℝ} (h₀ : 0 < x) (hxy : x < y) (h₁ : y < Real.pi / 2) :
    Real.cot y < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  exact div_lt_div₀ (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h₀.le h₁.le hxy)
    (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h₁.le hxy).le
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
    (Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith))

/-- Step 2: the numbers `t_k` are different. -/
lemma injective (m : ℕ) : Set.InjOn (fun k => Real.cot (angle m k) ^ 2) (Icc 1 m : Finset ℕ) := by
  have key : ∀ k l : ℕ, 1 ≤ k → k < l → l ≤ m →
      Real.cot (angle m l) ^ 2 < Real.cot (angle m k) ^ 2 := by
    intro k l hk hkl hl
    have hlt : angle m k < angle m l := by
      have : (k : ℝ) < l := by exact_mod_cast hkl
      unfold angle
      gcongr
    exact pow_lt_pow_left₀ (cot_lt (angle_pos hk) hlt (angle_lt hl))
      (cot_pos (angle_pos (hk.trans hkl.le)) (angle_lt hl)).le two_ne_zero
  intro k hk l hl e
  rw [mem_coe, mem_Icc] at hk hl
  rcases lt_trichotomy k l with h | h | h
  · exact absurd e (key k l hk.1 h hl.2).ne'
  · exact h
  · exact absurd e (key l k hl.1 h hk.2).ne

/-- Step 2: every `t_k` is a root. -/
lemma root {m k : ℕ} (hk : k ∈ Icc 1 m) : (P m).eval (Real.cot (angle m k) ^ 2) = 0 := by
  rw [mem_Icc] at hk
  rw [← quotient m (angle_pos hk.1) (angle_lt hk.2)]
  have : ((2 * m + 1 : ℕ) : ℝ) * angle m k = k * Real.pi := by
    unfold angle
    push_cast
    field_simp
  rw [this, Real.sin_nat_mul_pi, zero_div]

/-- Step 2: a polynomial of degree `m` has no more than `m` roots, so the `t_k` are all of them. -/
theorem roots_P (m : ℕ) :
    (P m).roots = (Icc 1 m).val.map fun k => Real.cot (angle m k) ^ 2 := by
  have h0 : P m ≠ 0 := by
    intro h
    have := coeff_top m
    rw [h, coeff_zero] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hn : ((Icc 1 m).val.map fun k => Real.cot (angle m k) ^ 2).Nodup :=
    Multiset.Nodup.map_on (fun k hk l hl e => injective m hk hl e) (Icc 1 m).nodup
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset hn]
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp ht
    exact (mem_roots h0).mpr (root hk)
  · calc (P m).roots.card ≤ (P m).natDegree := card_roots' _
      _ = _ := by simp [natDegree_P]

/-- Step 3: `P(t) = N ∏ (t - t_k)`. -/
theorem factored (m : ℕ) :
    P m = C (2 * m + 1 : ℝ) * ∏ k ∈ Icc 1 m, (X - C (Real.cot (angle m k) ^ 2)) := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P m) (by simp [roots_P, natDegree_P])
  rw [leadingCoeff, natDegree_P, coeff_top, roots_P, Multiset.map_map] at h
  exact h.symm

/-- Certifies nt.second-proofs.cotangent-sum.proof, the sum of the squares of the cotangents. -/
theorem cotangents {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, Real.cot (k * Real.pi / (2 * m + 1)) ^ 2 = m * (2 * m - 1) / 3 := by
  have right : (P m).coeff (m - 1) =
      -((2 * m + 1) * ∑ k ∈ Icc 1 m, Real.cot (angle m k) ^ 2) := by
    have := prod_X_sub_C_coeff_card_pred (Icc 1 m) (fun k => Real.cot (angle m k) ^ 2)
      (by simp; omega)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    rw [factored, coeff_C_mul, this]
    ring
  have left : (P m).coeff (m - 1) = -((2 * m + 1).choose 3 : ℝ) := by
    simpa using coeff_P m hm
  have binom : ((2 * m + 1).choose 3 : ℝ) = (2 * m + 1) * (2 * m) * (2 * m - 1) / 6 := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    have e : (descPochhammer ℝ 3).eval ((2 * m + 1 : ℕ) : ℝ) =
        (2 * m + 1) * (2 * m) * (2 * m - 1) := by
      simp only [descPochhammer_succ_right, descPochhammer_zero, eval_mul, eval_sub, eval_X,
        eval_natCast, eval_one]
      push_cast
      ring
    rw [e]
    norm_num [Nat.factorial]
  have hN : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  have e : (2 * m + 1 : ℝ) * ∑ k ∈ Icc 1 m, Real.cot (angle m k) ^ 2 =
      (2 * m + 1) * (m * (2 * m - 1) / 3) := by
    linear_combination right - left + binom
  exact mul_left_cancel₀ hN e

/-- `1/sin² x = 1 + cot² x`. -/
lemma cosecant {x : ℝ} (h : Real.sin x ≠ 0) : 1 / Real.sin x ^ 2 = 1 + Real.cot x ^ 2 := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linarith [Real.sin_sq_add_cos_sq x]

/-- Certifies nt.second-proofs.cotangent-sum.proof, both formulas. -/
theorem cotangentSum {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, Real.cot (k * Real.pi / (2 * m + 1)) ^ 2 = m * (2 * m - 1) / 3 ∧
    ∑ k ∈ Icc 1 m, 1 / Real.sin (k * Real.pi / (2 * m + 1)) ^ 2 = 2 * (m : ℝ) * (m + 1) / 3 := by
  refine ⟨cotangents hm, ?_⟩
  have : ∀ k ∈ Icc 1 m, 1 / Real.sin (k * Real.pi / (2 * m + 1)) ^ 2 =
      1 + Real.cot (k * Real.pi / (2 * m + 1)) ^ 2 := by
    intro k hk
    rw [mem_Icc] at hk
    exact cosecant (Real.sin_pos_of_pos_of_lt_pi (angle_pos hk.1)
      ((angle_lt hk.2).trans (by linarith [Real.pi_pos]))).ne'
  rw [sum_congr rfl this, sum_add_distrib, cotangents hm]
  simp
  ring

/-- The case `m = 1` of the statement: the angle is `π/3`, and the sums are `1/3` and `4/3`. -/
theorem smallest : Real.cot (Real.pi / 3) ^ 2 = 1 / 3 ∧ 1 / Real.sin (Real.pi / 3) ^ 2 = 4 / 3 := by
  have h := cotangentSum (m := 1) le_rfl
  simp only [Icc_self, sum_singleton, Nat.cast_one, one_mul] at h
  norm_num at h ⊢
  exact h

end Arche.Lessons.ClassicalNumbers.CotangentSum
