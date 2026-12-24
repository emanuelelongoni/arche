import Arche.Lessons.First.W7Extensions.MinimalPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# A real and a complex cube root of two

Certifies `fld.extensions.false-same-polynomial.witness`.
-/

namespace Arche.Lessons.First.W7Extensions.SamePolynomial

open Polynomial IntermediateField OneElement MinimalPolynomial

/-- The real cube root of two, as a complex number. -/
noncomputable def a : ℂ := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)

/-- `ω = e^(2πi/3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `b = ω a`. -/
noncomputable def b : ℂ := ω * a

theorem a_cube : a ^ 3 = 2 := by
  have h : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [a, ← Complex.ofReal_pow, h]
  norm_num

theorem ω_primitive : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem b_cube : b ^ 3 = 2 := by rw [b, mul_pow, ω_primitive.pow_eq_one, one_mul, a_cube]

theorem a_ne_zero : a ≠ 0 := by
  intro h
  have := a_cube
  norm_num [h] at this

/-- `ω` is not real: a real number whose cube is `1` is `1`. -/
theorem ω_not_real (r : ℝ) : (r : ℂ) ≠ ω := by
  intro h
  have h3 : r ^ 3 = 1 := by
    have := ω_primitive.pow_eq_one
    rw [← h] at this
    exact_mod_cast this
  have h1 : r = 1 := by nlinarith [sq_nonneg (r + 1), sq_nonneg r, sq_nonneg (r - 1)]
  exact ω_primitive.ne_one (by norm_num) (by rw [← h, h1, Complex.ofReal_one])

theorem b_not_real (r : ℝ) : (r : ℂ) ≠ b := by
  intro h
  apply ω_not_real (r / (2 : ℝ) ^ (1 / 3 : ℝ))
  rw [Complex.ofReal_div, h]
  exact mul_div_cancel_right₀ ω a_ne_zero

/-- `X³ - 2` has no rational root: the exponent of `2` in a cube is a multiple of `3`. -/
theorem no_root (r : ℚ) : r ^ 3 ≠ 2 := by
  intro h
  have h2 := congrArg (padicValRat 2) h
  have hr : r ≠ 0 := by rintro rfl; norm_num at h
  have : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.pow, this] at h2
  push_cast at h2
  omega

theorem monic : (X ^ 3 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)

/-- `X³ - 2` has degree `3` and no root, so it is irreducible. -/
theorem irred : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  have hd : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C _
  rw [monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have := (mem_roots monic.ne_zero).1 hr
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
  exact no_root r this

/-- An irreducible monic polynomial is the minimal polynomial of each of its roots. -/
theorem minpoly_eq {x : ℂ} (hx : x ^ 3 = 2) : (X ^ 3 - C 2 : ℚ[X]) = minpoly ℚ x := by
  have h0 : aeval x (X ^ 3 - C 2 : ℚ[X]) = 0 := by simp [hx]
  have h := minimal_polynomial x _ monic h0
  exact h.2.2 ((h.1.out 1 3).2 irred)

/-- All elements of `ℚ(a)` are real. -/
theorem real_of_mem {x : ℂ} (hx : x ∈ ℚ⟮a⟯) : ∃ r : ℝ, (r : ℂ) = x := by
  let R : IntermediateField ℚ ℂ := (Complex.ofRealAm.restrictScalars ℚ).fieldRange
  have h : ℚ⟮a⟯ ≤ R := adjoin_simple_le_iff.2 ⟨(2 : ℝ) ^ (1 / 3 : ℝ), rfl⟩
  exact h hx

theorem b_not_mem : b ∉ ℚ⟮a⟯ := fun h => by
  obtain ⟨r, hr⟩ := real_of_mem h
  exact b_not_real r hr

section True

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- *What is true.* Both fields are copies of `K[X]/(m)`, so `f(x) ↦ f(y)` is an isomorphism. -/
theorem isomorphic {x y : L} (hx : IsAlgebraic K x) (hxy : minpoly K x = minpoly K y) :
    ∃ e : K⟮x⟯ ≃ₐ[K] K⟮y⟯, ∀ f : K[X], (e ⟨aeval x f, eval_mem x f⟩ : L) = aeval y f := by
  have gx := generates_minpoly hx
  have gy : Generates y (minpoly K x) := by
    have hy : IsAlgebraic K y := by
      by_contra h
      have := minpoly.eq_zero (A := K) (x := y) fun hi => h hi.isAlgebraic
      exact gx.1.ne_zero (hxy.trans this)
    exact hxy ▸ generates_minpoly hy
  let ex : ring K x ≃ₐ[K] K⟮x⟯ := Subalgebra.equivOfEq _ _ (ring_eq_field gx)
  let ey : ring K y ≃ₐ[K] K⟮y⟯ := Subalgebra.equivOfEq _ _ (ring_eq_field gy)
  refine ⟨(ex.symm.trans (quotientEquiv gx).symm).trans ((quotientEquiv gy).trans ey), fun f => ?_⟩
  have h1 : (quotientEquiv gx).symm (ex.symm ⟨aeval x f, eval_mem x f⟩)
      = Ideal.Quotient.mk _ f := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  change ((quotientEquiv gy) ((quotientEquiv gx).symm (ex.symm ⟨aeval x f, eval_mem x f⟩)) : L) = _
  rw [h1]
  rfl

/-- *What is true.* If `X² + pX + q` has the roots `x` and `y`, then `y = -p - x`, and the two
fields are equal. -/
theorem quadratic {x y : L} {p q : K}
    (h : (X ^ 2 + C p * X + C q : K[X]).map (algebraMap K L) = (X - C x) * (X - C y)) :
    y = -algebraMap K L p - x ∧ K⟮x⟯ = K⟮y⟯ := by
  have h1 : algebraMap K L p = -x - y := by
    have := congrArg (fun f : L[X] => f.eval 1 - f.eval 0) h
    simp at this
    linear_combination this
  have hy : y = -algebraMap K L p - x := by rw [h1]; ring
  refine ⟨hy, le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)⟩
  · have : x = -algebraMap K L p - y := by rw [h1]; ring
    rw [this]
    exact sub_mem (neg_mem (IntermediateField.algebraMap_mem _ p)) (mem_adjoin_simple_self K y)
  · rw [hy]
    exact sub_mem (neg_mem (IntermediateField.algebraMap_mem _ p)) (mem_adjoin_simple_self K x)

/-- The claim holds in degree `2`: two elements with the same minimal polynomial of degree `2`
generate the same field. -/
theorem same_field_of_degree_two {x y : L} (hxy : minpoly K x = minpoly K y)
    (h2 : (minpoly K x).natDegree = 2) : K⟮x⟯ = K⟮y⟯ := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  have hm : (minpoly K x).Monic := by
    refine minpoly.monic ?_
    by_contra h
    rw [minpoly.eq_zero h] at h2
    simp at h2
  set p := (minpoly K x).coeff 1
  set q := (minpoly K x).coeff 0
  have hform : minpoly K x = X ^ 2 + C p * X + C q := by
    have hc : (minpoly K x).coeff 2 = 1 := by rw [← h2]; exact hm
    conv_lhs => rw [(minpoly K x).as_sum_range_C_mul_X_pow, h2]
    simp [Finset.sum_range_succ, hc, p, q]
    ring
  have hx : x ^ 2 + algebraMap K L p * x + algebraMap K L q = 0 := by
    have := minpoly.aeval K x
    rw [hform] at this
    simpa using this
  have hy : y ^ 2 + algebraMap K L p * y + algebraMap K L q = 0 := by
    have := minpoly.aeval K y
    rw [← hxy, hform] at this
    simpa using this
  have hs : x + y + algebraMap K L p = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination hx - hy
  refine (quadratic (p := p) (q := q) ?_).2
  have hp : algebraMap K L p = -x - y := by linear_combination hs
  have hq : algebraMap K L q = x * y := by linear_combination hx - x * hs
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, hp, hq,
    map_sub, map_neg, map_mul]
  ring

end True

/-- `fld.extensions.false-same-polynomial.witness`. The numbers `a = ∛2` and `b = ωa` have the
minimal polynomial `X³ - 2` over `ℚ`, but `b ∉ ℚ(a)`, so the claim is false. -/
theorem witness :
    (a ^ 3 = 2 ∧ b ^ 3 = 2 ∧ Irreducible (X ^ 3 - C 2 : ℚ[X]) ∧
      minpoly ℚ a = X ^ 3 - C 2 ∧ minpoly ℚ b = X ^ 3 - C 2 ∧
      (∀ x ∈ ℚ⟮a⟯, ∃ r : ℝ, (r : ℂ) = x) ∧ b ∉ ℚ⟮a⟯ ∧ ℚ⟮a⟯ ≠ ℚ⟮b⟯) ∧
    ¬ (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x y : L), IsAlgebraic K x →
      IsAlgebraic K y → minpoly K x = minpoly K y → K⟮x⟯ = K⟮y⟯) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x y : L), IsAlgebraic K x →
      minpoly K x = minpoly K y →
      (∃ e : K⟮x⟯ ≃ₐ[K] K⟮y⟯, ∀ f : K[X], (e ⟨aeval x f, eval_mem x f⟩ : L) = aeval y f) ∧
      ((minpoly K x).natDegree = 2 → K⟮x⟯ = K⟮y⟯)) := by
  have hne : ℚ⟮a⟯ ≠ ℚ⟮b⟯ := fun h => b_not_mem (h ▸ mem_adjoin_simple_self ℚ b)
  have alg {x : ℂ} (hx : x ^ 3 = 2) : IsAlgebraic ℚ x := ⟨_, monic.ne_zero, by simp [hx]⟩
  refine ⟨⟨a_cube, b_cube, irred, (minpoly_eq a_cube).symm, (minpoly_eq b_cube).symm,
    fun _ => real_of_mem, b_not_mem, hne⟩, fun h => hne (h ℚ ℂ a b (alg a_cube) (alg b_cube)
      ((minpoly_eq a_cube).symm.trans (minpoly_eq b_cube))), ?_⟩
  intro K L _ _ _ x y hx hxy
  exact ⟨isomorphic hx hxy, same_field_of_degree_two hxy⟩

end Arche.Lessons.First.W7Extensions.SamePolynomial
