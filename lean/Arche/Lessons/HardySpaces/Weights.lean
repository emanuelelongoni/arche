import Arche.Lessons.HardySpaces.Nehari
import Arche.Lessons.HardySpaces.Szego

open MeasureTheory Filter Topology Set Complex ComplexConjugate Polynomial
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Weights
noncomputable section

/-- The mean square of a polynomial is the sum of the squares of its coefficients. -/
lemma square (q : ℂ[X]) {N : ℕ} (h : q.natDegree < N) :
    ∫ ζ : Circle, ‖q.eval (ζ : ℂ)‖ ^ 2 ∂m = ∑ j ∈ Finset.range N, ‖q.coeff j‖ ^ 2 := by
  simp_rw [eval_eq_sum_range' h]
  exact Nehari.poly_sq _ _

/-- The integral of the exercise. -/
def J (p : ℂ[X]) : ℝ := ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 * ‖1 - (ζ : ℂ)‖ ^ 2 ∂m

lemma J_eq (p : ℂ[X]) : J p = ∫ ζ : Circle, ‖((1 - X) * p).eval (ζ : ℂ)‖ ^ 2 ∂m := by
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp [mul_pow, mul_comm]

/-- Step 1: the lower bound. -/
lemma lower {n : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ n) (h : p.eval 0 = 1) :
    1 + 1 / ((n : ℝ) + 1) ≤ J p := by
  set q := (1 - X) * p
  have dq : q.natDegree < n + 2 := by
    have h1 : (1 - X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    have := natDegree_mul_le (p := (1 - X : ℂ[X])) (q := p)
    exact lt_of_le_of_lt this (by omega)
  have q0 : q.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [q, h]
  have q1 : ∑ j ∈ Finset.range (n + 1), q.coeff (j + 1) = -1 := by
    have : q.eval 1 = 0 := by simp [q]
    rw [eval_eq_sum_range' dq, Finset.sum_range_succ'] at this
    simp only [one_pow, mul_one, q0] at this
    linear_combination this
  rw [J_eq, square _ dq, Finset.sum_range_succ', q0, norm_one, one_pow, add_comm]
  gcongr
  have a : 1 ≤ ∑ j ∈ Finset.range (n + 1), ‖q.coeff (j + 1)‖ := by
    have := norm_sum_le (Finset.range (n + 1)) fun j => q.coeff (j + 1)
    rwa [q1, norm_neg, norm_one] at this
  have b := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := fun j => ‖q.coeff (j + 1)‖)
  rw [Finset.card_range] at b
  push_cast at b
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Step 1: equality. -/
lemma attained (n : ℕ) : ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.eval 0 = 1 ∧ J p = 1 + 1 / ((n : ℝ) + 1) := by
  let c : ℂ := -(1 / ((n : ℂ) + 1))
  have n0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  let q : ℂ[X] := 1 + ∑ j ∈ Finset.range (n + 1), C c * X ^ (j + 1)
  have co (k : ℕ) : q.coeff k = if k = 0 then 1 else if k < n + 2 then c else 0 := by
    simp only [q, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_one]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range]
      simp
  have dq : q.natDegree < n + 2 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
    rw [co, ite_eq_right (by omega), ite_eq_right (by omega)]
  have r : q.IsRoot 1 := by
    simp only [IsRoot, q, eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, c]
    push_cast; field_simp; ring
  obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr r
  have hq : q = (1 - X) * -p' := by rw [hp', C_1]; ring
  refine ⟨-p', ?_, ?_, ?_⟩
  · by_cases z : p' = 0
    · simp [z]
    rw [hp', natDegree_mul (X_sub_C_ne_zero 1) z, natDegree_X_sub_C] at dq
    rw [natDegree_neg]; omega
  · have := congrArg (eval 0) hq
    rw [← coeff_zero_eq_eval_zero, co] at this
    simpa using this.symm
  · rw [J_eq, ← hq, square _ dq, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [co]; simp
    · have : ∀ j ∈ Finset.range (n + 1), ‖q.coeff (j + 1)‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := fun j hj => by
        rw [co, ite_eq_right (by omega), ite_eq_left (by have := Finset.mem_range.mp hj; omega)]
        simp only [c, norm_neg, norm_div, norm_one]
        congr 3
        exact_mod_cast Complex.norm_natCast (n + 1)
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; field_simp

/-- x.ana.hardy.weights.solution. Part (a): the smallest value is `1 + 1/(n+1)`, it tends to `1`,
and `∫ ln |1 - ζ|² dm = 0`. Part (b): the mean square over the upper half of the circle can be
made as small as one likes. -/
theorem weights :
    (∀ n : ℕ, IsLeast {v : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.eval 0 = 1 ∧
      v = ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 * ‖1 - (ζ : ℂ)‖ ^ 2 ∂m} (1 + 1 / ((n : ℝ) + 1))) ∧
    Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) ∧
    (Integrable (fun ζ : Circle => Real.log (‖1 - (ζ : ℂ)‖ ^ 2)) m ∧
      ∫ ζ : Circle, Real.log (‖1 - (ζ : ℂ)‖ ^ 2) ∂m = 0) ∧
    ∀ ε > 0, ∃ p : ℂ[X], p.eval 0 = 1 ∧
      ∫ ζ in {ζ : Circle | 0 ≤ (ζ : ℂ).im}, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂m < ε := by
  have lim : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  refine ⟨fun n => ⟨?_, ?_⟩, lim, ?_, fun ε he => ?_⟩
  · obtain ⟨p, h1, h2, h3⟩ := attained n
    exact ⟨p, h1, h2, h3.symm⟩
  · rintro _ ⟨p, h1, h2, rfl⟩
    exact lower h1 h2
  · -- Step 2
    let w : Circle → ℝ := fun ζ => ‖1 - (ζ : ℂ)‖ ^ 2
    have h0 : ∀ ζ, 0 ≤ w ζ := fun ζ => by positivity
    have hw : Integrable w m := cont_int (by fun_prop)
    have := Szego.fin hw
    obtain ⟨A, B⟩ := Szego.szego (Szego.wm w) 0 w h0 hw Measure.MutuallySingular.zero_left (add_zero _).symm
    change (_ → Singular.d (Szego.wm w) = _) at A
    change (_ → Singular.d (Szego.wm w) = 0) at B
    have val (p : ℂ[X]) : ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂(Szego.wm w) = J p := Szego.int_wm h0 hw _
    have one : Singular.d (Szego.wm w) = 1 := by
      apply le_antisymm
      · refine ge_of_tendsto' lim fun n => ?_
        obtain ⟨p, -, h2, h3⟩ := attained n
        rw [← h3, ← val]; exact Singular.d_le _ h2
      · refine Singular.le_d fun p hp => ?_
        rw [val]
        refine le_trans ?_ (lower le_rfl hp)
        have : 0 ≤ 1 / ((p.natDegree : ℝ) + 1) := by positivity
        linarith
    have both : (∀ᵐ ζ ∂m, 0 < w ζ) ∧ Integrable (fun ζ => Real.log (w ζ)) m := by
      by_contra no
      exact one_ne_zero (one.symm.trans (B no))
    exact ⟨both.2, (Real.exp_eq_one_iff _).mp ((A both).symm.trans one)⟩
  · -- Step 3
    let U : Set Circle := {ζ : Circle | 0 ≤ (ζ : ℂ).im}
    have cU : IsClosed U := isClosed_le continuous_const (by fun_prop)
    let w : Circle → ℝ := U.indicator fun _ => 1
    have h0 : ∀ ζ, 0 ≤ w ζ := fun ζ => indicator_nonneg (fun _ _ => zero_le_one) ζ
    have hw : Integrable w m := (integrable_const _).indicator cU.measurableSet
    have := Szego.fin hw
    have B := (Szego.szego (Szego.wm w) 0 w h0 hw Measure.MutuallySingular.zero_left (add_zero _).symm).2
    have no : ¬ ((∀ᵐ ζ ∂m, 0 < w ζ) ∧ Integrable (fun ζ => Real.log (w ζ)) m) := by
      rintro ⟨h, -⟩
      have : m Uᶜ = 0 := by
        refine measure_mono_null (fun ζ hζ => ?_) h
        simp [w, show ζ ∉ U from hζ]
      refine (cU.isOpen_compl.measure_pos m ⟨Circle.exp (-(π / 2)), ?_⟩).ne' this
      simp only [U, mem_compl_iff, mem_ofPred_eq, not_le, Circle.coe_exp, exp_ofReal_mul_I_im,
        Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    obtain ⟨⟨p, hp⟩, h⟩ := exists_lt_of_ciInf_lt ((B no).trans_lt he)
    refine ⟨p, hp, lt_of_eq_of_lt ?_ h⟩
    rw [Szego.int_wm h0 hw, ← integral_indicator cU.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    by_cases k : ζ ∈ U
    · simp only [w, indicator_of_mem k, mul_one]
    · simp only [w, indicator_of_notMem k, mul_zero]

end
end Arche.Lessons.HardySpaces.Weights
