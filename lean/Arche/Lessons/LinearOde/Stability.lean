import Mathlib

namespace Arche.Lessons.LinearOde.Stability
open NormedSpace Filter
open scoped Topology

variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- ana.ode.stability.proof, step 1. The nilpotent exponential terminates. -/
theorem polynomial {N : M} {q : ℕ} (hq : N ^ q = 0) (t : ℝ) :
    exp (t • N) = ∑ i ∈ Finset.range q, ((t ^ i / i.factorial : ℝ) • N ^ i) := by
  simp only [exp_eq_tsum ℝ]
  rw [tsum_eq_sum (s := Finset.range q)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
  · intro i hi
    rw [smul_pow, pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)) hq,
      smul_zero, smul_zero]

/-- ana.ode.stability.proof, step 1. Bound the polynomial after exponential damping. -/
theorem damped {N : M} (hn : IsNilpotent N) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(a*t)) * ‖exp (t • N)‖ ≤ C := by
  obtain ⟨q,hq⟩ := hn
  let c := fun i : ℕ => ‖N ^ i‖ / a ^ i
  refine ⟨1 + ∑ i ∈ Finset.range q, c i, by unfold c; positivity, ?_⟩
  intro t ht
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), polynomial hq]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  apply le_add_of_nonneg_of_le (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have bound : (a*t)^i / (i.factorial : ℝ) ≤ Real.exp (a*t) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (mul_nonneg ha.le ht) (i+1))
    exact Finset.single_le_sum (f := fun j : ℕ => (a*t)^j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (show 0 ≤ c i by unfold c; positivity))
  unfold c
  rw [mul_pow]
  exact le_of_eq (by field_simp)

variable [CompleteSpace M] [NormedAlgebra ℚ M]

/-- ana.ode.stability.proof, step 1. Absorb the nilpotent factor for every commuting pair. -/
theorem productBound {D N : M} (h : Commute D N) (hn : IsNilpotent N)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • (D + N))‖ ≤ ‖exp (t • D)‖ * (Real.exp (a*t) * C) := by
  obtain ⟨C,hC,hb⟩ := damped hn ha
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [smul_add, exp_add_of_commute ((h.smul_left t).smul_right t)]
  have b := hb t ht
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at b
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- ana.ode.stability.proof, step 2. A nonzero eigenmode cannot decay with nonnegative real part. -/
theorem mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) (z : ℂ) :
    Tendsto (fun t : ℝ => Complex.exp (t * z) • v) atTop (𝓝 0) → z.re < 0 := by
  intro h
  by_contra! hz
  have b := h.norm.eventually (gt_mem_nhds (show ‖(0 : E)‖ < ‖v‖ by simpa using hv))
  obtain ⟨t,ht,ht'⟩ := (b.and (eventually_ge_atTop (0 : ℝ))).exists
  rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at ht
  exact ht.not_ge (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ht' hz)))

/-- ana.ode.stability.proof, step 2. Test decay of every solution on an eigenvector. -/
theorem negative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E)
    (decay : ∀ x : ℝ → E, (∀ t, HasDerivAt x (A (x t)) t) → Tendsto x atTop (𝓝 0))
    {z : ℂ} {v : E} (hv : v ≠ 0) (he : A v = z • v) : z.re < 0 := by
  apply mode hv
  apply decay
  intro t
  rw [map_smul, he, smul_smul]
  have d : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  exact d.cexp.smul_const v

end Arche.Lessons.LinearOde.Stability
