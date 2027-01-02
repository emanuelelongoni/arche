import Mathlib
import Arche.Developments.PercentsAdd.Basic

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Negative

open Filter Topology Matrix
open NormedSpace (exp)

abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def Sol (A : M) (u : ℝ → V) := ∀ t, HasDerivAt u (A *ᵥ u t) t

lemma decay (A : M) (h : A.trace = -2) :
    ∃ u : ℝ → V, Sol A u ∧ u 0 ≠ 0 ∧ Tendsto u atTop (𝓝 0) := by
  let B := A.map Complex.ofReal
  have hr : B.trace.re = -2 := by
    simpa [B, trace, Fin.sum_univ_two] using h
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ B.charpoly.roots, z.re < 0 := by
    by_contra! he
    have t : 0 ≤ Complex.reCLM B.charpoly.roots.sum := by
      rw [map_multiset_sum]
      apply Multiset.sum_nonneg
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact he w hw
    rw [← Matrix.trace_eq_sum_roots_charpoly] at t
    change 0 ≤ B.trace.re at t
    linarith
  have eig : Module.End.HasEigenvalue B.mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin]
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv0
  change v j ≠ 0 at hj
  let u : ℝ → V := fun t i => (Complex.exp (z * t) * (v j)⁻¹ * v i).re
  refine ⟨u, ?_, ?_, ?_⟩
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    have e : ∑ k, (A i k : ℂ) * v k = z * v i := congrFun hv.apply_eq_smul i
    have d := ((((hasDerivAt_id' (t : ℂ)).const_mul z).cexp.mul_const (v j)⁻¹).mul_const (v i)).real_of_complex
    convert d using 1
    change ∑ k, A i k * u t k = _
    have eq : Complex.exp (z * t) * (z * 1) * (v j)⁻¹ * v i =
        ∑ k, (A i k : ℂ) * (Complex.exp (z * t) * (v j)⁻¹ * v k) := by
      calc
        _ = (Complex.exp (z * t) * (v j)⁻¹) * (z * v i) := by ring
        _ = _ := by rw [← e, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [eq, Complex.re_sum]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,u]
  · intro hh
    have q := congrFun hh j
    simp only [u,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,inv_mul_cancel₀ hj,Complex.one_re,Pi.zero_apply] at q
    exact one_ne_zero q
  · have lim : Tendsto (fun t : ℝ => Complex.exp (z * t)) atTop (𝓝 0) := by
      rw [Complex.tendsto_exp_nhds_zero_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (tendsto_const_mul_atBot_of_neg hn).mpr tendsto_id
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_def, u, zero_mul, Complex.zero_re, Pi.zero_apply] using (Complex.continuous_re.tendsto _).comp
      ((lim.mul_const (v j)⁻¹).mul_const (v i))

lemma grows : ∃ (A : M) (u : ℝ → V), A.trace = -2 ∧ Sol A u ∧ ¬ Tendsto u atTop (𝓝 0) := by
  refine ⟨!![1,0;0,-3], fun t => ![Real.exp t, 0], ?_, ?_, ?_⟩
  · norm_num [trace,Fin.sum_univ_two]
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,Real.hasDerivAt_exp]
    exact hasDerivAt_const t (0:ℝ)
  · intro h
    have l : Tendsto Real.exp atTop (𝓝 0) := tendsto_pi_nhds.mp h 0
    exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_exp_atTop _ l

noncomputable def area (p q r : V) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2

lemma scale (B : M) (p q r : V) :
    area (B *ᵥ p) (B *ᵥ q) (B *ᵥ r) = |B.det| * area p q r := by
  unfold area
  rw [← mul_div_assoc, ← abs_mul]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  congr 2
  ring

theorem negative_trace :
    (∀ A : M, A.trace = -2 →
      (∀ p q r : V, 0 < area p q r →
        area (exp ((1:ℝ) • A) *ᵥ p) (exp ((1:ℝ) • A) *ᵥ q)
          (exp ((1:ℝ) • A) *ᵥ r) < area p q r) ∧
      (∀ t : ℝ, (exp (t • A)).det ≠ -1) ∧
      (∃ u : ℝ → V, Sol A u ∧ u 0 ≠ 0 ∧ Tendsto u atTop (𝓝 0))) ∧
    (∃ (A : M) (u : ℝ → V), A.trace = -2 ∧ Sol A u ∧ ¬ Tendsto u atTop (𝓝 0)) := by
  refine ⟨fun A h => ⟨?_, ?_, decay A h⟩, grows⟩
  · intro p q r ha
    rw [scale, one_smul, Arche.Developments.PercentsAdd.matrix_det_exp, h,
      ← Real.exp_eq_exp_ℝ, abs_of_pos (Real.exp_pos _)]
    exact mul_lt_of_lt_one_left ha (Real.exp_lt_one_iff.mpr (by norm_num))
  · intro t
    rw [Arche.Developments.PercentsAdd.matrix_det_exp, ← Real.exp_eq_exp_ℝ]
    exact ne_of_gt (lt_trans (by norm_num) (Real.exp_pos _))

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce2.Negative
