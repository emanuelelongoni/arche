import Arche.Lessons.FourierSeries.Fejer
open Filter Topology
open Arche.Lessons.FourierSeries.Bessel Arche.Lessons.FourierSeries.Fejer
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Fejer

lemma approx {L : ℝ} {F : ℝ → ℝ} (hl : 0 < L) (p : Function.Periodic F (2*L))
    (o : ∀ x, F (-x) = -F x) (c : Continuous F) (ε : ℝ) (he : 0 < ε) :
    ∃ G : ℝ → ℝ, Function.Periodic G (2*L) ∧ (∀ x, G (-x) = -G x) ∧
      ContDiff ℝ 2 G ∧ ∀ x, |G x - F x| < ε := by
  let g := fun y : ℝ => (F (y*(2*L)) : ℂ)
  have per : Function.Periodic g 1 := by
    intro y
    simp [g,add_mul,p _]
  let f : C(T,ℂ) := ⟨AddCircle.liftIco 1 0 g,AddCircle.liftIco_zero_continuous
    (by simpa using (per 0).symm) (by unfold g; fun_prop)⟩
  have e (x : ℝ) : f ((x/(2*L) : ℝ) : T) = F x := by
    change AddCircle.liftIco 1 0 g _ = _
    rw [AddCircle.liftIco_coe_apply_of_periodic per]
    simp [g,div_mul_cancel₀ _ (by positivity : 2*L ≠ 0)]
  have h := fejer f
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff] at h
  obtain ⟨N,hn⟩ := (h ε he).exists
  let P := fun x : ℝ => (sigma f N ((x/(2*L) : ℝ) : T)).re
  have close (x : ℝ) : |P x - F x| < ε := by
    have h := hn ((x/(2*L) : ℝ) : T)
    rw [dist_comm,dist_eq_norm,e] at h
    simpa [P] using (Complex.abs_re_le_norm _).trans_lt h
  have period : Function.Periodic P (2*L) := by
    intro x
    unfold P
    rw [add_div,div_self (by positivity : 2*L ≠ 0),AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let G := fun x => (P x - P (-x))/2
  refine ⟨G,fun x => ?_,fun x => ?_,?_,fun x => ?_⟩
  · unfold G
    rw [period x,show -(x+2*L) = -x-2*L by ring,period.sub_eq]
  · unfold G; rw [neg_neg];ring
  · have E : G = fun x => ∑ n ∈ band N,
        -(w N n * a f n).im * Real.sin ((n:ℝ)*Real.pi*x/L) := by
      funext x
      simp only [G,P,sigma,poly,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
        Complex.re_sum,← Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      have arg (y : ℝ) : 2 * (Real.pi:ℂ) * Complex.I * n * ((y/(2*L):ℝ):ℂ) / (↑(1:ℝ):ℂ) =
          (((n:ℝ)*Real.pi*y/L : ℝ):ℂ) * Complex.I := by push_cast; ring
      simp only [Arche.Lessons.FourierSeries.Bessel.e,AddCircle.fourier_coe_apply,arg,
        Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
      simp only [mul_neg,neg_div,Real.cos_neg,Real.sin_neg]
      ring
    rw [E]; fun_prop
  · have e := abs_lt.mp (close x)
    have d := abs_lt.mp (close (-x))
    rw [o] at d
    unfold G
    rw [abs_lt];constructor <;> linarith

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Fejer
