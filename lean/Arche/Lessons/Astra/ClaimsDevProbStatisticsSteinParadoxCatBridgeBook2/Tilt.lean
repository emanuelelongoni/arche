import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Shared

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Tilt
open MeasureTheory Arche.Lessons.Statistics.SteinParadox Arche.Lessons.Statistics.SteinLemma
open Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Shared

noncomputable section
private abbrev ν := law (fun _ : Fin 2 => (0:ℝ)) 1
private abbrev ins (z : ℝ) (y : Fin 2 → ℝ) : V := (0 : Fin 3).insertNth z y

private lemma slices {t : ℝ} {F : V → ℝ} (hF : Integrable F (μ t)) :
    (∫ x, F x ∂μ t) = (∫ y, ∫ z, F (ins z y) ∂normal t 1 ∂ν) ∧
    Integrable (fun y => ∫ z, F (ins z y) ∂normal t 1) ν ∧
    ∀ᵐ y ∂ν, Integrable (fun z => F (ins z y)) (normal t 1) := by
  have ha : (fun j : Fin 2 => axis t ((0 : Fin 3).succAbove j)) = fun _ => (0:ℝ) := by
    funext j
    fin_cases j <;> rfl
  have hb : axis t 0 = t := rfl
  have mp := (measurePreserving_piFinSuccAbove (fun i => normal (axis t i) 1) (0 : Fin 3)).symm
  have hF' := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have hpair : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (ins p.1 p.2)) ((normal t 1).prod ν) := by
    change Integrable _ ((normal (axis t 0) 1).prod (law (fun j => axis t ((0 : Fin 3).succAbove j)) 1)) at hF'
    rw [ha, hb] at hF'
    exact hF'
  refine ⟨?_, hpair.integral_prod_right, hpair.prod_left_ae⟩
  rw [fubini 0 hF, ha, hb]

private lemma density (t s z : ℝ) :
    Real.exp ((t^2-s^2)/2) * f t 1 z * (1 - (t-s)*z) ≤ f s 1 z := by
  calc
    _ ≤ Real.exp ((t^2-s^2)/2) * f t 1 z * Real.exp (-((t-s)*z)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (f_pos one_pos z).le)
      linarith [Real.add_one_le_exp (-((t-s)*z))]
    _ = _ := by
      unfold f
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

theorem tilt (t s : ℝ) : Real.exp ((t^2-s^2)/2) * (U t - (t-s)*H t) ≤ U s := by
  let a := Real.exp ((t^2-s^2)/2)
  have ht := finite one_pos (by decide : 3 ≤ 3) (axis t)
  have hs := finite one_pos (by decide : 3 ≤ 3) (axis s)
  have hh := (h_memLp one_pos (by decide : 3 ≤ 3) (axis t) 0).integrable (by norm_num)
  let F (x : V) := a * (1 / nsq x - (t-s)*h x 0)
  have hF : Integrable F (μ t) := (ht.sub (hh.const_mul (t-s))).const_mul a
  have eq : (∫ x, F x ∂μ t) = a * (U t - (t-s)*H t) := by
    unfold F
    rw [integral_const_mul, integral_sub ht (hh.const_mul (t-s)), integral_const_mul]
    rfl
  obtain ⟨e₁,i₁,h₁⟩ := slices hF
  obtain ⟨e₂,i₂,h₂⟩ := slices (t := s) hs
  change a * (U t - (t-s)*H t) ≤ ∫ x, 1 / nsq x ∂μ s
  rw [← eq, e₁, e₂]
  apply integral_mono_ae i₁ i₂
  filter_upwards [h₁,h₂] with y hy hz
  have dt := gaussian_density one_pos t
  have ds := gaussian_density one_pos s
  rw [dt.integral_eq, ds.integral_eq]
  apply integral_mono (dt.integrable_iff.mp hy) (ds.integrable_iff.mp hz)
  intro z
  calc
    _ = 1 / nsq (ins z y) * (a * f t 1 z * (1 - (t-s)*z)) := by
      simp only [F, h, ins, Fin.insertNth_apply_same]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (density t s z) (div_nonneg zero_le_one (nsq_nonneg _))

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Tilt
