import Mathlib

open Set MeasureTheory Filter Real Polynomial
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Enough

def Stream (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ∃ M : ℝ, ∀ t > 0, ‖f t‖ ≤ M

noncomputable def price (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), exp (-p*t) * f t

private theorem weighted {p : ℝ} (hp : 0 < p) {f} (hf : Stream f) :
    IntegrableOn (fun t => exp (-p*t) * f t) (Ioi 0) := by
  obtain ⟨hc, M, hM⟩ := hf
  exact Integrable.mul_bdd (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0)
    (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hM t ht)

private theorem moments {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    {x : ℝ → ℝ} (hx : Continuous x) (hm : MapsTo x (Ioi 0) (Icc 0 1))
    (hz : ∀ n : ℕ, (∫ t in Ioi 0, w t * x t ^ n) = 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun t => w t * g (x t)) (Ioi 0) ∧
    (∫ t in Ioi 0, w t * g (x t)) = 0 := by
  have hi (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
      IntegrableOn (fun t => w t * u (x t)) (Ioi 0) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    exact Integrable.mul_bdd hw ((hu.comp hx.continuousOn hm).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hM _ (hm ht))
  have hp (p : ℝ[X]) : (∫ t in Ioi 0, w t * p.eval (x t)) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      simp only [eval_add, mul_add]
      rw [integral_add (hi _ p.continuous.continuousOn) (hi _ q.continuous.continuousOn), a,b,add_zero]
    | monomial n c =>
      simp only [eval_monomial, mul_left_comm (w _) c]
      rw [integral_const_mul, hz, mul_zero]
  refine ⟨hi g hg, ?_⟩
  set A := ∫ t in Ioi 0, w t * g (x t)
  suffices ‖A‖ ≤ 0 by exact norm_le_zero_iff.mp this
  have bound (e : ℝ) (he : 0 < e) : ‖A‖ ≤ (∫ t in Ioi 0, ‖w t‖) * e := by
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ g hg e he
    have hb := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
      (fun t => w t * p.eval (x t) - w t * g (x t))
    rw [integral_sub (hi _ p.continuous.continuousOn) (hi g hg), hp, zero_sub, norm_neg] at hb
    refine hb.trans ?_
    rw [← integral_mul_const]
    refine integral_mono_ae ((hi _ p.continuous.continuousOn).sub (hi g hg)).norm
      (hw.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hp' _ (hm ht)).le (norm_nonneg _)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun e : ℝ => (∫ t in Ioi 0, ‖w t‖) * e) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_const_nhds (x := ∫ t in Ioi 0, ‖w t‖) |>.mul
        (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)) : Tendsto id _ _))
    ((self_mem_nhdsWithin).mono fun e he => bound e he)

#check Measure.eqOn_of_ae_eq
#check Submodule.exists_mem_ne_zero_of_ne_bot
#check Polynomial.finset_sum_coeff
#check Polynomial.finsetSum_coeff
#check Set.infinite_Ioi

