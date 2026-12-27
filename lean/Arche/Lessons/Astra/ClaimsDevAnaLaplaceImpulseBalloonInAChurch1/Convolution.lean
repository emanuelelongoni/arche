import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Convolution
open Set MeasureTheory Filter Topology
noncomputable section
variable {K : Type} [RCLike K]

def conv (k g : ℝ → K) (t : ℝ) := ∫ s in (0:ℝ)..t, k (t-s) * g s

lemma primitive {k d g : ℝ → K} (hk : Continuous k) (hd : Continuous d) (hg : Continuous g)
    (dk : ∀ x : ℝ, 0 < x → HasDerivAt k (d x) x)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, conv d g u) = conv k g t - k 0 * ∫ s in (0:ℝ)..t, g s := by
  let μ := volume.restrict (Icc 0 t)
  let F := fun u s => if s ≤ u then d (u-s) * g s else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have cc : Continuous (fun z : ℝ × ℝ => d (z.1-z.2) * g z.2) := by fun_prop
    apply Integrable.indicator (s := {z : ℝ × ℝ | z.2 ≤ z.1}) _ (measurableSet_le measurable_snd measurable_fst)
    unfold μ
    rw [Measure.prod_restrict]
    exact cc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ u, ∫ s, F u s ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change _ = ∫ s in Icc 0 t, (Iic u).indicator (fun s => d (u-s) * g s) s
      rw [setIntegral_indicator measurableSet_Iic,show Icc 0 t ∩ Iic u = Icc 0 u by
        ext s; simp only [mem_inter_iff,mem_Icc,mem_Iic]; grind, conv,
        intervalIntegral.integral_of_le hu.1,integral_Icc_eq_integral_Ioc]
    _ = ∫ s, ∫ u, F u s ∂μ ∂μ := integral_integral_swap hi
    _ = ∫ s in Icc 0 t, (k (t-s) - k 0) * g s := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      change (∫ u in Icc 0 t, (Ici s).indicator (fun u => d (u-s) * g s) u) = _
      rw [setIntegral_indicator measurableSet_Ici,show Icc 0 t ∩ Ici s = Icc s t by
        ext u; simp only [mem_inter_iff,mem_Icc,mem_Ici]; grind,integral_mul_const,
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_comp_sub_right d,sub_self]
      have h := sub_nonneg.mpr hs.2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hk.continuousOn
        (fun x hx => dk x hx.1) (hd.intervalIntegrable _ _)]
    _ = _ := by
      simp_rw [sub_mul]
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_sub ((show Continuous (fun s => k (t-s)*g s) by fun_prop).intervalIntegrable _ _)
          ((continuous_const.mul hg).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
      rfl

