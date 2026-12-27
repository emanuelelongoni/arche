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
    exact cc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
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
          ((show Continuous (fun s => k 0 * g s) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
      rfl

def extend (k : ℝ → K) (x : ℝ) := k (max x 0)

lemma ext_cont {k : ℝ → K} (hk : ContinuousOn k (Ici 0)) : Continuous (extend k) :=
  hk.comp_continuous (by fun_prop : Continuous (fun x : ℝ => max x 0)) (fun x => show 0 ≤ max x (0:ℝ) from le_max_right _ _)

lemma agrees (k g : ℝ → K) (t : ℝ) (ht : 0 ≤ t) : conv (extend k) (extend g) t = conv k g t := by
  unfold conv
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  simp [extend,max_eq_left hs.1,max_eq_left (sub_nonneg.mpr hs.2)]

lemma deriv_conv {k d g : ℝ → K} (hg : ContinuousOn g (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (dk : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt k (d x) (Ici 0) x)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (conv k g) (conv d g t + k 0 * g t) (Ici 0) t := by
  have ck := ext_cont (show ContinuousOn k (Ici 0) from fun x hx => (dk x hx).continuousWithinAt)
  have cd := ext_cont hd
  have cg := ext_cont hg
  have ce : Continuous (conv (extend d) (extend g)) := by
    unfold conv
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u s => extend d (u-s)*extend g s) (by unfold Function.uncurry; fun_prop) continuous_id
  have de (x : ℝ) (hx : 0 < x) : HasDerivAt (extend k) (extend d x) x := by
    rw [show extend d x = d x by simp [extend,max_eq_left hx.le]]
    apply ((dk x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds hx] with y hy
    exact congrArg k (max_eq_left hy)
  have e (s : ℝ) (hs : 0 ≤ s) :
      conv k g s = (∫ u in (0:ℝ)..s, conv (extend d) (extend g) u) +
        k 0 * (∫ u in (0:ℝ)..s, extend g u) := by
    rw [primitive ck cd cg de s hs,agrees _ _ s hs,show extend k 0 = k 0 by simp [extend], sub_add_cancel]
  have deriv := (intervalIntegral.integral_hasDerivAt_right (ce.intervalIntegrable 0 t)
    (ce.stronglyMeasurableAtFilter _ _) ce.continuousAt).add
    ((intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).const_mul (k 0))
  rw [agrees _ _ t ht,show extend g t = g t by simp [extend,max_eq_left ht]] at deriv
  exact deriv.hasDerivWithinAt.congr (fun y hy => e y hy) (e t ht)

theorem certificate (c : ℝ) (k k' g : ℝ → K)
    (hg : ContinuousOn g (Ici 0))
    (dk : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt k (k' t) (Ici 0) t)
    (ddk : ∀ t ∈ Ici (0:ℝ),
      HasDerivWithinAt k' (-(2*(c:K)*k' t) - k t) (Ici 0) t)
    (h0 : k 0 = 0) (h1 : k' 0 = 1) :
    conv k g 0 = 0 ∧ conv k' g 0 = 0 ∧
    ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (conv k g) (conv k' g t) (Ici 0) t ∧
      HasDerivWithinAt (conv k' g) (g t - 2*(c:K)*conv k' g t - conv k g t) (Ici 0) t := by
  have ck : ContinuousOn k (Ici 0) := fun x hx => (dk x hx).continuousWithinAt
  have cd : ContinuousOn k' (Ici 0) := fun x hx => (ddk x hx).continuousWithinAt
  let d := fun t => -(2*(c:K)*k' t) - k t
  have ce : ContinuousOn d (Ici 0) := by unfold d; fun_prop
  refine ⟨by simp [conv],by simp [conv],fun t ht => ⟨?_,?_⟩⟩
  · simpa [h0] using deriv_conv hg cd dk t ht
  have H := deriv_conv hg ce ddk t ht
  suffices conv d g t + k' 0 * g t = g t - 2*(c:K)*conv k' g t - conv k g t by rwa [this] at H
  have int {a : ℝ → K} (ha : ContinuousOn a (Ici 0)) :
      IntervalIntegrable (fun s => a (t-s)*g s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (ha.comp (by fun_prop : ContinuousOn (fun s => t-s) (Icc 0 t))
      (fun _ hs => sub_nonneg.mpr hs.2)).mul (hg.mono (fun _ hs => hs.1))
  have i1 : IntervalIntegrable (fun s => -(2*(c:K))*(k' (t-s)*g s)) volume 0 t :=
    (int cd).const_mul _
  have eq (s : ℝ) : d (t-s)*g s = -(2*(c:K))*(k' (t-s)*g s) - k (t-s)*g s := by
    unfold d; ring
  unfold conv
  simp_rw [eq]
  rw [intervalIntegral.integral_sub i1 (int ck),intervalIntegral.integral_const_mul,h1]
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Convolution

