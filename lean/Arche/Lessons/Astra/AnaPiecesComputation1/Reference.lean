import Mathlib
open Set Filter MeasureTheory
open scoped ContDiff
namespace Arche.Lessons.Astra.AnaPiecesComputation1.Reference
noncomputable section

def T : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}


abbrev I := Icc (0:ℝ) 1

lemma Tcompact : IsCompact T := by
  have hc : IsClosed T := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  apply (show IsCompact (I ×ˢ I) from isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨hx,hy,hs⟩
  dsimp at *
  exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩

def avg (f : ℝ → ℝ) := ∫ u in (0:ℝ)..1, f u

lemma avg_I (f : ℝ → ℝ) : avg f = ∫ u in I, f u := by
  rw [avg, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma avg_cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => avg (f x) := by
  simp_rw [avg_I]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

lemma avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u ∈ I, f u ≤ g u) : avg f ≤ avg g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg]

lemma avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun u => c * f u) = c * avg f :=
  intervalIntegral.integral_const_mul c f

lemma avg_sq {f : ℝ → ℝ} (hf : Continuous f) : avg f ^ 2 ≤ avg (fun t => f t ^ 2) := by
  have h := avg_mono (f := fun t => 2 * avg f * f t - avg f ^ 2)
    (g := fun t => f t ^ 2) (by fun_prop) (by fun_prop)
    (fun t _ => by nlinarith [sq_nonneg (f t - avg f)])
  have h' : avg (fun t => 2 * avg f * f t - avg f ^ 2) = 2 * avg f * avg f - avg f ^ 2 := by
    change (∫ t in (0:ℝ)..1, 2 * avg f * f t - avg f ^ 2) = _
    rw [intervalIntegral.integral_sub (f := fun t => 2 * avg f * f t) (g := fun _ => avg f ^ 2)
      ((show Continuous (fun t => 2 * avg f * f t) by fun_prop).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [avg]
  rw [h'] at h
  linarith

lemma swap {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [SFinite μ] {K : Set X} (hk : IsCompact K)
    {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in K, avg (f x) ∂μ) = avg (fun t => ∫ x in K, f x t ∂μ) := by
  simp_rw [avg_I]
  apply integral_integral_swap (f := f)
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hk.prod isCompact_Icc)

def slice (f : ℝ × ℝ → ℝ) (y : ℝ) := ∫ x in (0:ℝ)..1-y, f (x,y)

lemma slice_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Continuous (slice f) := by
  have e : slice f = fun y => (1-y) * avg (fun x => f ((1-y)*x,y)) := by
    funext y
    simpa only [smul_eq_mul,mul_zero,mul_one,avg,slice] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun x => f (x,y)) (1-y)).symm
  rw [e]
  refine Continuous.mul (f := fun y : ℝ => 1 - y) (by fun_prop) ?_
  apply avg_cont
  unfold Function.uncurry
  fun_prop

lemma slicing {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ z in T, f z) = avg (slice f) := by
  have ht := Tcompact.measurableSet
  have hi : Integrable (T.indicator f) (volume.prod volume) :=
    (integrable_indicator_iff ht).mpr (hf.continuousOn.integrableOn_compact Tcompact)
  rw [← integral_indicator ht, avg_I, ← integral_indicator measurableSet_Icc]
  refine (integral_prod_symm _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ I
  · rw [indicator_of_mem hy, slice, intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    have he : (x,y) ∈ T ↔ x ∈ Icc 0 (1-y) := by
      simp only [T, mem_ofPred_eq, mem_Icc, hy.1,true_and, le_sub_iff_add_le]
    by_cases hx : (x,y) ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt he.mpr hx)]
  · rw [indicator_of_notMem hy]
    have hn (x : ℝ) : (x,y) ∉ T := by
      rintro ⟨hx,hy',hs⟩
      dsimp at *
      exact hy ⟨hy', by linarith⟩
    simp [hn]

/-- Along a horizontal slice, a slope at least 1/2 costs at most a
factor two. The interval may be shorter than the target slice. -/
lemma shifted {g : ℝ → ℝ} (cg : Continuous g) (ng : ∀ x, 0 ≤ g x)
    {a b l d : ℝ} (ha : 1 ≤ 2*a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hd : a*l+b ≤ d) :
    (∫ x in (0:ℝ)..l, g (a*x+b)) ≤ 2 * ∫ x in (0:ℝ)..d, g x := by
  have ha' : 0 ≤ a := by linarith
  have h := intervalIntegral.integral_mono_interval (μ := volume) hb
    (show b ≤ a*l+b from le_add_of_nonneg_left (mul_nonneg ha' hl)) hd
    (Eventually.of_forall ng) (cg.intervalIntegrable _ _)
  have e := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := l) g a b
  rw [mul_zero, zero_add, smul_eq_mul] at e
  rw [← e] at h
  have n := intervalIntegral.integral_nonneg_of_forall (μ := volume) hl (fun x => ng (a*x+b))
  nlinarith [mul_le_mul_of_nonneg_right ha n]

lemma integrate_cap {f : ℝ → ℝ} (cf : Continuous f) {c l : ℝ} (hc : 0 ≤ c)
    (hl : l ∈ I) (h : ∀ x ∈ Icc (0:ℝ) l, f x ≤ c) :
    (∫ x in (0:ℝ)..l, f x) ≤ c := by
  refine (intervalIntegral.integral_mono_on hl.1 (cf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) h).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left hc hl.2

lemma swap_interval {l : ℝ} (hl : 0 ≤ l) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..l, avg (f x)) = avg (fun t => ∫ x in (0:ℝ)..l, f x t) := by
  simp_rw [intervalIntegral.integral_of_le hl, ← integral_Icc_eq_integral_Ioc]
  exact swap isCompact_Icc hf

def mix (a : ℝ) (z : ℝ × ℝ) (r : ℝ) := (a*z.1 + (1-a)*r, a*z.2)

lemma horizontal {f : ℝ × ℝ → ℝ} (cf : Continuous f) (nf : ∀ z, 0 ≤ f z)
    {a y : ℝ} (ha : a ∈ I) (hy : y ∈ I) :
    slice (fun z => avg (fun r => f (mix a z r))) y ≤ 2 * slice f (a*y) := by
  have hl : (1-y) ∈ I := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
  have hd : 0 ≤ 1-a*y := sub_nonneg.mpr ((mul_le_of_le_one_right ha.1 hy.2).trans ha.2)
  have hn : 0 ≤ 2 * slice f (a*y) :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall hd
      (fun x => nf (x, a*y)))
  have cb : Continuous fun p : ℝ × ℝ => f (mix a (p.1,y) p.2) := by
    unfold mix
    fun_prop
  have cg : Continuous fun x => f (x,a*y) := by fun_prop
  by_cases ha' : 1 ≤ 2*a
  · unfold slice
    rw [swap_interval hl.1 (f := fun x r => f (mix a (x,y) r)) cb]
    apply integrate_cap _ hn (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
    · intro r hr
      apply shifted cg (fun x => nf (x,a*y)) ha'
        (mul_nonneg (sub_nonneg.mpr ha.2) hr.1) hl.1
      nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr ha.2)]
    · simp_rw [intervalIntegral.integral_of_le hl.1, ← integral_Icc_eq_integral_Ioc]
      apply continuous_parametric_integral_of_continuous _ isCompact_Icc
      unfold Function.uncurry mix
      fun_prop
  · apply integrate_cap (avg_cont (f := fun x r => f (mix a (x,y) r)) cb) hn hl
    intro x hx
    unfold avg mix
    simp only [add_comm (a*x)]
    apply shifted cg (fun x => nf (x,a*y)) (show 1 ≤ 2*(1-a) by linarith)
      (mul_nonneg ha.1 hx.1) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left hx.2 ha.1]

lemma vertical {f : ℝ × ℝ → ℝ} (cf : Continuous f) (nf : ∀ z, 0 ≤ f z)
    {a : ℝ} (ha : a ∈ I) :
    a * (∫ z in T, avg (fun r => f (mix a z r))) ≤ 2 * ∫ z in T, f z := by
  have cg : Continuous (fun z => avg (fun r => f (mix a z r))) := by
    apply avg_cont
    unfold Function.uncurry mix
    fun_prop
  have ct := slice_cont cf
  rw [slicing cg, slicing cf]
  have h := avg_mono (slice_cont cg)
    (show Continuous fun y => 2 * slice f (a*y) by fun_prop)
    (fun y hy => horizontal cf nf ha hy)
  rw [avg_mul] at h
  apply (mul_le_mul_of_nonneg_left h ha.1).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold avg
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left (slice f), mul_zero,mul_one]
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 ha.2 _
    (ct.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact intervalIntegral.integral_nonneg_of_forall (sub_nonneg.mpr hy.2)
    (fun x => nf (x,y))

def energy (w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (fderiv ℝ w z (1,0))^2 + (fderiv ℝ w z (0,1))^2

lemma energy_cont {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : Continuous (energy w) := by
  have h := hw.continuous_fderiv (by simp)
  unfold energy
  fun_prop

lemma energy_nn (w : ℝ × ℝ → ℝ) (z) : 0 ≤ energy w z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Put ρ = 1-t², so that the weighted Cauchy inequality becomes an
ordinary mean-square inequality on the unit interval. -/
lemma ray {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {z} (hz : z ∈ T)
    {r} (hr : r ∈ I) :
    (w z - w (r,0))^2 ≤ 8 * avg (fun t => t^2 * energy w (mix (t^2) z r)) := by
  let p := fun t : ℝ => mix (t^2) z r
  let v := fun t : ℝ => (2*t*(z.1-r), 2*t*z.2)
  let g := fun t => fderiv ℝ w (p t) (v t)
  have cp : Continuous p := by unfold p mix; fun_prop
  have cg : Continuous g := by
    have h := hw.continuous_fderiv (by simp)
    unfold g v
    fun_prop
  have dp (t : ℝ) : HasDerivAt p (v t) t := by
    have d := (hasDerivAt_id' t).pow 2
    have dx := (d.mul_const z.1).add ((d.const_sub 1).mul_const r)
    have dy := d.mul_const z.2
    convert dx.prodMk dy using 1
    · rfl
    · ext <;> simp [v]; ring
  have dg (t : ℝ) : HasDerivAt (w ∘ p) (g t) t :=
    ((hw.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t (dp t)
  have eq : avg g = w z - w (r,0) := by
    rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dg x)
      (cg.intervalIntegrable _ _)]
    simp [p,mix]
  have ce := energy_cont hw
  rw [← eq, ← avg_mul]
  refine (avg_sq cg).trans (avg_mono (cg.pow 2) (by unfold mix; fun_prop) ?_)
  intro t _
  let u := fderiv ℝ w (p t) (1,0)
  let q := fderiv ℝ w (p t) (0,1)
  have e : g t = 2*t*((z.1-r)*u + z.2*q) := by
    have e' : v t = (2*t*(z.1-r)) • ((1,0) : ℝ × ℝ) +
        (2*t*z.2) • ((0,1) : ℝ × ℝ) := by ext <;> simp [v]
    unfold g
    rw [e', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold u q
    ring
  have hu : (z.1-r)^2 ≤ 1 := by
    have hm : -1 ≤ z.1-r := by linarith [hz.1,hr.2]
    have hp : z.1-r ≤ 1 := by linarith [hz.2.2,hz.2.1,hr.1]
    nlinarith
  have hq : z.2^2 ≤ 1 := by
    have hp : z.2 ≤ 1 := by linarith [hz.1,hz.2.2]
    nlinarith [hz.2.1]
  have h : ((z.1-r)*u + z.2*q)^2 ≤ 2*(u^2 + q^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u),
      mul_le_mul_of_nonneg_right hq (sq_nonneg q),sq_nonneg ((z.1-r)*u - z.2*q)]
  rw [e, mul_pow]
  change _ ≤ 8 * (t^2 * (u^2 + q^2))
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

def density (w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) :=
  t^2 * avg (fun r => energy w (mix (t^2) z r))

lemma density_cont {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    Continuous (Function.uncurry (density w)) := by
  have ce := energy_cont hw
  unfold Function.uncurry density
  refine Continuous.mul (f := fun p : (ℝ × ℝ) × ℝ => p.2^2) (by fun_prop) ?_
  apply avg_cont
  unfold Function.uncurry mix
  fun_prop

set_option maxHeartbeats 800000 in
lemma pointwise {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hz : (∫ r in (0:ℝ)..1, w (r,0)) = 0) {z} (h : z ∈ T) :
    w z ^ 2 ≤ 8 * avg (density w z) := by
  have cw := hw.continuous
  have ce := energy_cont hw
  have cf : Continuous (fun r => w z - w (r,0)) := by fun_prop
  have hm : avg (fun r => w z - w (r,0)) = w z := by
    change (∫ r in (0:ℝ)..1, w z - w (r,0)) = _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun r : ℝ => w (r,0)) by fun_prop).intervalIntegrable _ _), hz,
      intervalIntegral.integral_const]
    simp
  have a := avg_sq cf
  rw [hm] at a
  let f := fun r t : ℝ => t^2 * energy w (mix (t^2) z r)
  have cg : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f mix
    fun_prop
  have b := avg_mono (f := fun r => (w z - w (r,0))^2) (g := fun r => 8 * avg (f r))
    (cf.pow 2) (continuous_const.mul (avg_cont cg))
    (fun r hr => ray hw h hr)
  change avg (fun r => (w z - w (r,0))^2) ≤ avg (fun r => 8 * avg (f r)) at b
  rw [avg_mul, avg_I (fun r => avg (f r)), swap isCompact_Icc cg] at b
  have e : (fun t => ∫ r in I, f r t) = density w z := by
    funext t
    rw [← avg_I]
    exact avg_mul (t^2) (fun r => energy w (mix (t^2) z r))
  rw [e] at b
  exact a.trans b

lemma cont_int {f : (ℝ × ℝ) → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ z in T, f z t) := by
  apply continuous_parametric_integral_of_continuous (f := fun t z => f z t) _ Tcompact
  exact hf.comp (show Continuous (Prod.swap : ℝ × (ℝ × ℝ) → _) from continuous_swap)

set_option maxHeartbeats 800000 in
theorem bound (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hz : (∫ r in (0:ℝ)..1, w (r,0)) = 0) :
    (∫ x in T, w x ^ 2) ≤ 20 * ∫ x in T,
      ((fderiv ℝ w x (1,0))^2 + (fderiv ℝ w x (0,1))^2) := by
  have cd := density_cont hw
  have cg : Continuous (fun z => 8 * avg (density w z)) := continuous_const.mul (avg_cont cd)
  have a := setIntegral_mono_on (μ := volume)
    ((show Continuous (fun z => w z ^ 2) from hw.continuous.pow 2).continuousOn.integrableOn_compact Tcompact)
    (cg.continuousOn.integrableOn_compact Tcompact) Tcompact.measurableSet
    (fun _ h => pointwise hw hz h)
  rw [integral_const_mul, swap Tcompact cd] at a
  have b : avg (fun t => ∫ z in T, density w z t) ≤ 2 * ∫ z in T, energy w z := by
    have cn : Continuous (fun t => ∫ z in T, density w z t) :=
      cont_int (f := density w) cd
    apply integrate_cap cn (mul_nonneg (by norm_num) (integral_nonneg (energy_nn w)))
      (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
    · intro t ht
      unfold density
      rw [integral_const_mul]
      exact vertical (energy_cont hw) (energy_nn w) ⟨sq_nonneg t,by nlinarith [ht.1,ht.2]⟩
  change _ ≤ 20 * ∫ z in T, energy w z
  have hn : 0 ≤ ∫ z in T, energy w z := integral_nonneg (energy_nn w)
  linarith

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Reference
