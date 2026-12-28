import Mathlib
open Real Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Travel

/-- On the positive state interval F records exactly when each state occurs.
The inverse solves the ODE on the full interval of travel times. -/
structure Clock (f F : ℝ → ℝ) : Prop where
  start : F 1 = 0
  mono : StrictMonoOn F (Ioi 0)
  opened : IsOpen (F '' Ioi 0)
  interval : IsPreconnected (F '' Ioi 0)
  inverse : ∃ x : ℝ → ℝ, x 0 = 1 ∧ ∀ y, 0 < y →
    x (F y) = y ∧ HasDerivAt x (f y) (F y)
  unique : ∀ (x : ℝ → ℝ) (s : Set ℝ), IsOpen s → IsPreconnected s → 0 ∈ s →
    x 0 = 1 → (∀ t ∈ s, 0 < x t ∧ HasDerivAt x (f (x t)) t) →
    ∀ t ∈ s, F (x t) = t

lemma clock {f F : ℝ → ℝ} (h : F 1 = 0) (p : ∀ y, 0 < y → 0 < f y)
    (c : ∀ y, 0 < y → ContinuousAt f y)
    (d : ∀ y, 0 < y → HasDerivAt F (f y)⁻¹ y) : Clock f F := by
  have ct : ContinuousOn F (Ioi 0) := fun y hy => (d y hy).continuousAt.continuousWithinAt
  have m : StrictMonoOn F (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0) ct
    (fun y hy => by rw [(d y (interior_subset hy)).deriv]; exact inv_pos.mpr (p y (interior_subset hy)))
  have l := m.injOn.leftInvOn_invFunOn
  have e (y : ℝ) (hy : 0 < y) : HasStrictDerivAt F (f y)⁻¹ y :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun t => (f t)⁻¹)
        (eventually_mem_set.mpr (Ioi_mem_nhds hy) |>.mono d)
        ((c y hy).inv₀ (p y hy).ne')
  refine ⟨h,m,?_,isPreconnected_Ioi.image F ct,⟨Function.invFunOn F (Ioi 0),?_,?_⟩,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← (e y hy).map_nhds_eq (inv_ne_zero (p y hy).ne')]
    exact image_mem_map (Ioi_mem_nhds hy)
  · simpa only [h] using l (show (1:ℝ) ∈ Ioi 0 by simp)
  · intro y hy
    refine ⟨l hy,?_⟩
    have li : ∀ᶠ z in 𝓝 y, Function.invFunOn F (Ioi 0) (F z) = z :=
      (eventually_mem_set.mpr (Ioi_mem_nhds hy)).mono (fun _ hz => l hz)
    simpa using ((e y hy).to_local_left_inverse (inv_ne_zero (p y hy).ne') li).hasDerivAt
  · intro x s op conn init x0 dx
    have chain (t) (ht : t ∈ s) : HasDerivAt (fun u => F (x u) - u) 0 t := by
      simpa [(p _ (dx t ht).1).ne', Function.comp_def] using!
        ((d _ (dx t ht).1).comp t (dx t ht).2).sub (hasDerivAt_id' t)
    intro t ht
    have e := op.is_const_of_deriv_eq_zero conn
      (fun z hz => (chain z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (chain z hz).deriv) ht init
    simpa [x0,h,sub_eq_zero] using e


/-- The travel times from 1 to arbitrarily large states converge to T. -/
def Last (f : ℝ → ℝ) (T : ℝ) : Prop := ∃ F, Clock f F ∧ Tendsto F atTop (𝓝 T)

def Arrival (f : ℝ → ℝ) (a t : ℝ) : Prop := ∃ F, Clock f F ∧ F a = t

theorem times_between_places :
    Arrival (fun x => x^2) 2 (1/2) ∧ Arrival (fun x => 1/x) 2 (3/2) ∧
    Last (fun x => 2*x^3) (1/4) ∧ Arrival sqrt 4 2 := by
  refine ⟨⟨fun y => 1-y⁻¹,clock (by norm_num) (by intros; positivity)
    (by intros; fun_prop) ?_,by norm_num⟩,
    ⟨fun y => (y^2-1)/2,clock (by norm_num) (by intros; positivity)
    (fun y hy => continuousAt_const.div continuousAt_id hy.ne') ?_,by norm_num⟩,
    ⟨fun y => 1/4-(y^2)⁻¹/4,clock (by norm_num) (by intros; positivity)
    (by intros; fun_prop) ?_,?_⟩,
    ⟨fun y => 2*√y-2,clock (by norm_num) (by intros; positivity)
    (by intros; fun_prop) ?_,by norm_num⟩⟩
  · intro y hy
    convert! (((hasDerivAt_id' y).inv hy.ne').const_sub 1) using 1
    ring
  · intro y hy
    convert! ((((hasDerivAt_id' y).pow 2).sub_const 1).div_const 2) using 1
    simp
  · intro y hy
    convert! (((((hasDerivAt_id' y).pow 2).inv (pow_ne_zero 2 hy.ne')).div_const 4).const_sub (1/4)) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · simpa using (tendsto_const_nhds (x := (1:ℝ)/4)).sub
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.div_const 4)
  · intro y hy
    convert! (((hasDerivAt_sqrt hy.ne').const_mul 2).sub_const 2) using 1
    field_simp



def Endless (f : ℝ → ℝ) : Prop :=
  (∃ F, Clock f F ∧ Tendsto F atTop atTop) ∧ ¬ ∃ T, Last f T

lemma endless {f F : ℝ → ℝ} (h : Clock f F) (l : Tendsto F atTop atTop) : Endless f := by
  refine ⟨⟨F,h,l⟩,?_⟩
  rintro ⟨T,G,g,t⟩
  obtain ⟨x,ini,dx⟩ := h.inverse
  have eq := g.unique x _ h.opened h.interval ⟨1,by simp,h.start⟩ ini (by
    rintro _ ⟨y,hy,rfl⟩
    rw [(dx y hy).1]
    exact ⟨hy,(dx y hy).2⟩)
  have eg : F =ᶠ[atTop] G := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    simpa only [(dx y hy).1] using (eq _ ⟨y,hy,rfl⟩).symm
  obtain ⟨_,u,v⟩ := ((l.congr' eg).eventually_gt_atTop (T+1) |>.and
    (t.eventually (gt_mem_nhds (show T < T+1 by linarith)))).exists
  exact u.not_ge v.le

theorem which_have_a_last_day :
    Endless (fun x => 1000*x) ∧ Last (fun x => x*√x) 2 ∧ Endless (fun x => x+1) ∧
    Last (fun x => (2:ℝ)^x) (1/(2*log 2)) ∧ Endless (fun x => x^2/(1+x)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨endless (F := fun y => log y / 1000)
    (clock (by simp) (by intros; positivity) (by intros; fun_prop) ?_) ?_,
    ⟨fun y => 2-2/√y,clock (by simp) (by intros; positivity) (by intros; fun_prop) ?_,?_⟩,
    endless (F := fun y => log (y+1)-log 2)
    (clock (by norm_num) (by intros; positivity) (by intros; fun_prop) ?_) ?_,
    ⟨fun y => 1/(2*log 2)-((2:ℝ)^y)⁻¹/log 2,clock (by norm_num [div_eq_mul_inv]; ring)
      (by intros; positivity) (by intros; fun_prop) ?_,?_⟩,
    endless (F := fun y => log y + (1-y⁻¹))
    (clock (by simp) (by intros; positivity)
      (fun y hy => by exact (continuousAt_id.pow 2).div (continuousAt_const.add continuousAt_id) (show (1:ℝ)+y ≠ 0 by positivity)) ?_) ?_⟩
  · intro y hy
    convert! (hasDerivAt_log hy.ne').div_const 1000 using 1
    field_simp
  · exact tendsto_log_atTop.atTop_div_const (by norm_num)
  · intro y hy
    convert! ((hasDerivAt_const y (2:ℝ)).div (hasDerivAt_sqrt hy.ne') (sqrt_pos.mpr hy).ne').const_sub 2 using 1
    field_simp
    nlinarith [sq_sqrt hy.le]
  · simpa using (tendsto_const_nhds (x := (2:ℝ))).sub
      (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop tendsto_sqrt_atTop)
  · intro y hy
    simpa using! (((hasDerivAt_id' y).add_const 1).log
      (show y+1 ≠ 0 by positivity)).sub_const (log 2)
  · simp only [sub_eq_add_neg]
    exact (tendsto_log_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1:ℝ))))).atTop_add
      tendsto_const_nhds
  · intro y hy
    have d := (hasDerivAt_id' y).const_rpow (a := (2:ℝ)) (by norm_num)
    convert! ((d.inv (by positivity)).div_const (log 2)).const_sub (1/(2*log 2)) using 1
    field_simp
  · simpa using (tendsto_const_nhds (x := 1/(2*log 2))).sub
      ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).inv_tendsto_atTop.div_const (log 2))
  · intro y hy
    convert! (hasDerivAt_log hy.ne').add (((hasDerivAt_id' y).inv hy.ne').const_sub 1) using 1
    field_simp
    ring
  · exact tendsto_log_atTop.atTop_add ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_id.inv_tendsto_atTop)

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday2.Travel
