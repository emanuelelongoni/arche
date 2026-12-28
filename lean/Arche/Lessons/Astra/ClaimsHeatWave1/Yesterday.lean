import Mathlib

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Yesterday
open MeasureTheory Set Filter Topology Real
noncomputable section

abbrev I := uIcc (0:ℝ) 1

-- Time is the first variable. The fields record the partial derivatives
-- needed on the open time interval, including the common mixed derivative.
structure Rod (u : ℝ → ℝ → ℝ) (T : ℝ) where
  dx : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  mix : ℝ → ℝ → ℝ
  co : ContinuousOn u.uncurry (Icc 0 T ×ˢ I)
  cx : ContinuousOn dx.uncurry (Ioo 0 T ×ˢ I)
  ct : ContinuousOn dt.uncurry (Ioo 0 T ×ˢ I)
  cm : ContinuousOn mix.uncurry (Ioo 0 T ×ˢ I)
  ends : ∀ t ∈ Icc 0 T, u t 0 = 0 ∧ u t 1 = 0
  time : ∀ t ∈ Ioo 0 T, ∀ x ∈ I, HasDerivAt (fun s => u s x) (dt t x) t
  space : ∀ t ∈ Ioo 0 T, ∀ x ∈ I, HasDerivWithinAt (u t) (dx t x) I x
  heat : ∀ t ∈ Ioo 0 T, ∀ x ∈ I, HasDerivWithinAt (dx t) (dt t x) I x
  tx : ∀ t ∈ Ioo 0 T, ∀ x ∈ I, HasDerivAt (fun s => dx s x) (mix t x) t
  xt : ∀ t ∈ Ioo 0 T, ∀ x ∈ I, HasDerivWithinAt (dt t) (mix t x) I x

def E (u : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..1, (u t x)^2
variable {u v : ℝ → ℝ → ℝ} {T t : ℝ}

lemma slice {s : Set ℝ} (hu : ContinuousOn u.uncurry (s ×ˢ I)) (ht : t ∈ s) :
    ContinuousOn (u t) I :=
  hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)

lemma meas (hu : ContinuousOn (u t) I) :
    AEStronglyMeasurable (u t) (volume.restrict (uIoc (0:ℝ) 1)) :=
  (hu.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc

lemma cont (hu : ContinuousOn u.uncurry (Icc 0 T ×ˢ I)) : ContinuousOn (E u) (Icc 0 T) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => (u p.1 p.2)^2) (Icc 0 T ×ˢ I) := hu.pow 2
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image h.norm
  intro t ht
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => (u t x)^2) (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((slice hu hs).pow 2).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall fun x hx => hM ⟨(s,x),⟨hs,uIoc_subset_uIcc hx⟩,rfl⟩
  · refine Eventually.of_forall fun x hx => ?_
    have hh : ContinuousOn (fun s => u s x) (Icc 0 T) :=
      hu.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,uIoc_subset_uIcc hx⟩)
    exact hh.pow 2 t ht

lemma diff (hu : ContinuousOn u.uncurry (Ioo 0 T ×ˢ I))
    (hv : ContinuousOn v.uncurry (Ioo 0 T ×ˢ I))
    (hd : ∀ s ∈ Ioo 0 T, ∀ x ∈ I, HasDerivAt (fun z => u z x) (v s x) s) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (E u) (2 * ∫ x in (0:ℝ)..1, u t x * v t x) t := by
  obtain ⟨a,ha,hat⟩ := exists_between ht.1
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have sub : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hs := Icc_mem_nhds hat htb
  let F := fun s x => 2*(u s x * v s x)
  have h : ContinuousOn F.uncurry (Ioo 0 T ×ˢ I) := continuousOn_const.mul (hu.mul hv)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image
    (h.norm.mono (prod_mono sub (Subset.refl I)))
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => (u s x)^2) (F' := F) (bound := fun _ => M) hs ?_
    (((slice hu ht).pow 2).intervalIntegrable) (meas (slice h ht)) ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with s h'
    exact (((slice hu (sub h')).pow 2).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun x hx s h' => hM ⟨(s,x),⟨h',uIoc_subset_uIcc hx⟩,rfl⟩
  · refine Eventually.of_forall fun x hx s h' => ?_
    convert (hd s (sub h') x (uIoc_subset_uIcc hx)).pow 2 using 1
    simp [F,mul_assoc]

lemma posE (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ E u t :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

lemma lp (h : ContinuousOn (u t) I) :
    MemLp (u t) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  have hm := meas h
  rw [uIoc_of_le zero_le_one] at hm
  exact (memLp_two_iff_integrable_sq hm).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h.pow 2).intervalIntegrable)

lemma cs (hu : ContinuousOn (u t) I) (hv : ContinuousOn (v t) I) :
    (∫ x in (0:ℝ)..1, u t x * v t x)^2 ≤ E u t * E v t := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioc (0:ℝ) 1))
    (f := u t) (g := v t) Real.HolderConjugate.two_two
    (by simpa using lp hu) (by simpa using lp hv)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] at h
  have ha : |∫ x in (0:ℝ)..1, u t x * v t x| ≤ √(E u t) * √(E v t) := by
    unfold E
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul,Real.norm_eq_abs] using h
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (posE _ _),Real.sq_sqrt (posE _ _)] at hb

variable (r : Rod u T)
lemma d1 (r : Rod u T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (E u) (-2 * E r.dx t) t := by
  have h := diff (r.co.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))) r.ct r.time ht
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (r.space t ht) (r.heat t ht) (slice r.cx ht).intervalIntegrable (slice r.ct ht).intervalIntegrable
  obtain ⟨ha,hb⟩ := r.ends t (Ioo_subset_Icc_self ht)
  rw [ib,ha,hb] at h
  simpa [E,sq] using h

lemma d2 (r : Rod u T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (deriv (E u)) (4 * E r.dt t) t := by
  have he (x : ℝ) (hx : x ∈ I) (hb : ∀ s ∈ Icc 0 T, u s x = 0) : r.dt t x = 0 := by
    have hh : HasDerivAt (fun _ : ℝ => (0:ℝ)) (r.dt t x) t := by
      apply (r.time t ht x hx).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hb s (Ioo_subset_Icc_self hs)).symm
    exact hh.unique (hasDerivAt_const t 0)
  have h := (diff r.cx r.cm r.tx ht).const_mul (-2:ℝ)
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (r.heat t ht) (r.xt t ht) (slice r.ct ht).intervalIntegrable (slice r.cm ht).intervalIntegrable
  rw [ib, he 0 left_mem_uIcc (fun s hs => (r.ends s hs).1),
    he 1 right_mem_uIcc (fun s hs => (r.ends s hs).2)] at h
  have eq : deriv (E u) =ᶠ[𝓝 t] fun s => -2 * E r.dx s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (d1 r hs).deriv
  convert h.congr_of_eventuallyEq eq using 1
  unfold E
  simp only [sq]
  ring

include r in
lemma curvature (ht : t ∈ Ioo 0 T) (ε : ℝ) (hε : 0 < ε) :
    HasDerivAt (deriv (fun s => log (E u s + ε)))
      ((4*E r.dt t*(E u t+ε) - (deriv (E u) t)^2) / (E u t+ε)^2) t ∧
    0 ≤ (4*E r.dt t*(E u t+ε) - (deriv (E u) t)^2) / (E u t+ε)^2 := by
  have d (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (E u) (deriv (E u) s) s :=
    (d1 r hs).differentiableAt.hasDerivAt
  have hn (s : ℝ) : E u s + ε ≠ 0 := (add_pos_of_nonneg_of_pos (posE _ _) hε).ne'
  constructor
  · rw [sq (deriv _ _)]
    apply ((d2 r ht).div ((d t ht).add_const ε) (hn t)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (((d s hs).add_const ε).log (hn s)).deriv
  · apply div_nonneg _ (sq_nonneg _)
    have hd := diff (r.co.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))) r.ct r.time ht
    rw [hd.deriv]
    have h := cs (slice r.co (Ioo_subset_Icc_self ht)) (slice r.ct ht)
    linarith [mul_nonneg (posE r.dt t) hε.le]

include r in
lemma convex (ε : ℝ) (hε : 0 < ε) : ConvexOn ℝ (Icc 0 T) (fun s => log (E u s + ε)) := by
  have hn (s : ℝ) : E u s + ε ≠ 0 := (add_pos_of_nonneg_of_pos (posE _ _) hε).ne'
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (((cont r.co).add continuousOn_const).log (fun s _ => hn s)) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun s hs => (((d1 r hs).add_const ε).log (hn s)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun s hs => (curvature r hs ε hε).1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    change 0 ≤ deriv (deriv (fun s => log (E u s + ε))) s
    rw [(curvature r hs ε hε).1.deriv]
    exact (curvature r hs ε hε).2

include r in
lemma chord (ht : t ∈ Ioo 0 T) : E u t ≤ E u 0 ^ (1-t/T) * E u T ^ (t/T) := by
  have hT := ht.1.trans ht.2
  have hb := div_pos ht.1 hT
  have ha := sub_pos.mpr ((div_lt_one hT).mpr ht.2)
  have h (ε : ℝ) (hε : 0 < ε) : E u t ≤ (E u 0 + ε) ^ (1-t/T) * (E u T + ε) ^ (t/T) := by
    have hc := (convex r ε hε).2 (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
      ha.le hb.le (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hT.ne'] at hc
    have hp (s : ℝ) := add_pos_of_nonneg_of_pos (posE u s) hε
    have hd := exp_le_exp.mpr hc
    rw [exp_log (hp _), exp_add, mul_comm (1-t/T),mul_comm (t/T),
      ← rpow_def_of_pos (hp 0), ← rpow_def_of_pos (hp T)] at hd
    exact (le_add_of_nonneg_right hε.le).trans hd
  have tend (s : ℝ) : Tendsto (fun ε => E u s + ε) (𝓝[>] (0:ℝ)) (𝓝 (E u s)) := by
    simpa using (tendsto_const_nhds (x := E u s)).add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0))
  exact ge_of_tendsto (((tend 0).rpow_const (.inr ha.le)).mul
    ((tend T).rpow_const (.inr hb.le))) (eventually_mem_nhdsWithin.mono h)

theorem certificate (r : Rod u T) :
    (∀ t ∈ Ioo 0 T, E u t ≤ E u 0 ^ (1-t/T) * E u T ^ (t/T)) ∧
    (∀ s ∈ Ioo 0 T, E u s = 0 → ∀ t ∈ Icc 0 T, E u t = 0) := by
  refine ⟨fun _ ht => chord r ht,?_⟩
  intro s hs hz
  have hT := hs.1.trans hs.2
  have anti : AntitoneOn (E u) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont r.co) ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ h => (d1 r h).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(d1 r ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (posE _ _)
  have he : E u T = 0 := le_antisymm
    ((anti (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hT.le) hs.2.le).trans hz.le) (posE _ _)
  have hzero : EqOn (E u) (fun _ => 0) (Ioo 0 T) := by
    intro t ht
    have h := chord r ht
    rw [he,zero_rpow (div_pos ht.1 hT).ne',mul_zero] at h
    exact le_antisymm h (posE _ _)
  have hh := hzero.of_subset_closure (cont r.co) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])
  exact fun _ ht => hh ht

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Yesterday
