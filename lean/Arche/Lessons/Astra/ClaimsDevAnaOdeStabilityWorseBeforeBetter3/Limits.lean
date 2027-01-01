import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Limits
noncomputable section

open Set Filter Topology Real Shared

/-- Compactify a real solution without assuming a bound on its range. -/
theorem angle_deriv {b x : ℝ → ℝ} (hx : Scalar b x) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
    HasDerivWithinAt (fun s => arctan (x s)) (angle b t (arctan (x t))) (Ici 0) t := by
  convert (hx t ht).arctan using 1
  unfold angle rhs
  rw [sin_arctan, cos_arctan]
  have hp : 0 < 1 + x t ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have hw : 0 < √(1 + x t ^ 2) := Real.sqrt_pos.mpr hp
  field_simp
  rw [hs]

/-- At a level with negative velocity on a tail, a return from below is impossible. -/
private theorem fence {u v : ℝ → ℝ} (hu : ∀ t ∈ Ici (0:ℝ),
    HasDerivWithinAt u (v t) (Ici 0) t) (c : ℝ)
    (hv : ∀ᶠ t in atTop, u t = c → v t < 0) :
    (∀ᶠ t in atTop, u t ≤ c) ∨ (∀ᶠ t in atTop, c ≤ u t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hv.and (eventually_ge_atTop 0))
  by_cases h : ∃ t ≥ T, u t ≤ c
  · obtain ⟨a, ha, hac⟩ := h
    left
    filter_upwards [eventually_ge_atTop a] with b hb
    have h0 := (hT a ha).2
    exact image_le_of_deriv_right_lt_deriv_boundary (f := u) (f' := v) (a := a) (b := b)
      (fun t ht => (hu t (h0.trans ht.1)).continuousWithinAt.mono
        (fun _ hw => h0.trans hw.1))
      (fun t ht => (hu t (h0.trans ht.1)).mono (Ici_subset_Ici.mpr (h0.trans ht.1)))
      hac (fun t => hasDerivAt_const t c) (fun t ht => (hT t (ha.trans ht.1)).1)
      (right_mem_Icc.mpr hb)
  · right
    filter_upwards [eventually_ge_atTop T] with t ht
    exact le_of_not_ge fun htc => h ⟨t, ht, htc⟩

private theorem root {z : ℝ} (hz : sin z ^ 2 - sin z * cos z = 0) :
    cos z ≠ 0 ∧ (tan z = 0 ∨ tan z = 1) := by
  have hn : cos z ≠ 0 := by
    intro he
    rw [he] at hz
    have h := sin_sq_add_cos_sq z
    rw [he] at h
    linarith
  refine ⟨hn, ?_⟩
  rw [tan_eq_sin_div_cos]
  rcases mul_eq_zero.mp (show sin z * (sin z - cos z) = 0 by linarith) with h | h
  · exact Or.inl (by rw [h, zero_div])
  · exact Or.inr ((div_eq_one_iff_eq hn).2 (sub_eq_zero.mp h))

private theorem equilibrium {u v : ℝ → ℝ} {a d : ℝ} (hu : ∀ t ∈ Ici (0:ℝ),
    HasDerivWithinAt u (v t) (Ici 0) t) (lu : Tendsto u atTop (𝓝 a))
    (lv : Tendsto v atTop (𝓝 d)) : d = 0 := by
  have hex : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ (0 ≤ t → v s = u (t + 1) - u t) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope u v (show t < t + 1 by linarith)
        (fun r hr => (hu r (ht.trans hr.1)).continuousWithinAt.mono
          (fun _ hw => ht.trans hw.1))
        (fun r hr => (hu r (ht.trans hr.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hr.1)))
      exact ⟨s, hs.1.le, fun _ => by simpa using he⟩
    · exact ⟨t, le_rfl, fun hn => (ht hn).elim⟩
  choose s hs he using hex
  have ls : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  have lh := (lu.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub lu
  rw [sub_self] at lh
  exact tendsto_nhds_unique (lv.comp ls) (lh.congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht using (he t ht).symm))

theorem separate (b x y : ℝ → ℝ) (hx : Scalar b x) (hy : Scalar b y)
    (lt : ∀ t ∈ Ici (0:ℝ), x t < y t) (lx : Tendsto x atTop (𝓝 1))
    (ly : Tendsto y atTop (𝓝 1)) : False := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((lx.add ly).eventually
    (lt_mem_nhds (show (1:ℝ) < 1 + 1 by norm_num))).and (eventually_ge_atTop 0))
  have hs : Ici T ⊆ Ici (0:ℝ) := Ici_subset_Ici.mpr (hT T le_rfl).2
  have hd : ∀ t ∈ Ici T, HasDerivWithinAt (fun s => y s - x s)
      (rhs b t (y t) - rhs b t (x t)) (Ici T) t :=
    fun t ht => ((hy t (hs ht)).sub (hx t (hs ht))).mono hs
  have hm : MonotoneOn (fun s => y s - x s) (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h : 1 < x t + y t := (hT t (interior_subset ht)).1
    unfold rhs
    nlinarith [mul_pos (sub_pos.mpr (lt t (hs (interior_subset ht)))) (sub_pos.mpr h)]
  have l := ly.sub lx
  rw [sub_self] at l
  exact (sub_pos.mpr (lt T (hs (mem_Ici.mpr le_rfl)))).not_ge (ge_of_tendsto l (by
    filter_upwards [eventually_ge_atTop T] with t ht using hm (mem_Ici.mpr le_rfl) ht ht))

/-- If the lower and upper limiting angles differ, every intermediate level
would have to be a zero of the limiting vector field. -/
private theorem converges {b u : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt u (angle b t (u t)) (Ici 0) t)
    (bounds : ∀ t, -(π / 2) < u t ∧ u t < π / 2) :
    Tendsto u atTop (𝓝 (liminf u atTop)) := by
  have high := isBoundedUnder_of_eventually_le
    (f := atTop) (u := u) (Eventually.of_forall fun t => (bounds t).2.le)
  have low := isBoundedUnder_of_eventually_ge
    (f := atTop) (u := u) (Eventually.of_forall fun t => (bounds t).1.le)
  have hlo := le_liminf_of_le high.isCoboundedUnder_ge
    (Eventually.of_forall fun t => (bounds t).1.le)
  have hhi := limsup_le_of_le low.isCoboundedUnder_le
    (Eventually.of_forall fun t => (bounds t).2.le)
  apply tendsto_of_le_liminf_of_limsup_le le_rfl _ high low
  by_contra! h
  have mid : ∀ c, liminf u atTop < c → c < limsup u atTop → c = 0 ∨ c = π / 4 := by
    intro c hc hd
    have notup : ¬ ∀ᶠ t in atTop, u t ≤ c :=
      fun he => hd.not_ge (limsup_le_of_le low.isCoboundedUnder_le he)
    have notdown : ¬ ∀ᶠ t in atTop, c ≤ u t :=
      fun he => hc.not_ge (le_liminf_of_le high.isCoboundedUnder_ge he)
    have hl : Tendsto (fun t => angle b t c) atTop (𝓝 (sin c ^ 2 - sin c * cos c)) := by
      simpa [angle] using
        (tendsto_const_nhds (x := sin c ^ 2 - sin c * cos c)).add
          (hb.mul (tendsto_const_nhds (x := cos c ^ 2)))
    rcases lt_trichotomy (sin c ^ 2 - sin c * cos c) 0 with neg | eq | pos
    · have hneg := fence (v := fun t => angle b t (u t)) hu c (by
        filter_upwards [hl.eventually (gt_mem_nhds neg)] with t ht he
        rw [he]
        exact ht)
      exact (notdown (hneg.resolve_left notup)).elim
    · have he := arctan_tan (hlo.trans_lt hc) (hd.trans_le hhi)
      rcases (root eq).2 with hz | hz
      · exact Or.inl (by rw [← he, hz, arctan_zero])
      · exact Or.inr (by rw [← he, hz, arctan_one])
    · have hpos := fence (u := fun t => -u t) (v := fun t => -angle b t (u t))
        (fun t ht => (hu t ht).neg) (-c) (by
          filter_upwards [hl.eventually (lt_mem_nhds pos)] with t ht he
          rw [neg_inj.mp he]
          exact neg_neg_of_pos ht)
      simp only [neg_le_neg_iff] at hpos
      exact (notup (hpos.resolve_left notdown)).elim
  obtain ⟨d, hd, hd'⟩ := exists_between h
  obtain ⟨c, hc, hc'⟩ := exists_between hd
  obtain ⟨e, he, he'⟩ := exists_between hd'
  rcases mid c hc (hc'.trans hd') with h₁ | h₁ <;>
    rcases mid d hd hd' with h₂ | h₂ <;>
    rcases mid e (hd.trans he) he' with h₃ | h₃ <;> linarith

theorem limits (b x : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hx : Scalar b x) :
    Tendsto x atTop (𝓝 0) ∨ Tendsto x atTop (𝓝 1) := by
  let u := fun t => arctan (x t)
  let a := liminf u atTop
  have lu : Tendsto u atTop (𝓝 a) := converges hb (angle_deriv hx)
    (fun t => ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩)
  have lv : Tendsto (fun t => angle b t (u t)) atTop (𝓝 (sin a ^ 2 - sin a * cos a)) := by
    have ls := (Real.continuous_sin.tendsto a).comp lu
    have lc := (Real.continuous_cos.tendsto a).comp lu
    simpa [angle, Function.comp_def] using ((ls.pow 2).sub (ls.mul lc)).add (hb.mul (lc.pow 2))
  obtain ⟨hn, hr⟩ := root (equilibrium (angle_deriv hx) lu lv)
  have lx : Tendsto x atTop (𝓝 (tan a)) := by
    simpa [Function.comp_def, u] using (continuousAt_tan.mpr hn).tendsto.comp lu
  rcases hr with h | h
  · exact Or.inl (h ▸ lx)
  · exact Or.inr (h ▸ lx)

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Limits
