import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.UnderYourFeet.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.deriv.sign.under-your-feet`, stated in the section
"Without up and down" (creeping).
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time `t` between `a` and `b` is good: up to `t` the walker got at no time `s` farther than
the speed `M + ε` and the head start `ε` allow. -/
def Good (f : ℝ → E) (a b M ε t : ℝ) : Prop :=
  t ∈ Icc a b ∧ ∀ s ∈ Icc a t, ‖f s - f a‖ ≤ (M + ε) * (s - a) + ε

/-- The claim `m8`. The velocity at the time `t` is `v t`; it is asked for only between `a` and
`b`. -/
theorem certificate (f v : ℝ → E) (a b M ε : ℝ) (ab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) (hv : ∀ t ∈ Ioo a b, ‖v t‖ ≤ M) (hε : 0 < ε) :
    -- the beginning is good, because of the head start
    Good f a b M ε a ∧
    -- after a good time before the end there is a later good time
    (∀ t, Good f a b M ε t → t < b → ∃ u, t < u ∧ Good f a b M ε u) ∧
    -- there is a least upper bound of the good times; it is good, and it is `b`
    (∃ t, IsLUB {t | Good f a b M ε t} t ∧ Good f a b M ε t ∧ t = b) ∧
    -- so the bound holds at the end
    ‖f b - f a‖ ≤ (M + ε) * (b - a) + ε := by
  have start : Good f a b M ε a := by
    refine ⟨left_mem_Icc.2 ab, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    simpa using hε.le
  have further : ∀ t, Good f a b M ε t → t < b → ∃ u, t < u ∧ Good f a b M ε u := by
    intro t ht tb
    -- a little later the bound still holds, at every time
    have near : ∀ᶠ y in 𝓝[≥] t, ‖f y - f a‖ ≤ (M + ε) * (y - a) + ε := by
      rcases ht.1.1.eq_or_lt with rfl | at'
      · -- at the beginning: the head start and the continuity
        obtain ⟨w, hw⟩ := nonempty_Ioo.2 tb
        have mp : 0 ≤ M := (norm_nonneg _).trans (hv w hw)
        have ct : Tendsto f (𝓝[≥] a) (𝓝 (f a)) :=
          (hc a (left_mem_Icc.2 ab)).tendsto.mono_left
            (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (Icc_mem_nhdsGE tb)))
        filter_upwards [self_mem_nhdsWithin, ct.eventually (Metric.ball_mem_nhds _ hε)] with y hy h
        rw [dist_eq_norm] at h
        have : 0 ≤ (M + ε) * (y - a) := mul_nonneg (by linarith) (sub_nonneg.2 hy)
        linarith
      · -- later: the velocity at `t`, with an error of at most `ε` times the time
        have small := (hasDerivAt_iff_isLittleO.1 (hd t ⟨at', tb⟩)).def hε
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds small] with y hy h
        have pos : 0 ≤ y - t := sub_nonneg.2 hy
        rw [Real.norm_eq_abs, abs_of_nonneg pos] at h
        have step : ‖(y - t) • v t‖ ≤ (y - t) * M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos]
          exact mul_le_mul_of_nonneg_left (hv t ⟨at', tb⟩) pos
        have old := ht.2 t (right_mem_Icc.2 at'.le)
        have tri := norm_add₃_le (a := f y - f t - (y - t) • v t) (b := (y - t) • v t)
          (c := f t - f a)
        rw [show f y - f t - (y - t) • v t + (y - t) • v t + (f t - f a) = f y - f a by abel] at tri
        linarith
    obtain ⟨u, tu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (inter_mem (Icc_mem_nhdsGE tb) near)
    refine ⟨u, tu, ⟨ht.1.1.trans tu.le, (hu (right_mem_Icc.2 tu.le)).1.2⟩, fun s hs => ?_⟩
    rcases le_total s t with l | l
    · exact ht.2 s ⟨hs.1, l⟩
    · exact (hu ⟨l, hs.2⟩).2
  have top : ∃ t, IsLUB {t | Good f a b M ε t} t ∧ Good f a b M ε t ∧ t = b := by
    have lub := isLUB_csSup (s := {t | Good f a b M ε t}) ⟨a, start⟩ ⟨b, fun _ h => h.1.2⟩
    set t := sSup {t | Good f a b M ε t}
    have at' : a ≤ t := lub.1 start
    have tb : t ≤ b := lub.2 fun _ h => h.1.2
    have before : ∀ s ∈ Ico a t, ‖f s - f a‖ ≤ (M + ε) * (s - a) + ε := by
      intro s hs
      obtain ⟨u, hu, su, -⟩ := lub.exists_between hs.2
      exact hu.2 s ⟨hs.1, su.le⟩
    -- by continuity the bound holds at `t` too
    have good : Good f a b M ε t := by
      refine ⟨⟨at', tb⟩, fun s hs => ?_⟩
      rcases hs.2.lt_or_eq with l | rfl
      · exact before s ⟨hs.1, l⟩
      rcases at'.eq_or_lt with e | l
      · rw [← e]
        exact start.2 a (left_mem_Icc.2 le_rfl)
      have : (𝓝[Ico a t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ico l.ne]; exact right_mem_Icc.2 l.le)
      have ct := (hc t ⟨at', tb⟩).mono (show Ico a t ⊆ Icc a b from
        fun _ h => ⟨h.1, h.2.le.trans tb⟩)
      have rhs : Continuous (fun y : ℝ => (M + ε) * (y - a) + ε) := by fun_prop
      exact le_of_tendsto_of_tendsto (ct.tendsto.sub tendsto_const_nhds).norm
        rhs.continuousWithinAt.tendsto (eventually_mem_nhdsWithin.mono before)
    refine ⟨t, lub, good, tb.eq_or_lt.resolve_right fun l => ?_⟩
    obtain ⟨u, tu, hu⟩ := further t good l
    exact tu.not_ge (lub.1 hu)
  refine ⟨start, further, top, ?_⟩
  obtain ⟨t, -, good, rfl⟩ := top
  exact good.2 t (right_mem_Icc.2 ab)

end Arche.Developments.UnderYourFeet.Claim8
