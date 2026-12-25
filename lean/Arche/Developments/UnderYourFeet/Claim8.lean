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
    -- just after `a` the walker is at most `ε` away for a short time, and so these times are good
    (a < b → ∃ u, a < u ∧ (∀ s ∈ Icc a u, ‖f s - f a‖ ≤ ε) ∧ Good f a b M ε u) ∧
    -- after a good time strictly between `a` and `b` all times are still good for a short time: in
    -- the time `h` the walker gets at most `(M + ε) h` farther
    (∀ t, Good f a b M ε t → a < t → t < b →
      ∃ δ > 0, ∀ h ∈ Icc 0 δ, ‖f (t + h) - f t‖ ≤ (M + ε) * h ∧ Good f a b M ε (t + h)) ∧
    -- there is a least upper bound of the good times; it is larger than `a` if `a < b`, it is good,
    -- and it is `b`
    (∃ t, IsLUB {t | Good f a b M ε t} t ∧ (a < b → a < t) ∧ Good f a b M ε t ∧ t = b) ∧
    -- so the bound holds at the end
    ‖f b - f a‖ ≤ (M + ε) * (b - a) + ε := by
  have start : Good f a b M ε a := by
    refine ⟨left_mem_Icc.2 ab, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]
    simpa using hε.le
  -- just after `a`: the continuity at `a` and the head start
  have early : a < b → ∃ u, a < u ∧ (∀ s ∈ Icc a u, ‖f s - f a‖ ≤ ε) ∧ Good f a b M ε u := by
    intro l
    obtain ⟨w, hw⟩ := nonempty_Ioo.2 l
    have mp : 0 ≤ M := (norm_nonneg _).trans (hv w hw)
    have ct : Tendsto f (𝓝[≥] a) (𝓝 (f a)) :=
      (hc a (left_mem_Icc.2 ab)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (Icc_mem_nhdsGE l)))
    obtain ⟨u, au, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (inter_mem (Icc_mem_nhdsGE l) (ct.eventually (Metric.ball_mem_nhds _ hε)))
    have near : ∀ s ∈ Icc a u, ‖f s - f a‖ ≤ ε := fun s hs => by
      have h : dist (f s) (f a) < ε := (hu hs).2
      rw [dist_eq_norm] at h
      exact h.le
    refine ⟨u, au, near, (hu (right_mem_Icc.2 (le_of_lt au))).1, fun s hs => ?_⟩
    have : 0 ≤ (M + ε) * (s - a) := mul_nonneg (by linarith) (sub_nonneg.2 hs.1)
    linarith [near s hs]
  -- later: the velocity at `t`, with an error of at most `ε` times the time
  have further : ∀ t, Good f a b M ε t → a < t → t < b →
      ∃ δ > 0, ∀ h ∈ Icc 0 δ, ‖f (t + h) - f t‖ ≤ (M + ε) * h ∧ Good f a b M ε (t + h) := by
    intro t ht at' tb
    have near : ∀ᶠ y in 𝓝[≥] t, ‖f y - f t‖ ≤ (M + ε) * (y - t) := by
      have small := (hasDerivAt_iff_isLittleO.1 (hd t ⟨at', tb⟩)).def hε
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds small] with y hy h
      have pos : 0 ≤ y - t := sub_nonneg.2 hy
      rw [Real.norm_eq_abs, abs_of_nonneg pos] at h
      have step : ‖(y - t) • v t‖ ≤ (y - t) * M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos]
        exact mul_le_mul_of_nonneg_left (hv t ⟨at', tb⟩) pos
      have tri := norm_add_le (f y - f t - (y - t) • v t) ((y - t) • v t)
      rw [sub_add_cancel] at tri
      linarith
    obtain ⟨u, tu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (inter_mem (Icc_mem_nhdsGE tb) near)
    have far : ∀ s ∈ Icc t u, ‖f s - f t‖ ≤ (M + ε) * (s - t) := fun s hs => (hu hs).2
    refine ⟨u - t, sub_pos.2 tu, fun h hh => ?_⟩
    have mem : t + h ∈ Icc t u := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    refine ⟨by simpa using far _ mem, ⟨at'.le.trans mem.1, (hu mem).1.2⟩, fun s hs => ?_⟩
    rcases le_total s t with l | l
    · exact ht.2 s ⟨hs.1, l⟩
    · have old := ht.2 t (right_mem_Icc.2 at'.le)
      have new := far s ⟨l, hs.2.trans mem.2⟩
      have tri := norm_add_le (f s - f t) (f t - f a)
      rw [sub_add_sub_cancel] at tri
      linarith
  have top : ∃ t, IsLUB {t | Good f a b M ε t} t ∧ (a < b → a < t) ∧ Good f a b M ε t ∧ t = b := by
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
    have later : a < b → a < t := fun l => by
      obtain ⟨u, au, -, hu⟩ := early l
      exact au.trans_le (lub.1 hu)
    refine ⟨t, lub, later, good, tb.eq_or_lt.resolve_right fun l => ?_⟩
    obtain ⟨δ, pos, H⟩ := further t good (later (at'.trans_lt l)) l
    linarith [lub.1 (H δ (right_mem_Icc.2 (le_of_lt pos))).2]
  refine ⟨start, early, further, top, ?_⟩
  obtain ⟨t, -, -, good, rfl⟩ := top
  exact good.2 t (right_mem_Icc.2 ab)

end Arche.Developments.UnderYourFeet.Claim8
