import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.LHopital
variable {a b : ℝ} {f g d e : ℝ → ℝ}

private lemma extend (hf : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (h : Tendsto f (𝓝[>] a) (𝓝 0)) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContinuousOn (Function.update f a 0) (Icc a x) ∧
    ∀ t ∈ Ioo a x, HasDerivAt (Function.update f a 0) (d t) t := by
  constructor
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | hat
    · exact continuousWithinAt_update_same.mpr (h.mono_left (nhdsWithin_mono _ fun y hy =>
        lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)))
    exact (continuousWithinAt_update_of_ne hat.ne').mpr
      (hf t ⟨hat,ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    apply (hf t ⟨ht.1,ht.2.trans hx.2⟩).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with y hy
    exact Function.update_of_ne (ne_of_gt hy) _ _

/-- ana.deriv.lhopital.proof -/
theorem quotient (hab : a < b) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (e t) t) (hne : ∀ t ∈ Ioo a b, e t ≠ 0)
    (lf : Tendsto f (𝓝[>] a) (𝓝 0)) (lg : Tendsto g (𝓝[>] a) (𝓝 0))
    {L : ℝ} (hl : Tendsto (fun t => d t / e t) (𝓝[>] a) (𝓝 L)) :
    (∀ x ∈ Ioo a b, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 L) := by
  have step (x : ℝ) (hx : x ∈ Ioo a b) :
      g x ≠ 0 ∧ ∃ t ∈ Ioo a x, f x / g x = d t / e t := by
    obtain ⟨cf,df⟩ := extend hf lf hx
    obtain ⟨cg,dg⟩ := extend hg lg hx
    obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope _ _ hx.1 cg dg
    simp [Function.update_of_ne hx.1.ne'] at ey
    have nz : g x ≠ 0 := by
      intro h
      exact hne y ⟨hy.1,hy.2.trans hx.2⟩ (by simp [ey,h])
    obtain ⟨t,ht,et⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hx.1 cf df _ _ cg dg
    simp [Function.update_of_ne hx.1.ne'] at et
    exact ⟨nz,t,ht,(div_eq_div_iff nz (hne t ⟨ht.1,ht.2.trans hx.2⟩)).mpr
      (by linarith)⟩
  refine ⟨fun x hx => (step x hx).1, Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
  refine ⟨min δ (b-a), lt_min hδ (sub_pos.mpr hab), ?_⟩
  intro x hx hdist
  change a < x at hx
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx), lt_min_iff] at hdist
  obtain ⟨t,ht,eq⟩ := (step x ⟨hx,by linarith [hdist.2]⟩).2
  rw [eq]
  apply H ht.1
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
  linarith [ht.2,hdist.1]

