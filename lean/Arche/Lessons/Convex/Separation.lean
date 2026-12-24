import Mathlib

open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Convex.Separation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Set E} {x p : E}

def Best (C : Set E) (x p : E) := ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖

lemma attain (hc : IsClosed C) (hn : C.Nonempty) (x : E) :
    ∃ p ∈ C, Best C x p := by
  obtain ⟨y, hy⟩ := hn
  have K := (isCompact_closedBall x (dist y x)).inter_right hc
  obtain ⟨p, hp, hm⟩ := K.exists_isMinOn ⟨y, mem_closedBall.mpr le_rfl, hy⟩
    (continuous_id.dist (continuous_const (y := x))).continuousOn
  refine ⟨p, hp.2, fun z hz => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x, dist_comm x z]
  by_cases h : dist z x ≤ dist y x
  · exact hm ⟨mem_closedBall.mpr h, hz⟩
  exact (mem_closedBall.mp hp.1).trans (le_of_not_ge h)

omit [FiniteDimensional ℝ E] in
lemma angle (cv : Convex ℝ C) (hp : p ∈ C) (hm : Best C x p) :
    ∀ y ∈ C, ⟪x-p, y-p⟫ ≤ 0 := by
  intro y hy
  have lim : Tendsto (fun t : ℝ => t * ‖y-p‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖y-p‖ ^ 2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have b : 2 * ⟪x-p, y-p⟫ ≤ 0 * ‖y-p‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have hz := cv hp hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
    rw [show (1-t) • p + t • y = p + t • (y-p) by
      rw [sub_smul, one_smul, smul_sub]; abel] at hz
    have d := pow_le_pow_left₀ (norm_nonneg _) (hm _ hz) 2
    rw [← sub_sub, norm_sub_sq_real (x-p), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le] at d
    apply le_of_mul_le_mul_left _ ht
    nlinarith
  linarith

omit [FiniteDimensional ℝ E] in
lemma pyth (ha : ∀ y ∈ C, ⟪x-p, y-p⟫ ≤ 0) (y : E) (hy : y ∈ C) :
    ‖x-p‖^2 + ‖y-p‖^2 ≤ ‖x-y‖^2 := by
  have h := norm_sub_sq_real (x-p) (y-p)
  rw [sub_sub_sub_cancel_right] at h
  linarith [ha y hy]

/-- geo.convex.nearest-point.proof -/
theorem nearest (hc : IsClosed C) (hn : C.Nonempty) (cv : Convex ℝ C) (x : E) :
    (∃! p, p ∈ C ∧ Best C x p) ∧
    ∀ p ∈ C, Best C x p ↔ ∀ y ∈ C, ⟪x-p, y-p⟫ ≤ 0 := by
  obtain ⟨p,hp,hm⟩ := attain hc hn x
  refine ⟨⟨p, ⟨hp,hm⟩, ?_⟩, fun q hq => ⟨angle cv hq, ?_⟩⟩
  · rintro y ⟨hy,h⟩
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [pyth (angle cv hp hm) y hy, pow_le_pow_left₀ (norm_nonneg _) (h p hp) 2]
  · intro ha y hy
    nlinarith [pyth ha y hy, norm_nonneg (x-y), sq_nonneg ‖y-q‖]

/-- geo.convex.separation.proof (a) -/
theorem strictSep (hc : IsClosed C) (hn : C.Nonempty) (cv : Convex ℝ C) (hx : x ∉ C) :
    ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, ∀ y ∈ C, ⟪u,y⟫ < c ∧ c < ⟪u,x⟫ := by
  obtain ⟨p,hp,hm⟩ := attain hc hn x
  have ne : x-p ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have h := real_inner_self_pos.mpr ne
  rw [inner_sub_right] at h
  obtain ⟨c,l,r⟩ := exists_between (sub_pos.mp h)
  refine ⟨x-p,ne,c,fun y hy => ⟨?_,r⟩⟩
  have a := angle cv hp hm y hy
  rw [inner_sub_right] at a
  exact lt_of_le_of_lt (sub_nonpos.mp a) l

/-- geo.convex.separation.proof (b) -/
theorem support (hc : IsClosed C) (cv : Convex ℝ C) (hx : x ∈ C) (hi : x ∉ interior C) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ C, ⟪u,y⟫ ≤ ⟪u,x⟫ := by
  have cl : x ∈ closure Cᶜ := by rwa [closure_compl]
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp cl
  have unit (k : ℕ) : ∃ u ∈ sphere (0:E) 1, ∀ y ∈ C, ⟪u,y⟫ < ⟪u,z k⟫ := by
    obtain ⟨v,hv,c,h⟩ := strictSep hc ⟨x,hx⟩ cv (hz k)
    refine ⟨‖v‖⁻¹ • v, ?_, fun y hy => ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left ((h y hy).1.trans (h y hy).2) (inv_pos.mpr (norm_pos_iff.mpr hv))
  choose u hu h using unit
  obtain ⟨v,hv,f,hf,hl⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hu
  refine ⟨v, by rintro rfl; simp at hv, fun y hy => ?_⟩
  exact le_of_tendsto_of_tendsto (hl.inner tendsto_const_nhds)
    (hl.inner (hlim.comp hf.tendsto_atTop)) (Eventually.of_forall fun k => (h (f k) y hy).le)

/-- geo.convex.separation.proof. Both strict separation and boundary support. -/
theorem separation (hc : IsClosed C) (hn : C.Nonempty) (cv : Convex ℝ C) (x : E) :
    (x ∉ C → ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, ∀ y ∈ C, ⟪u,y⟫ < c ∧ c < ⟪u,x⟫) ∧
    (x ∈ C → x ∉ interior C → ∃ u : E, u ≠ 0 ∧ ∀ y ∈ C, ⟪u,y⟫ ≤ ⟪u,x⟫) :=
  ⟨strictSep hc hn cv, support hc cv⟩

end Arche.Lessons.Convex.Separation
