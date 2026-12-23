import Mathlib

open Set Filter Topology
namespace Arche.Lessons.CompactSpaces.Extension
variable {D X Z : Type*} [MetricSpace D] [MetricSpace X] [MetricSpace Z] [CompleteSpace Z]

/-- top.compact.extension.proof. Identify the dense subset by an isometric inclusion. -/
theorem extend {i : D → X} (hi : Isometry i) (hd : DenseRange i)
    {f : D → Z} (hf : UniformContinuous f) :
    ∃ F : X → Z, Continuous F ∧ F ∘ i = f ∧
      (∀ G : X → Z, Continuous G → G ∘ i = f → G = F) ∧
      UniformContinuous F ∧ (Isometry f → Isometry F) := by
  -- Step 1. Take limits along one sequence, then compare with any other.
  have approx (x : X) : ∃ a : ℕ → D, Tendsto (i ∘ a) atTop (𝓝 x) := by
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose a ha using hu
    exact ⟨a, by rw [show i ∘ a = u from funext ha]; exact hx⟩
  choose a ha using approx
  have limits (x : X) : ∃ z, Tendsto (f ∘ a x) atTop (𝓝 z) := by
    have hc : CauchySeq (a x) := by
      simpa only [Metric.cauchySeq_iff, Function.comp_apply, hi.dist_eq] using
        (ha x).cauchySeq
    exact cauchySeq_tendsto_of_complete (hf.comp_cauchySeq hc)
  choose F hF using limits
  have anySeq (x : X) (b : ℕ → D) (hb : Tendsto (i ∘ b) atTop (𝓝 x)) :
      Tendsto (f ∘ b) atTop (𝓝 (F x)) := by
    have near : Tendsto (fun n => dist (a x n) (b n)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, hi.dist_eq, dist_self] using (ha x).dist hb
    apply tendsto_of_tendsto_of_dist (hF x)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ, hp, hδ⟩ := Metric.uniformContinuous_iff.mp hf ε he
    filter_upwards [near.eventually (gt_mem_nhds hp)] with n hn
    simpa [Real.dist_eq] using hδ hn
  -- Step 2. Uniqueness, constant sequences and passage of estimates to limits.
  have unique (G : X → Z) (hg : Continuous G) (he : G ∘ i = f) : G = F := by
    funext x
    exact tendsto_nhds_unique ((hg.tendsto x).comp (ha x))
      (show Tendsto ((G ∘ i) ∘ a x) atTop (𝓝 (F x)) by rw [he]; exact hF x)
  have agrees : F ∘ i = f := by
    funext d
    exact tendsto_nhds_unique (anySeq (i d) (fun _ => d) tendsto_const_nhds)
      tendsto_const_nhds
  have uc : UniformContinuous F := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨δ, hp, hδ⟩ := Metric.uniformContinuous_iff.mp hf _ (half_pos he)
    refine ⟨δ, hp, fun x y hxy => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply le_of_tendsto ((hF x).dist (hF y))
    filter_upwards [((ha x).dist (ha y)).eventually (gt_mem_nhds hxy)] with n hn
    exact (hδ (by simpa only [Function.comp_apply, hi.dist_eq] using hn :
      dist (a x n) (a y n) < δ)).le
  refine ⟨F, uc.continuous, agrees, unique, uc, fun h => Isometry.of_dist_eq fun x y => ?_⟩
  exact tendsto_nhds_unique ((hF x).dist (hF y)) (by
    simp only [Function.comp_apply, h.dist_eq]
    simpa only [Function.comp_apply, hi.dist_eq] using (ha x).dist (ha y))

/-- top.compact.completion-unique.proof. Extend both identifications and cancel. -/
theorem uniqueCompletion [CompleteSpace X] {i : D → X} {j : D → Z}
    (hi : Isometry i) (di : DenseRange i) (hj : Isometry j) (dj : DenseRange j) :
    ∃ F : X → Z, Continuous F ∧ F ∘ i = j ∧
      (∀ G : X → Z, Continuous G → G ∘ i = j → G = F) ∧ Function.Bijective F ∧ Isometry F := by
  obtain ⟨F, cf, ef, uf, _, sf⟩ := extend hi di hj.uniformContinuous
  obtain ⟨G, cg, eg, _, _, _⟩ := extend hj dj hi.uniformContinuous
  obtain ⟨_, _, _, ux, _⟩ := extend hi di hi.uniformContinuous
  obtain ⟨_, _, _, uz, _⟩ := extend hj dj hj.uniformContinuous
  have left : G ∘ F = id := (ux _ (cg.comp cf) (by rw [Function.comp_assoc, ef, eg])).trans
    (ux id continuous_id rfl).symm
  have right : F ∘ G = id := (uz _ (cf.comp cg) (by rw [Function.comp_assoc, eg, ef])).trans
    (uz id continuous_id rfl).symm
  exact ⟨F, cf, ef, uf, ⟨(show Function.LeftInverse G F from congrFun left).injective,
    (show Function.RightInverse G F from congrFun right).surjective⟩, sf hj⟩
end Arche.Lessons.CompactSpaces.Extension
