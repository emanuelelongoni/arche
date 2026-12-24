import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.SupNorm

variable {K E : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [MetricSpace E]

private lemma maximum (f g : C(K,E)) :
    ∃ x, dist f g = dist (f x) (g x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f.continuous.dist g.continuous).continuousOn
  exact ⟨x,le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr
    (fun y => hx (mem_univ y))) (ContinuousMap.dist_apply_le_dist x)⟩

omit [Nonempty K] in
private lemma triangle (f g h : C(K,E)) : dist f h ≤ dist f g + dist g h := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  exact (dist_triangle _ (g x) _).trans (add_le_add
    (ContinuousMap.dist_apply_le_dist x) (ContinuousMap.dist_apply_le_dist x))

omit [Nonempty K] in
private lemma pointwise [CompleteSpace E] (u : ℕ → C(K,E)) (hu : CauchySeq u) :
    ∃ f : K → E, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ x, dist (u n x) (f x) ≤ ε := by
  have tail (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x, dist (u n x) (u m x) < ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    exact ⟨N,fun n hn m hm x =>
      (ContinuousMap.dist_apply_le_dist x).trans_lt (hN n hn m hm)⟩
  have hc (x : K) : CauchySeq (fun n => u n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := tail ε he
    exact ⟨N,fun n hn m hm => hN n hn m hm x⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨f,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := tail ε he
  refine ⟨N,fun n hn x => le_of_tendsto (tendsto_const_nhds.dist (hf x)) ?_⟩
  exact eventually_atTop.2 ⟨N,fun m hm => (hN n hn m hm x).le⟩

omit [Nonempty K] in
private lemma complete [CompleteSpace E] : CompleteSpace C(K,E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨f,hf⟩ := pointwise u hu
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    obtain ⟨k,hk⟩ := hf (ε/3) (by positivity)
    obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp (u k).continuous x (ε/3) (by positivity)
    refine ⟨δ,hd,fun y hy => ?_⟩
    have a := dist_triangle4 (f y) (u k y) (u k x) (f x)
    rw [dist_comm (f y) (u k y)] at a
    linarith [hk k le_rfl y,hk k le_rfl x,hδ y hy]
  refine ⟨⟨f,cont⟩,Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := hf (ε/2) (by positivity)
  exact ⟨N,fun n hn => ((ContinuousMap.dist_le (half_pos he).le).mpr
    (hN n hn)).trans_lt (half_lt_self he)⟩

/-- ana.contract.sup-norm.proof -/
theorem supNorm (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    (n : ℕ) (_hn : 1 ≤ n) :
    (∀ f g : C(K,EuclideanSpace ℝ (Fin n)), ∃ x, dist f g = ‖f x - g x‖) ∧
    (∀ f g h : C(K,EuclideanSpace ℝ (Fin n)), dist f h ≤ dist f g + dist g h) ∧
    CompleteSpace C(K,EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun f g => ?_,triangle,complete⟩
  obtain ⟨x,hx⟩ := maximum f g
  exact ⟨x,hx.trans (dist_eq_norm _ _)⟩
