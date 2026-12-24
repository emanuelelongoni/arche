import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Isometry

private theorem onto {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    Function.Surjective f := by
  intro y
  by_contra hy
  have hc := (isCompact_range (show Continuous f from Metric.continuous_iff.mpr fun x ε he => ⟨ε, he, fun z hz => by rwa [hf]⟩)).isClosed
  obtain ⟨δ, hd, sub⟩ := Metric.isOpen_iff.mp hc.isOpen_compl y hy
  have far (z : X) : δ ≤ dist y (f z) := by
    rw [dist_comm]
    exact le_of_not_gt fun h => sub (mem_ball.mpr h) ⟨z, rfl⟩
  have cancel (m : ℕ) (u v : X) : dist (f^[m] u) (f^[m] v) = dist u v := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
  have sep (m n : ℕ) (h : m < n) : δ ≤ dist (f^[m] y) (f^[n] y) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show m + k + 1 = m + (k+1) by omega, Function.iterate_add_apply, cancel,
      Function.iterate_succ_apply']
    exact far _
  obtain ⟨_, φ, hm, ht⟩ := CompactSpace.tendsto_subseq (fun n => f^[n] y)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hd
  exact (hN N le_rfl (N+1) (by omega)).not_ge (sep _ _ (hm (Nat.lt_succ_self N)))

abbrev Ray := Ici (0 : ℝ)

noncomputable def shift (x : Ray) : Ray := ⟨x.val + 1, by change 0 ≤ x.val + 1; linarith [show 0 ≤ x.val from x.property]⟩

/-- x.top.compact.isometry.solution -/
theorem solution {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → X) (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    Function.Surjective f ∧ (∀ x y, dist (shift x) (shift y) = dist x y) ∧
    ¬ Function.Surjective shift ∧ ¬ CompactSpace Ray := by
  have iso : ∀ x y, dist (shift x) (shift y) = dist x y := by
    intro x y
    exact dist_add_right x.val y.val 1
  have miss : ¬ Function.Surjective shift := by
    intro h
    obtain ⟨x, hx⟩ := h ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
    have eq : x.val + 1 = 0 := congrArg Subtype.val hx
    linarith [show 0 ≤ x.val from x.property]
  exact ⟨onto f hf, iso, miss, fun _ => miss (onto shift iso)⟩


end Arche.Lessons.CompactSpaces.Isometry
