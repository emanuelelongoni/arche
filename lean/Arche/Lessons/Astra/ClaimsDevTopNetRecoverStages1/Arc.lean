import Arche.Developments.Stages.Claim1

namespace Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Arc

open Arche.Developments.Stages.Claim1 Real

private lemma strict {t : ℝ} (ht : 0 < t) :
    dist (Circle.exp 0 : ℂ) (Circle.exp t) < t := by
  rw [chord, sub_zero, abs_mul, abs_two]
  have h : 0 < t / 2 := half_pos ht
  have s := abs_sin_lt_abs h.ne'
  rw [abs_of_pos h] at s
  linarith

theorem upper (l : List ℝ) (hs : l.Pairwise (· ≤ ·)) (hm : ∀ x ∈ l, 0 < x ∧ x < π) :
    way ((0 :: (l ++ [π])).map fun t => (Circle.exp t : ℂ)) < π := by
  cases l with
  | nil => simpa only [List.nil_append, List.map_cons, List.map_nil, way, add_zero] using strict pi_pos
  | cons a l =>
    have hc : ∀ x ∈ (a :: l) ++ [π], x ≤ π := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact (hm x h).2.le
      · exact le_of_eq (List.mem_singleton.mp h)
    have hp : ((a :: l) ++ [π]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hs, by simp, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hm x hx).2.le
    have h := way_le π (l ++ [π]) a hp hc
    have h0 := strict (hm a (by simp)).1
    simp only [List.cons_append, List.map_cons, way] at h ⊢
    linarith

end Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Arc
