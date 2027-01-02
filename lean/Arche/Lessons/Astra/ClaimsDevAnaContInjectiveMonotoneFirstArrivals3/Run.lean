import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Inverse
import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Limits
import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Gaps

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Run
open Shared Set

theorem certificate {n : ℕ} (c : ℝ) (p r : Fin (n+1) → ℝ)
    (hc : 0 < c) (hp : StrictMono p) (hz : p 0 = 0) (hr : ∀ i, 0 ≤ r i) :
    ContinuousOn (s c p r) (Icc 0 (stop c p r)) ∧
    (∀ x ∈ Icc 0 (p (Fin.last n)), T c p r x ∈ Icc 0 (stop c p r) ∧
      s c p r (T c p r x) = x) ∧
    (∀ t ∈ Icc 0 (stop c p r), IsGreatest (places c p r t) (s c p r t) ∧
      T c p r (s c p r t) ≤ t ∧
      (T c p r (s c p r t) = t ↔ ∀ i, t ∉ Ioc (T c p r (p i)) (T c p r (p i) + r i))) ∧
    ∀ x ∈ Icc 0 (p (Fin.last n)),
      ¬ ContinuousWithinAt (T c p r) (Icc 0 (p (Fin.last n))) x ↔
        ∃ i, i < Fin.last n ∧ p i = x ∧ 0 < r i := by
  have left := Limits.left c p r
  refine ⟨(Inverse.cont_s hc hp hz hr left).mono Icc_subset_Ici_self,
    fun x hx => ⟨?_, Inverse.undo hc hr hx⟩, ?_, Limits.discontinuous c p r hp hr⟩
  · constructor
    · exact add_nonneg (mul_nonneg hc.le hx.1) (Finset.sum_nonneg fun i _ =>
        by split <;> simp [hr i])
    · exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hc.le) (Finset.sum_le_sum fun i _ =>
        by split <;> simp [hr i])
  · intro t ht
    have hg := Inverse.greatest hc hp hz hr left ht.1
    exact ⟨hg, hg.1.2, Gaps.exactTime c p r hc hp (Limits.right c p r)
      (fun h => Inverse.expand hr h) ht.2 hg⟩

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Run
