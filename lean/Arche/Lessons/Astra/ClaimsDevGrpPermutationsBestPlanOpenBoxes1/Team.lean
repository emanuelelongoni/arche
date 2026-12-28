import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Search

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Team
open Shared Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

open Search

/-- All players inspect B. Player x finds their name iff its box is in B. -/
theorem certificate {m : ℕ} (h₁ : 1 ≤ m) (hm : m ≤ n) :
    (∀ (B : Finset (Fin n)), B.card = m → ∀ a : Row n,
      (univ.filter fun x => a.symm x ∈ B).card = m) ∧
    ∀ (p : Fin n → Plan n) (d : Fin n → Row n → ℕ), (∀ x a, d x a ≤ m) →
      ∃ a : Row n, (univ.filter fun x => found (p x) (d x) x a).card ≤ m := by
  constructor
  · intro B hb a
    have h : (univ.filter fun x => a.symm x ∈ B) = B.map a.toEmbedding := by
      ext x
      simp
    rw [h, card_map, hb]
  intro p d hd
  let w := fun x => found (p x) (d x) x
  have hn : 0 < n := h₁.trans hm
  have H : (∑ x, count (w x)) ≤ Fintype.card (Row n) * m := by
    apply le_of_mul_le_mul_left _ hn
    rw [mul_sum]
    calc
      _ ≤ ∑ _x : Fin n, Fintype.card (Row n) * m :=
        sum_le_sum fun x _ => bound (p x) x hm (d x) (hd x)
      _ = _ := by simp
  rw [total] at H
  by_contra! bad
  apply H.not_gt
  calc
    _ = ∑ _a : Row n, m := by simp
    _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun a _ => bad a
end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Team
