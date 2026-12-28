import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Count
open Equiv Equiv.Perm Finset

/-- Position pairs in increasing order whose book labels decrease. -/
def wrong {n : ℕ} (r : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun z => z.1 < z.2 ∧ r z.2 < r z.1

/-- Label A is zero. The row sends positions to book labels. -/
def row : Perm (Fin 5) where
  toFun := ![1,3,0,4,2]
  invFun := ![2,0,4,1,3]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

theorem row_of_five :
    wrong row = {(0,2),(1,2),(1,4),(3,4)} ∧
    (wrong row).image (fun z => (row z.1,row z.2)) = {(1,0),(3,0),(3,2),(4,2)} ∧
    (wrong row).card = 4 ∧ sign row = 1 := by
  decide

lemma cycle_length {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    ∃ xs : List (Perm α), xs.prod = l.formPerm ∧ xs.length = l.length - 1 ∧
      ∀ x ∈ xs, x.IsSwap := by
  refine ⟨List.zipWith swap l l.tail, rfl, by simp, ?_⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨a,b,fun h => (List.nodup_cons.mp hl).1 (by simp [h]),rfl⟩
      · exact ih (List.nodup_cons.mp hl).2 x hx

/-- Numbers as printed, with an extra fixed point 0. -/
theorem odd_by_cycles :
    (c[1,2,3,4] : Perm (Fin 6)) = swap 1 4 * swap 1 3 * swap 1 2 ∧
    (c[1,2,3] * c[4,5] : Perm (Fin 6)) = swap 1 3 * swap 1 2 * swap 4 5 ∧
    (c[1,2] * c[3,4] : Perm (Fin 6)) = swap 1 2 * swap 3 4 ∧
    (c[1,2,3,4,5] : Perm (Fin 6)) = swap 1 5 * swap 1 4 * swap 1 3 * swap 1 2 ∧
    sign (c[1,2,3,4] : Perm (Fin 6)) = -1 ∧
    sign (c[1,2,3] * c[4,5] : Perm (Fin 6)) = -1 ∧
    sign (c[1,2] * c[3,4] : Perm (Fin 6)) = 1 ∧
    sign (c[1,2,3,4,5] : Perm (Fin 6)) = 1 := by
  repeat' apply And.intro
  all_goals decide

theorem seven_books_back :
    (∀ i j : Fin 7, (i,j) ∈ wrong Fin.revPerm ↔ i < j) ∧
    (wrong (Fin.revPerm : Perm (Fin 7))).card = 21 ∧
    (Fin.revPerm : Perm (Fin 7)) = swap 0 6 * swap 1 5 * swap 2 4 ∧
    sign (Fin.revPerm : Perm (Fin 7)) = -1 := by
  repeat' apply And.intro
  all_goals decide

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Count
