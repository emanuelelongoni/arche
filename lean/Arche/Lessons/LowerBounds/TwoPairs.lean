import Arche.Lessons.LowerBounds.Decision

/-! The function `(x_1 ∧ x_2) ∨ (x_3 ∧ x_4)`. The places are numbered `0, 1, 2, 3`. -/

namespace Arche.Lessons.LowerBounds.TwoPairs

open Finset Query

/-- The function. -/
def f (x : Cube 4) : Bool := (x 0 && x 1) || (x 2 && x 3)

/-- The polynomial of `f`. -/
theorem poly (x : Cube 4) : Query.bit (f x) =
    Query.bit (x 0) * Query.bit (x 1) + Query.bit (x 2) * Query.bit (x 3) -
      Query.bit (x 0) * Query.bit (x 1) * Query.bit (x 2) * Query.bit (x 3) := by
  unfold f Query.bit
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num

/-- Its coefficients. -/
noncomputable def c (S : Finset (Fin 4)) : ℝ :=
  (if S = {0, 1} then 1 else 0) + (if S = {2, 3} then 1 else 0) - (if S = {0, 1, 2, 3} then 1 else 0)

theorem coeff_eq : coeff f = c := by
  refine coeff_unique f c fun x => ?_
  rw [poly]
  simp only [value, c, add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  ring

theorem deg_eq : deg f = 4 := by
  classical
  refine le_antisymm (Finset.sup_le fun S _ => by simpa using Finset.card_le_univ S) ?_
  refine Finset.le_sup (f := Finset.card) (b := ({0, 1, 2, 3} : Finset (Fin 4))) ?_
  refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [coeff_eq, c, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  norm_num

/-- `deg f ≤ D(f)`, and one can read all four bits. -/
theorem D_eq : D f = 4 := by
  refine le_antisymm ?_ (deg_eq.symm.trans_le (Decision.certificate 4 (by norm_num) f).2.1)
  obtain ⟨t, ht, hd⟩ := exists_tree f
  exact (D_le ht).trans hd

/-- One pair of ones, or a zero in each pair. -/
theorem C_two : C f ≤ 2 := by
  refine C_le fun x => ?_
  by_cases h1 : x 0 = true ∧ x 1 = true
  · refine ⟨{0, 1}, fun y hy => ?_, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hy
    simp [f, hy, h1]
  by_cases h2 : x 2 = true ∧ x 3 = true
  · refine ⟨{2, 3}, fun y hy => ?_, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hy
    simp [f, hy, h2]
  have p1 : ∃ i : Fin 4, x i = false ∧ ∀ y : Cube 4, y i = false → (y 0 && y 1) = false := by
    by_cases h : x 0 = true
    · exact ⟨1, by simpa [h] using h1, fun y hy => by simp [hy]⟩
    · exact ⟨0, by simpa using h, fun y hy => by simp [hy]⟩
  have p2 : ∃ i : Fin 4, x i = false ∧ ∀ y : Cube 4, y i = false → (y 2 && y 3) = false := by
    by_cases h : x 2 = true
    · exact ⟨3, by simpa [h] using h2, fun y hy => by simp [hy]⟩
    · exact ⟨2, by simpa using h, fun y hy => by simp [hy]⟩
  obtain ⟨i, hi, hi'⟩ := p1
  obtain ⟨j, hj, hj'⟩ := p2
  refine ⟨{i, j}, fun y hy => ?_, Finset.card_le_two⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hy
  simp only [f, hi' x hi, hj' x hj, hi' y (hy.1.trans hi), hj' y (hy.2.trans hj)]

/-- At `(1,1,0,0)` the first two places are sensitive. -/
theorem two_le_s : 2 ≤ s f := by
  refine le_trans (le_trans ?_ (Finset.card_le_card (s := ({0, 1} : Finset (Fin 4))) ?_))
    (le_s f ![true, true, false, false]) <;> decide

/-- `logic.lower-bounds.eg-two-pairs`. The polynomial of `(x_1 ∧ x_2) ∨ (x_3 ∧ x_4)`, its degree
`4`, `D(f) = 4` and `C(f) = s(f) = 2`; so `D(f) = C(f)²` and `deg f = s(f)²`. -/
theorem certificate :
    (∀ x : Cube 4, Query.bit (f x) =
      Query.bit (x 0) * Query.bit (x 1) + Query.bit (x 2) * Query.bit (x 3) -
        Query.bit (x 0) * Query.bit (x 1) * Query.bit (x 2) * Query.bit (x 3)) ∧
    deg f = 4 ∧ D f = 4 ∧ C f = 2 ∧ s f = 2 ∧ D f = C f ^ 2 ∧ deg f = s f ^ 2 := by
  have h := (Decision.certificate 4 (by norm_num) f).1.1
  have hs := two_le_s
  have hC := C_two
  have e1 : C f = 2 := by omega
  have e2 : s f = 2 := by omega
  exact ⟨poly, deg_eq, D_eq, e1, e2, by rw [D_eq, e1]; norm_num, by rw [deg_eq, e2]; norm_num⟩

end Arche.Lessons.LowerBounds.TwoPairs
