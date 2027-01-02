import Arche.Lessons.First.W9Series.Cycles

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Cycles

open Equiv Finset Arche.Lessons.First.W9Series.Cycles

/-- Each SameCycle class, including each singleton fixed point, contributes one factor w. -/
theorem m3 {R : Type*} [CommSemiring R] (n : ℕ) (w : R) :
    (∑ g : Perm (Fin n), w ^ cyc g) = ∏ j ∈ range n, (w + (j : R)) := by
  induction n with
  | zero =>
    have empty (g : Perm (Fin 0)) : cyc g = 0 := by
      have : IsEmpty (Quotient (Perm.SameCycle.setoid g)) :=
        ⟨by rintro ⟨x⟩; exact x.elim0⟩
      exact Nat.card_of_isEmpty
    simp [empty]
  | succ n ih =>
    let e : Option (Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simp)
    let addPoint := Equiv.ofBijective _ (insert_bijective (α := Fin n))
    -- Recover the old permutation and the position of the new point uniquely.
    rw [← e.permCongr.sum_comp, ← addPoint.sum_comp, Fintype.sum_prod_type_right,
      prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    -- A singleton adds one cycle. Inserting behind any old point preserves the count.
    rw [Fintype.sum_option]
    simp [addPoint, cyc_congr, cyc_alone, cyc_behind, pow_succ, nsmul_eq_mul, add_mul, mul_comm]

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Cycles
