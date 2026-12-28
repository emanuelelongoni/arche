import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
open MeasureTheory Set Real Filter Topology
noncomputable section


abbrev Arr (n : ℕ) := Equiv.Perm (Fin n)

/-- The order of fresh openings, extended after stopping. A box can depend only
on the prefix of slips already observed. Repeated looks provide no new slip. -/
structure Plan (n : ℕ) where
  order : Arr n → Arr n
  causal : ∀ (s t : Arr n) (i : Fin n),
    (∀ j < i, s (order s j) = t (order s j)) → order s i = order t i

variable {n : ℕ}

def row (P : Plan n) (s : Arr n) : Arr n := (P.order s).trans s

theorem bij (P : Plan n) : Function.Bijective (row P) := by
  apply Finite.injective_iff_bijective.mp
  intro s t e
  have eq (i : Fin n) := DFunLike.congr_fun e i
  have same (i : Fin n) : P.order s i = P.order t i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply P.causal
      intro j hj
      exact (eq j).trans (congrArg t (ih j hj).symm)
  apply Equiv.ext
  intro b
  obtain ⟨i,rfl⟩ := (P.order s).surjective b
  exact (eq i).trans (congrArg t (same i).symm)

def Finds (P : Plan n) (m : ℕ) (p : Fin n) (s : Arr n) : Prop :=
  ∃ i : Fin n, i.val < m ∧ row P s i = p


end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared
