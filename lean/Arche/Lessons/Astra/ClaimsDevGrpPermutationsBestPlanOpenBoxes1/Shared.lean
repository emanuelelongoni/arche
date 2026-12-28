import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Shared
noncomputable section

open Finset
abbrev Row (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ}

/-- A plan specifies the order of *new* openings in every arrangement.
To determine the next box one may use the entire visible history but
no unopened contents. Earlier choices, including looks at already visible
boxes and the identity of the current player, can be reconstructed from
the earlier names. After stopping, pad with unused boxes in index order. -/
structure Plan (n : ℕ) where
  order : Row n → Row n
  next : ∀ a b i, (∀ j, j < i → a (order a j) = b (order b j)) →
    order a i = order b i

def readRow (p : Plan n) (a : Row n) : Row n := (p.order a).trans a

theorem recover (p : Plan n) : Function.Injective (readRow p) := by
  intro a b e
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := (p.order a).surjective x
  have h : ∀ j, a (p.order a j) = b (p.order b j) :=
    fun j => DFunLike.congr_fun e j
  exact (h i).trans (congrArg b (p.next a b i (fun j _ => h j)).symm)

noncomputable def rows (p : Plan n) : Equiv.Perm (Row n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (recover p))

@[simp] theorem rows_apply (p : Plan n) (a : Row n) (i : Fin n) :
    rows p a i = a (p.order a i) := rfl

/-- A cut immediately after i if no smaller number is still invisible. -/
def Ends (r : Row n) (i : Fin n) : Prop := ∀ j : Fin n, i < j → r i < r j

noncomputable def turns (r : Row n) : ℕ := by
  classical
  exact (Finset.univ.filter (Ends r)).card

end
end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Shared
