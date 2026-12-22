import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check03

abbrev Z := ZMod 12
def f (x : Z) := 3 * x
def IsPre (A : Finset Z) := ∃ Y : Set Z, ∀ x, x ∈ A ↔ f x ∈ Y

private lemma obstruction (A : Finset Z) (h : 0 ∈ A ∧ 4 ∉ A) : ¬ IsPre A := by
  rintro ⟨Y, hy⟩
  apply h.2
  rw [hy, show f 4 = f 0 by decide]
  exact (hy 0).mp h.1

theorem certificate :
    ¬ IsPre {0} ∧ ¬ IsPre {0, 6} ∧ IsPre {0, 4, 8} ∧
    ¬ IsPre {0, 3, 6, 9} ∧ IsPre {0, 2, 4, 6, 8, 10} ∧ IsPre Finset.univ := by
  exact ⟨obstruction _ (by decide), obstruction _ (by decide),
    ⟨{0}, by decide⟩, obstruction _ (by decide), ⟨{0, 6}, by decide⟩,
    ⟨Set.univ, by simp⟩⟩

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check03
