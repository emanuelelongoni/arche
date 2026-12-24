import Mathlib

namespace Arche.Lessons.InfiniteSets.Hats

variable {C : Type*}

def similar (x y : ℕ → C) := {i | x i ≠ y i}.Finite

lemma equivalence (C : Type*) : Equivalence (similar (C := C)) where
  refl x := by simp [similar]
  symm := by
    intro x y h
    exact Set.Finite.subset h (fun _ hi => Ne.symm hi)
  trans := by
    intro x y z h k
    apply (Set.Finite.union h k).subset
    intro i hi
    by_cases he : x i = y i
    · exact Or.inr (fun e => hi (he.trans e))
    · exact Or.inl he

def classes (C : Type*) : Setoid (ℕ → C) := ⟨similar,equivalence C⟩

noncomputable def representative (x : ℕ → C) : ℕ → C :=
  (Quotient.mk (classes C) x).out

lemma agrees (x : ℕ → C) : similar (representative x) x :=
  @Quotient.exact _ (classes C) _ _ (Quotient.out_eq (Quotient.mk (classes C) x))

lemma sameClass (n : ℕ) (x y : ℕ → C) (h : ∀ i, i ≠ n → x i = y i) :
    representative x = representative y := by
  have sim : similar x y := by
    apply (Set.finite_singleton n).subset
    intro i hi
    exact Set.mem_singleton_iff.mpr (Classical.byContradiction fun ne => hi (h i ne))
  exact congrArg Quotient.out (@Quotient.sound _ (classes C) x y sim)

/-- set.size.hats.proof. Read each guess from the same finite-disagreement class. -/
theorem hats (C : Type*) :
    ∃ G : ℕ → (ℕ → C) → C,
      (∀ n x y, (∀ i, i ≠ n → x i = y i) → G n x = G n y) ∧
      ∀ x, {n | G n x ≠ x n}.Finite := by
  refine ⟨fun n x => representative x n, ?_, agrees⟩
  intro n x y h
  exact congrFun (sameClass n x y h) n

end Arche.Lessons.InfiniteSets.Hats
