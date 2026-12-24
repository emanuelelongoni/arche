import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check06

abbrev S := Equiv.Perm (Fin 3)
open Equiv

def Kernel (s : Set S) : Prop :=
  ∃ (H : Type) (_ : Group H) (f : S →* H), ∀ x, x ∈ s ↔ f x = 1

lemma excludes {H : Type*} [Group H] (f : S →* H) (a b : S)
    (bad : b*a*b⁻¹ ∉ ({1,a} : Set S)) : ¬ ∀ x, x ∈ ({1,a} : Set S) ↔ f x = 1 := by
  intro h
  have ha := (h a).mp (by simp)
  exact bad ((h _).mpr (by simp [ha]))

theorem certificate :
    Kernel {1} ∧ ¬ Kernel {1,swap 0 1} ∧ ¬ Kernel {1,swap 0 2} ∧
    Kernel {1,swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} ∧ Kernel Set.univ ∧
    (∀ {H : Type*} [Group H] (f : S →* H),
      (¬ ∀ x, x ∈ ({1,swap 0 1} : Set S) ↔ f x = 1) ∧
      (¬ ∀ x, x ∈ ({1,swap 0 2} : Set S) ↔ f x = 1)) := by
  refine ⟨⟨S, inferInstance, MonoidHom.id S, fun _ => Iff.rfl⟩, ?_, ?_,
    ⟨ℤˣ, inferInstance, Perm.sign, ?_⟩, ⟨S, inferInstance, 1, by simp⟩, ?_⟩
  · rintro ⟨H, i, f, h⟩
    exact excludes f (swap 0 1) (swap 0 2) (by decide) h
  · rintro ⟨H, i, f, h⟩
    exact excludes f (swap 0 2) (swap 0 1) (by decide) h
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  · intro H i f
    exact ⟨excludes f (swap 0 1) (swap 0 2) (by decide),
      excludes f (swap 0 2) (swap 0 1) (by decide)⟩

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check06
