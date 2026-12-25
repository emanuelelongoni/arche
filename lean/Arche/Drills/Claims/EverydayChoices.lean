import Mathlib
import Arche.Drills.Claims.AlternatingFour

/-! Certificates for the claims `clock` (`grp.cosets.coset`), `weekdays` (`grp.cosets.transversal`)
and `how-related` (`grp.permutations.a4-no-subgroup-of-order-6`).

`a +ᵥ (AddSubgroup.zmultiples n : Set ℤ)` is the coset `a + nℤ`. The points `1, 2, 3, 4` are
`0, 1, 2, 3`, and products of permutations are read from right to left. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.EverydayChoices

/-- `x ∈ a + nℤ` says that `x` and `a` differ by a multiple of `n`. -/
theorem mem_coset (a n x : ℤ) :
    x ∈ a +ᵥ (AddSubgroup.zmultiples n : Set ℤ) ↔ n ∣ x - a := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff, vadd_eq_add,
    neg_add_eq_sub]

/-- `grp.cosets.coset#clock`. -/
theorem clock :
    {x : ℤ | ∃ k : ℤ, x - 3 = 12 * k} = (3 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) ∧
    (3 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) =
      (15 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) ∧
    (fun x : ℤ => x + 5) '' ((3 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ)) =
      (8 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) ∧
    ({-9, 3, 15, 27} : Set ℤ) ⊆ (3 : ℤ) +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; rw [mem_coset]; rfl
  · ext x; rw [mem_coset, mem_coset]; omega
  · ext x
    simp only [Set.mem_image, mem_coset]
    constructor
    · rintro ⟨y, h, rfl⟩; omega
    · intro h; exact ⟨x - 5, by omega, by omega⟩
  · intro x hx
    rw [mem_coset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    omega

/-- `grp.cosets.transversal#weekdays`. -/
theorem weekdays :
    (100 : ℤ) = 7 * 14 + 2 ∧
    (100 : ℤ) +ᵥ (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ) =
      (2 : ℤ) +ᵥ (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ) ∧
    (∀ g : ℤ, ∃! t : ℤ, t ∈ ({0, 1, 2, 3, 4, 5, 6} : Set ℤ) ∧
      t ∈ g +ᵥ (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ)) ∧
    (∀ g : ℤ, ∃! t : ℤ, t ∈ ({0, 8, 16, 24, 32, 40, 48} : Set ℤ) ∧
      t ∈ g +ᵥ (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ)) := by
  refine ⟨by norm_num, ?_, fun g => ?_, fun g => ?_⟩
  · ext x; rw [mem_coset, mem_coset]; omega
  · simp only [mem_coset, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨g % 7, ⟨by omega, by omega⟩, fun y hy => by omega⟩
  · simp only [mem_coset, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨8 * (g % 7), ⟨by omega, by omega⟩, fun y hy => by omega⟩

open AlternatingFour in
/-- `grp.permutations.a4-no-subgroup-of-order-6#how-related`. The first part says that `V` is a
subgroup. In the second, the elements of order 2 of `V` are three, and the class of each of them
consists of just these. In the third, `r` has one element of each class. -/
theorem classes_of_a4 :
    ∃ V : Subgroup A4, (∀ g : A4, g ∈ V ↔ (g : Equiv.Perm (Fin 4)) = 1 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      (g : Equiv.Perm (Fin 4)) = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    (Nat.card {g : A4 // g ∈ V ∧ orderOf g = 2} = 3 ∧
      ∀ g : A4, g ∈ V → orderOf g = 2 → ∀ x : A4, IsConj g x ↔ x ∈ V ∧ orderOf x = 2) ∧
    (∃ r : Fin 4 → A4, (∀ g : A4, ∃! i, IsConj (r i) g) ∧
      ∀ i, Nat.card {g : A4 // IsConj (r i) g} = ![1, 3, 4, 4] i) ∧
    ¬ ∃ (H : Subgroup A4) (x : A4), H.Normal ∧ x ≠ 1 ∧ (H : Set A4) ∩ V = {1, x} := by
  obtain ⟨V, -, hV⟩ := five_sizes.2.2.2.2.1
  have sq : ∀ g : A4, g ∈ V ↔ g ^ 2 = 1 := by
    simp only [hV]
    decide +kernel
  have two : ∀ g : A4, g ∈ V ∧ orderOf g = 2 ↔ orderOf g = 2 := fun g =>
    ⟨fun h => h.2, fun h => ⟨(sq g).mpr (h ▸ pow_orderOf_eq_one g), h⟩⟩
  refine ⟨V, hV, ⟨?_, ?_⟩, class_sizes.1, ?_⟩
  · simp only [two]; exact meeting_v.1
  · intro g mem hg x
    rw [two]
    clear mem
    revert g x
    simp only [order_two_iff, isConj_iff]
    decide +kernel
  · rintro ⟨H, x, hH, ne, e⟩
    have hx : x ∈ (H : Set A4) ∩ V := e ▸ (by simp)
    have ox : orderOf x = 2 := (order_two_iff x).mpr ⟨(sq x).mp hx.2, ne⟩
    obtain ⟨-, o, other⟩ := meeting_v.2 x ox
    have : c * x * c⁻¹ ∈ (H : Set A4) ∩ V :=
      ⟨hH.conj_mem x hx.1 c, ((two _).mpr o).1⟩
    rw [e] at this
    rcases this with h | h
    · rw [h] at o; simp at o
    · exact other h

end Arche.Drills.Claims.EverydayChoices
