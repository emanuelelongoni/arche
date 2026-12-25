import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.dimension.size.changing-places`, stated in the problem
"Clubs".

The people are the elements of `Fin n`, a club is a finite set of people, and a town is a finite
set of clubs. So two different clubs never have the same members.
-/

/-- The list with 1 for each member of the club and 0 for the others, over the field with two
elements. -/
def vec {n : ℕ} (C : Finset (Fin n)) : Fin n → ZMod 2 := fun p => if p ∈ C then 1 else 0

/-- The sum of the products of the entries counts the common members, where only even or odd
matters. -/
theorem sum_vec_mul {n : ℕ} (C D : Finset (Fin n)) :
    ∑ p, vec C p * vec D p = ((C ∩ D).card : ZMod 2) := by
  simp [vec, ← ite_and, Finset.sum_boole, Finset.filter_and, Finset.inter_comm]

/-- Clubs of odd size with even intersections have independent lists. -/
theorem independent {n : ℕ} {F : Finset (Finset (Fin n))} (hodd : ∀ C ∈ F, Odd C.card)
    (heven : ∀ C ∈ F, ∀ D ∈ F, C ≠ D → Even (C ∩ D).card) :
    LinearIndependent (ZMod 2) (fun C : F => vec C.1) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx C
  have h : ∑ p, (∑ D : F, x D • vec D.1) p * vec C.1 p = 0 := by
    rw [hx]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum, sum_vec_mul] at h
  rw [Finset.sum_eq_single C, Finset.inter_self,
    ZMod.natCast_eq_one_iff_odd.2 (hodd C.1 C.2), mul_one] at h
  · exact h
  · intro D _ hD
    rw [ZMod.natCast_eq_zero_iff_even.2 (heven D.1 D.2 C.1 C.2 fun h => hD (Subtype.ext h)),
      mul_zero]
  · simp

/-- The club of the couples in `S`: couple `c` consists of two of the 100 people. -/
def couples (S : Finset (Fin 50)) : Finset (Fin 100) :=
  (S ×ˢ (Finset.univ : Finset (Fin 2))).map (finProdFinEquiv (m := 50) (n := 2)).toEmbedding

theorem card_couples (S : Finset (Fin 50)) : (couples S).card = S.card * 2 := by
  rw [couples, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem couples_inter (S T : Finset (Fin 50)) : couples S ∩ couples T = couples (S ∩ T) := by
  rw [couples, couples, couples, ← Finset.map_inter, Finset.inter_product]

theorem couples_injective : Function.Injective couples := by
  intro S T h
  have h' := Finset.map_injective _ h
  ext c
  have := congrArg (fun A => (c, (0 : Fin 2)) ∈ A) h'
  simpa using this

/-- The claim `m6`. -/
theorem certificate :
    -- clubs of odd size, any two different ones with an even number of common members: at most `n`
    (∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ C ∈ F, Odd C.card) →
      (∀ C ∈ F, ∀ D ∈ F, C ≠ D → Even (C ∩ D).card) → F.card ≤ n) ∧
    -- the clubs with one member obey the rules, and there are `n` of them
    (∀ n : ℕ, let F : Finset (Finset (Fin n)) := Finset.univ.image fun p => {p}
      (∀ C ∈ F, Odd C.card) ∧ (∀ C ∈ F, ∀ D ∈ F, C ≠ D → Even (C ∩ D).card) ∧ F.card = n) ∧
    -- with even sizes, 100 people can have `2 ^ 50` clubs
    (∃ F : Finset (Finset (Fin 100)), (∀ C ∈ F, Even C.card) ∧
      (∀ C ∈ F, ∀ D ∈ F, C ≠ D → Even (C ∩ D).card) ∧ F.card = 2 ^ 50) ∧
    10 ^ 15 < 2 ^ 50 := by
  refine ⟨fun n F hodd heven => ?_, fun n => ⟨?_, ?_, ?_⟩,
    ⟨Finset.univ.image couples, ?_, ?_, ?_⟩, by norm_num⟩
  · have h : LinearIndependent (ZMod 2) (fun C : F => vec C.1) := independent hodd heven
    simpa using h.fintype_card_le_finrank
  · intro C hC
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hC
    simp
  · intro C hC D hD hne
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hD
    have hpq : p ∉ ({q} : Finset (Fin n)) := fun h => hne (by rw [Finset.mem_singleton.1 h])
    rw [Finset.singleton_inter_of_notMem hpq]
    simp
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  · intro C hC
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hC
    rw [card_couples]
    exact even_two.mul_left _
  · intro C hC D hD _
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hD
    rw [couples_inter, card_couples]
    exact even_two.mul_left _
  · rw [Finset.card_image_of_injective _ couples_injective, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]

end Arche.Developments.ChangingPlaces.Claim6
