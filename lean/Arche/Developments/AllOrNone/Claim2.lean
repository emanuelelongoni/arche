import Arche.Lessons.First.W7Embeddings.Normal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace Arche.Developments.AllOrNone.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.embeddings.normal.all-or-none`, stated in the section
"One polynomial decides about all".

`Nat.card E` is the number of elements of `E`. `IsNormal` is the definition of the atom
`fld.choices.normal`: algebraic, and each irreducible polynomial over `K` with a root in `L` is a
product of factors of degree 1 over `L`.
-/

open Polynomial Arche.Lessons.First.W7Embeddings.Normal

/-- A finite subfield with `N` elements is the set of all roots of `X ^ N - X`. Its elements are
roots, because those other than 0 form a group with `N - 1` elements, and there are at most `N`
roots. -/
theorem all_roots {Ω : Type*} [Field Ω] (E : Subfield Ω) [Finite E] :
    (E : Set Ω) = {x | x ^ Nat.card E - x = 0} := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have one_lt : 1 < Nat.card E := Finite.one_lt_card
  have ne : (X ^ Nat.card E - X : Ω[X]) ≠ 0 := X_pow_sub_X_ne_zero one_lt
  have deg : (X ^ Nat.card E - X : Ω[X]).natDegree = Nat.card E :=
    natDegree_X_pow_sub_X one_lt
  have roots : {x : Ω | x ^ Nat.card E - x = 0} = (X ^ Nat.card E - X : Ω[X]).roots.toFinset := by
    ext x
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots ne]
    simp [IsRoot]
  have sub : (E : Set Ω) ⊆ {x | x ^ Nat.card E - x = 0} := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    · -- Lagrange's theorem in the group of the elements other than 0
      have h : (Units.mk0 (⟨x, hx⟩ : E) fun h => h0 (congrArg Subtype.val h)) ^ Nat.card Eˣ = 1 :=
        pow_card_eq_one'
      rw [Nat.card_units] at h
      have h' : x ^ (Nat.card E - 1) = 1 := by
        simpa using congrArg (fun u : Eˣ => ((u : E) : Ω)) h
      change x ^ Nat.card E - x = 0
      rw [← Nat.sub_add_cancel one_lt.le, pow_succ, h', one_mul, sub_self]
  refine Set.eq_of_subset_of_ncard_le sub ?_ (roots ▸ Finset.finite_toSet _)
  rw [roots, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg.le)

/-- The claim `m2`. -/
theorem certificate :
    -- a finite subfield `E` of a field `Ω` is the set of all roots of `X ^ N - X` in `Ω`, where `N`
    -- is the number of its elements
    (∀ (Ω : Type*) [Field Ω] (E : Subfield Ω), Finite E →
      (E : Set Ω) = {x | x ^ Nat.card E - x = 0}) ∧
    -- two subfields with the same finite number of elements are equal
    (∀ (Ω : Type*) [Field Ω] (E E' : Subfield Ω), Finite E → Finite E' →
      Nat.card E = Nat.card E' → E = E') ∧
    -- an extension of finite fields is normal, and `L` is a splitting field of `X ^ N - X` over `K`
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L], Finite K → Finite L →
      IsNormal K L ∧ IsSplittingField K L (X ^ Nat.card L - X : K[X])) := by
  refine ⟨fun Ω _ E _ => all_roots E, fun Ω _ E E' _ _ h => SetLike.coe_injective ?_,
    fun K L _ _ _ _ _ => ?_⟩
  · rw [all_roots E, all_roots E', h]
  · have : Fintype L := Fintype.ofFinite L
    have h : IsSplittingField K L (X ^ Nat.card L - X : K[X]) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isSplittingField_sub L K
    exact ⟨of_splitting h, h⟩

end Arche.Developments.AllOrNone.Claim2
