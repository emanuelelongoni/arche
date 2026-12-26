import Arche.Lessons.Characters.CentralCharacter
import Arche.Lessons.Characters.Average
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues

/-!
Burnside's zero: if the size of a class and the degree of an irreducible character are coprime, the
character is zero on the class or the class acts by numbers. The file follows
`grp.rows.coprime-zero.proof`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.CoprimeZero
open Representation Module
open Characters.Shared (cl deg_ne)
open Characters.CentralCharacter (centralCharacter)
open Characters.Integers (integers)
open Characters.Average (average)
open GroupProofs.ExtensionsCharacters1.CharacterValues (character_values)

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

/-- Step 1: the value divided by the degree is an algebraic integer. -/
lemma quotient_integral {C : ConjClasses G} {c : G} (hc : ConjClasses.mk c = C)
    (hcop : (cl C).card.Coprime (finrank ℂ V)) :
    IsIntegral ℤ (ρ.character c / ρ.character 1) := by
  have hd := deg_ne ρ
  -- the integers `u` and `v`
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * (cl C).card + v * finrank ℂ V = 1 :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have bez : (u : ℂ) * (cl C).card + v * ρ.character 1 = 1 := by
    rw [char_one]; exact_mod_cast huv
  -- the equation of the prose
  have eq : ρ.character c / ρ.character 1 =
      u * ((cl C).card * ρ.character c / ρ.character 1) + v * ρ.character c := by
    field_simp
    linear_combination -ρ.character c * bez
  have closed := integers.2.1
  have int (n : ℤ) : IsIntegral ℤ (n : ℂ) := isIntegral_algebraMap (R := ℤ) (x := n)
  rw [eq]
  exact (closed _ _ (closed _ _ (int u) (centralCharacter ρ C c hc).2).1
    (closed _ _ (int v) (ρ.isIntegral_character c)).1).2

/-- Certifies `grp.rows.coprime-zero.proof`. The degree `χ(e)` is the dimension of `V`. -/
theorem coprime_zero (C : ConjClasses G) (c : G) (hc : ConjClasses.mk c = C)
    (hcop : (cl C).card.Coprime (finrank ℂ V)) :
    ρ.character c = 0 ∨ ∃ a : ℂ, ρ c = a • LinearMap.id := by
  have hd := deg_ne ρ
  have integral := quotient_integral ρ hc hcop
  -- Step 2: a basis of eigenvectors, whose eigenvalues are roots of unity
  obtain ⟨b, l, hl, root, sum⟩ := (character_values ρ c).2.1.1
  have : Nonempty (Fin (finrank ℂ V)) := by
    refine ⟨⟨0, Nat.pos_of_ne_zero fun h => hd ?_⟩⟩
    rw [char_one, h, Nat.cast_zero]
  -- the quotient is their average
  have mean : ∑ i, l i = Fintype.card (Fin (finrank ℂ V)) * (ρ.character c / ρ.character 1) := by
    rw [← sum, Fintype.card_fin, ← char_one ρ, mul_div_cancel₀ _ hd]
  rcases average l (fun i => ⟨orderOf c, orderOf_pos c, root i⟩) _ mean integral with zero | equal
  · exact Or.inl ((div_eq_zero_iff.mp zero).resolve_right hd)
  · refine Or.inr ⟨ρ.character c / ρ.character 1, b.ext fun i => ?_⟩
    rw [hl, equal i]; rfl

end Arche.Lessons.Next.N11Rows.CoprimeZero
