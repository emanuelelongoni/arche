import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Int.Order.Basic

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim2

/-!
Certificate for the claim `m2` of `dev.logic.sentences.values.four-cards`, stated in the section
"Turned round, and turned inside out".
-/

/-- The claim `m2`. -/
theorem certificate :
    -- statements `A n`, `B n` about the elements of any set, and the sets `P`, `Q` that they pick out
    (∀ (X : Type*) (A B : X → Prop) (P Q : Set X), P = {n | A n} → Q = {n | B n} →
      -- "if `A`, then `B`" for every `n`
      ((∀ n, A n → B n) ↔ P ⊆ Q) ∧
      -- the converse
      ((∀ n, B n → A n) ↔ Q ⊆ P) ∧
      -- the contrapositive: what lies outside `Q` lies outside `P`; and this is the same as `P ⊆ Q`
      ((∀ n, ¬ B n → ¬ A n) ↔ Qᶜ ⊆ Pᶜ) ∧ (Qᶜ ⊆ Pᶜ ↔ P ⊆ Q)) ∧
    -- divisible by 4 implies even, for all whole numbers; the converse fails for 6
    (∀ n : ℤ, 4 ∣ n → Even n) ∧ (Even (6 : ℤ) ∧ ¬ (4 : ℤ) ∣ 6) ∧
    -- De Morgan for statements
    (∀ p q : Prop, (¬ (p ∧ q) ↔ ¬ p ∨ ¬ q) ∧ (¬ (p ∨ q) ↔ ¬ p ∧ ¬ q)) ∧
    -- De Morgan for truth values
    (∀ p q : Bool, (!(p && q)) = (!p || !q) ∧ (!(p || q)) = (!p && !q)) ∧
    -- De Morgan for subsets
    ∀ (X : Type*) (P Q : Set X), (P ∩ Q)ᶜ = Pᶜ ∪ Qᶜ ∧ (P ∪ Q)ᶜ = Pᶜ ∩ Qᶜ := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, fun p q => ⟨not_and_or, not_or⟩, by decide,
    fun X P Q => ⟨Set.compl_inter P Q, Set.compl_union P Q⟩⟩
  · rintro X A B P Q rfl rfl
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Set.compl_subset_compl⟩
  · rintro n ⟨k, rfl⟩
    exact ⟨2 * k, by omega⟩

end Arche.Developments.FourCards.Claim2
