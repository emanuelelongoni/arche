import Arche.Lessons.First.W1Types.Terms

set_option autoImplicit false

namespace Arche.Developments.NameTheNumbers.Claim4

/-!
Certificate for the claim `m4` of `dev.logic.objects.evidence.name-the-numbers`, stated in the section
"The merchant". Checked with `#print axioms`: `merchant`, `merchant_types` and `certificate` do not
depend on any axioms, so in particular not on `Classical.choice`.
-/

open Arche.Lessons.First.W1Types.Terms (Ty Tm Has)

universe u v

/-- The merchant's term `λk. k (inr (λx. k (inl x)))`, for statements. -/
theorem merchant (P : Prop) : ¬¬(P ∨ ¬P) := fun k => k (Or.inr (fun x => k (Or.inl x)))

/-- The same term for types, where the moon `M` may be any type, for instance the empty one. -/
def merchant_types (P : Type u) (M : Type v) : ((P ⊕ (P → M)) → M) → M :=
  fun k => k (Sum.inr (fun x => k (Sum.inl x)))

/-- The same term in the calculus of the page: `lam` binds the variable in position `0`. -/
def term : Tm := .lam (.app (.var 0) (.inr (.lam (.app (.var 1) (.inl (.var 0))))))

/-- In the calculus the term has the type `¬¬(P + ¬P)` without assumptions, for every type `P`. (This
theorem uses axioms, because the look-up in a list, in the definition of the calculus, does.) -/
theorem term_has_type (P : Ty) : Has [] term (Ty.sum P P.not).not.not :=
  .lam (.app (.var rfl) (.inr (.lam (.app (.var rfl) (.inl (.var rfl))))))

/-- The claim `m4`. It does not depend on any axioms. -/
theorem certificate :
    -- "`P` or not `P`" cannot be refuted, for every statement `P`
    (∀ P : Prop, ¬¬(P ∨ ¬P)) ∧
    -- so there is no `P` for which "`P` or not `P`" is false
    ¬ ∃ P : Prop, ¬(P ∨ ¬P) :=
  ⟨merchant, fun ⟨P, h⟩ => merchant P h⟩

end Arche.Developments.NameTheNumbers.Claim4
