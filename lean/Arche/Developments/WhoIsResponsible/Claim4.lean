import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace Arche.Developments.WhoIsResponsible.Claim4

/-!
Certificate for the claim `m4` of
`dev.grp.order.algebraic-closure-operator.who-is-responsible`, stated in the pause on transitivity.
-/

open Classical in
/-- The key `t((a, b), (b', d)) = (a, d)` if `b = b'`, and `(a, b)` otherwise. -/
noncomputable def t {A : Type*} (p q : A × A) : A × A := if p.2 = q.1 then (p.1, q.2) else p

/-- The set `R` of pairs is closed under the constants `(a, a)`, under the key that turns a pair
round, and under `t`. -/
def ClosedUnderKeys {A : Type*} (R : Set (A × A)) : Prop :=
  (∀ a, (a, a) ∈ R) ∧ (∀ a b, (a, b) ∈ R → (b, a) ∈ R) ∧ ∀ p ∈ R, ∀ q ∈ R, t p q ∈ R

/-- The claim `m4`, for every set `A`, also the empty one. -/
theorem certificate (A : Type*) :
    -- the values of `t`
    ((∀ a b d : A, t (a, b) (b, d) = (a, d)) ∧
      ∀ a b b' d : A, b ≠ b' → t (a, b) (b', d) = (a, b)) ∧
    -- being closed under `t` is transitivity and nothing else
    (∀ R : Set (A × A), (∀ p ∈ R, ∀ q ∈ R, t p q ∈ R) ↔
      ∀ a b d, (a, b) ∈ R → (b, d) ∈ R → (a, d) ∈ R) ∧
    -- the sets of pairs that are closed under the keys are the equivalence relations
    ∀ R : Set (A × A), ClosedUnderKeys R ↔ Equivalence fun a b => (a, b) ∈ R := by
  have h1 : ∀ a b d : A, t (a, b) (b, d) = (a, d) := fun a b d => by simp [t]
  have h2 : ∀ a b b' d : A, b ≠ b' → t (a, b) (b', d) = (a, b) := fun a b b' d h => by simp [t, h]
  have h3 : ∀ R : Set (A × A), (∀ p ∈ R, ∀ q ∈ R, t p q ∈ R) ↔
      ∀ a b d, (a, b) ∈ R → (b, d) ∈ R → (a, d) ∈ R := by
    refine fun R => ⟨fun h a b d hab hbd => h1 a b d ▸ h _ hab _ hbd, ?_⟩
    rintro h ⟨a, b⟩ hp ⟨b', d⟩ hq
    by_cases e : b = b'
    · subst e
      rw [h1]
      exact h a b d hp hq
    · rwa [h2 a b b' d e]
  refine ⟨⟨h1, h2⟩, h3, fun R => ⟨fun ⟨r, s, c⟩ => ⟨r, s _ _, (h3 R).1 c _ _ _⟩, fun h =>
    ⟨h.refl, fun _ _ => h.symm, (h3 R).2 fun _ _ _ => h.trans⟩⟩⟩

end Arche.Developments.WhoIsResponsible.Claim4
