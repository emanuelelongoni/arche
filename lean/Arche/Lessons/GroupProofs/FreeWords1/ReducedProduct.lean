import Arche.Lessons.GroupProofs.FreeWords1.FreeEquivalence

/-! The product of reduced words is associative, because both bracketings are the reduced form of
the same concatenation. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.ReducedProduct

open FreeGroup Relation FreeEquivalence

variable {X : Type*}

/-- Free equivalence is a congruence for concatenation. -/
theorem freeEq_append {u u' v v' : List (X × Bool)} (hu : FreeEq u u') (hv : FreeEq v v') :
    FreeEq (u ++ v) (u' ++ v') := by
  have h₁ : FreeEq (u ++ v) (u' ++ v) :=
    ReflTransGen.lift (· ++ v) (fun _ _ s => s.imp (·.append_right) (·.append_right)) _ _ hu
  have h₂ : FreeEq (u' ++ v) (u' ++ v') :=
    ReflTransGen.lift (u' ++ ·) (fun _ _ s => s.imp (·.append_left) (·.append_left)) _ _ hv
  exact h₁.trans h₂

/-- Reducing the first factor first does not change the reduced form. -/
theorem rho_rho_append (p q : List (X × Bool)) : rho (rho p ++ q) = rho (p ++ q) :=
  freeEq_iff.mp (freeEq_append (freeEq_of_red (red_rho p)).symm .refl)

/-- Reducing the second factor first does not change the reduced form. -/
theorem rho_append_rho (p q : List (X × Bool)) : rho (p ++ rho q) = rho (p ++ q) :=
  freeEq_iff.mp (freeEq_append .refl (freeEq_of_red (red_rho q)).symm)

/-- The set `F(X)` of reduced words. -/
def ReducedWord (X : Type*) : Type _ := {w : List (X × Bool) // IsReduced w}

/-- The product `u * v = rho (u v)` of reduced words. -/
noncomputable def star (u v : ReducedWord X) : ReducedWord X :=
  ⟨rho (u.1 ++ v.1), isReduced_rho _⟩

/-- `grp.free.reduced-words-form-a-group.proof-associativity-from-unique-reduced-form`: for reduced
words `u, v, w`, both `rho (rho (u v) w)` and `rho (u rho (v w))` are `rho (u v w)`; so the product
of reduced words is associative. -/
theorem star_associative :
    (∀ u v w : List (X × Bool), IsReduced u → IsReduced v → IsReduced w →
      rho (rho (u ++ v) ++ w) = rho (u ++ v ++ w) ∧
      rho (u ++ rho (v ++ w)) = rho (u ++ v ++ w)) ∧
    ∀ u v w : ReducedWord X, star (star u v) w = star u (star v w) := by
  have key : ∀ u v w : List (X × Bool), rho (rho (u ++ v) ++ w) = rho (u ++ v ++ w) ∧
      rho (u ++ rho (v ++ w)) = rho (u ++ v ++ w) := fun u v w =>
    ⟨rho_rho_append (u ++ v) w, by rw [rho_append_rho u (v ++ w), List.append_assoc]⟩
  refine ⟨fun u v w _ _ _ => key u v w, fun u v w => Subtype.ext ?_⟩
  exact (key u.1 v.1 w.1).1.trans (key u.1 v.1 w.1).2.symm

end Arche.Lessons.GroupProofs.FreeWords1.ReducedProduct
