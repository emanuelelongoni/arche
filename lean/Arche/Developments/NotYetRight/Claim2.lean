import Arche.Lessons.First.W2Sequences.Ends
import Arche.Lessons.First.W2Sequences.ShortFive

set_option autoImplicit false

namespace Arche.Developments.NotYetRight.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.sequences.short-five.not-yet-right`: a map between two short
exact sequences. The two chases of the page, step by step, are the lemmas `injective_middle` and
`surjective_middle` that are used here.
-/

open Function Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.ShortFive

/-- The claim `m2`, for left modules over any ring. An isomorphism is a bijective linear map. -/
theorem certificate {R A B C A' B' C' : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
    -- both rows are exact
    (upper : ShortExact f g) (lower : ShortExact f' g')
    -- both squares commute
    (left : ∀ a, β (f a) = f' (α a)) (right : ∀ b, γ (g b) = g' (β b)) :
    (Injective α → Injective γ → Injective β) ∧
    (Surjective α → Surjective γ → Surjective β) ∧
    (Bijective α → Bijective γ → Bijective β) := by
  have i := injective_middle (α := α) (γ := γ) (LinearMap.ext left) (LinearMap.ext right)
    upper.2.1.mem_iff ((exact_left f').1 lower.1)
  have s := surjective_middle (α := α) (γ := γ) (LinearMap.ext left) (LinearMap.ext right)
    ((exact_right g).1 upper.2.2) lower.2.1.mem_iff
  exact ⟨i, s, fun h h' => ⟨i h.1 h'.1, s h.2 h'.2⟩⟩

end Arche.Developments.NotYetRight.Claim2
