import Arche.Developments.HairsBreadth.Basic

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.operators.bounded.hairs-breadth`, stated in the pause of
the section "A small ball knows everything" and used again in "The solutions tell".
-/

/-- The claim `m2`. -/
theorem certificate (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (∀ T : V →ₗ[ℝ] W, (¬ ∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖) →
      ∀ n : ℕ, 1 ≤ n → ∃ y : V, ‖y‖ < 1 / n ∧ ‖T y‖ = 1) ∧
    (∀ f : V →ₗ[ℝ] ℝ, (¬ ∃ C : ℝ, ∀ x, |f x| ≤ C * ‖x‖) →
      ∀ n : ℕ, 1 ≤ n → ∃ y : V, ‖y‖ < 1 / n ∧ f y = 1) :=
  ⟨fun _ h _ hn => short_vectors h hn, fun _ h _ hn => short_vectors_one h hn⟩

end Arche.Developments.HairsBreadth.Claim2
