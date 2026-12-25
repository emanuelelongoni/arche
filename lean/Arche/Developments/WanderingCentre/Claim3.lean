import Arche.Developments.WanderingCentre.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.deriv.taylor.wandering-centre`, stated in the section
"The centre goes for a walk".

The proof is the walk of the page. It is in `Basic.lean` (`error_slope`), because the claim `m4`
needs it, too: every new term cancels what the one before has left.
-/

namespace Arche.Developments.WanderingCentre.Claim3

open Finset Nat

/-- The claim `m3`. The open interval is a set `I` that is open and contains with two points all
between them, so it may be bounded or not. That `f` has `n + 1` derivatives on it says that `f` and
its first `n` derivatives have a slope at each of its points. -/
theorem certificate (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (_open : IsOpen I) (_interval : I.OrdConnected)
    (h : ∀ k ≤ n, ∀ t ∈ I, DifferentiableAt ℝ (iteratedDeriv k f) t) (x : ℝ) (_ : x ∈ I) :
    let E : ℝ → ℝ := fun t =>
      f x - ∑ k ∈ range (n + 1), iteratedDeriv k f t / k ! * (x - t) ^ k
    -- the slope of the error
    (∀ t ∈ I, HasDerivAt E (-iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n) t) ∧
    -- at the end of the walk the error is 0
    E x = 0 := by
  refine ⟨fun t ht => ?_, error_self f n x⟩
  have := error_slope f n x t fun k hk => h k hk t ht
  rwa [neg_div, neg_mul]

end Arche.Developments.WanderingCentre.Claim3
