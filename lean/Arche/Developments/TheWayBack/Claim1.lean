import Arche.Lessons.First.W1Maps.Composite
import Mathlib.Data.Set.Finite.Basic

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim1

/-!
Certificate for the claim `m1` of `dev.set.maps.composite.the-way-back`, stated in the opening and
its pause. `Composite.d` is the doubling `n ↦ 2 * n` of the certificate of `set.maps.eg-doubling`.
Halving, rounded down, is written `m / 2`, the division of natural numbers.
-/

open Function Arche.Lessons.First.W1Maps

/-- A rule for halving that takes the value `c` at every odd number. -/
def rule (c m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else c

theorem rule_even (c n : ℕ) : rule c (2 * n) = n := by
  unfold rule
  split <;> omega

/-- The claim `m1`. -/
theorem certificate :
    -- doubling
    (∀ n, Composite.d n = 2 * n) ∧
    -- every rule that is right at the even numbers undoes doubling afterwards
    (∀ k : ℕ → ℕ, (∀ n, k (2 * n) = n) → k ∘ Composite.d = id) ∧
    -- the values at the odd numbers may be prescribed at will, and so there are infinitely many
    -- such rules
    (∀ c : ℕ → ℕ, ∃ k : ℕ → ℕ, (∀ n, k (2 * n) = n) ∧ ∀ n, k (2 * n + 1) = c n) ∧
    {k : ℕ → ℕ | k ∘ Composite.d = id}.Infinite ∧
    -- nothing undoes doubling beforehand
    (¬ ∃ k : ℕ → ℕ, Composite.d ∘ k = id) ∧
    -- `7` becomes `3`, and `3` becomes `6`
    (7 / 2 = 3 ∧ Composite.d (7 / 2) = 6) ∧
    -- halving and then doubling leads back exactly from the even numbers
    ∀ m : ℕ, Composite.d (m / 2) = m ↔ Even m := by
  refine ⟨fun _ => rfl, fun k hk => (Composite.left_inverse_iff k).2 hk, fun c => ?_, ?_,
    fun ⟨k, hk⟩ => Composite.no_right_inverse k hk, ⟨rfl, rfl⟩, fun m => ?_⟩
  · obtain ⟨k, ⟨h1, h2⟩, _⟩ := Composite.left_inverse_prescribed c
    exact ⟨k, (Composite.left_inverse_iff k).1 h1, h2⟩
  · refine Set.infinite_of_injective_forall_mem (f := rule) (fun a b e => ?_)
      fun c => (Composite.left_inverse_iff _).2 (rule_even c)
    exact congrFun e 1
  · rw [Nat.even_iff]
    unfold Composite.d
    omega

end Arche.Developments.TheWayBack.Claim1
