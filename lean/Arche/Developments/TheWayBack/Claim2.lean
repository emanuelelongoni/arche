import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim2

/-!
Certificate for the claim `m2` of `dev.set.maps.composite.the-way-back`, stated in the section
"Beforehand", in the paragraph after the picture.
-/

/-- Halving, rounded down. -/
def halve (m : ℕ) : ℕ := m / 2

/-- Over the number `n` lie exactly `2n` and `2n + 1`. -/
theorem halve_eq_iff (m n : ℕ) : halve m = n ↔ m = 2 * n ∨ m = 2 * n + 1 := by
  unfold halve
  omega

theorem right_inverse_iff (s : ℕ → ℕ) :
    halve ∘ s = id ↔ ∀ n, s n = 2 * n ∨ s n = 2 * n + 1 :=
  funext_iff.trans (forall_congr' fun n => halve_eq_iff (s n) n)

/-- The claim `m2`. -/
theorem certificate :
    -- a right inverse of halving picks, for each `n`, one of `2n` and `2n + 1`
    (∀ s : ℕ → ℕ, halve ∘ s = id ↔ ∀ n, s n = 2 * n ∨ s n = 2 * n + 1) ∧
    -- always the even number, always the odd number: two different right inverses
    (halve ∘ (fun n => 2 * n) = id ∧ halve ∘ (fun n => 2 * n + 1) = id ∧
      (fun n : ℕ => 2 * n) ≠ fun n => 2 * n + 1) ∧
    -- the even number for the `n` in `A`, the odd number for the others
    ∀ A : Set ℕ, ∃ s : ℕ → ℕ, halve ∘ s = id ∧
      (∀ n ∈ A, s n = 2 * n) ∧ ∀ n ∉ A, s n = 2 * n + 1 := by
  classical
  refine ⟨right_inverse_iff, ⟨(right_inverse_iff _).2 fun _ => Or.inl rfl,
    (right_inverse_iff _).2 fun _ => Or.inr rfl, fun e => absurd (congrFun e 0) (by decide)⟩,
    fun A => ?_⟩
  have h1 : ∀ n ∈ A, (if n ∈ A then 2 * n else 2 * n + 1) = 2 * n := fun n hn => by simp [hn]
  have h2 : ∀ n ∉ A, (if n ∈ A then 2 * n else 2 * n + 1) = 2 * n + 1 := fun n hn => by simp [hn]
  refine ⟨fun n => if n ∈ A then 2 * n else 2 * n + 1, (right_inverse_iff _).2 fun n => ?_, h1, h2⟩
  by_cases hn : n ∈ A
  · exact Or.inl (h1 n hn)
  · exact Or.inr (h2 n hn)

end Arche.Developments.TheWayBack.Claim2
