import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.free.rank.how-many`, stated in the opening.
The pair `(i, n)` with `i : Fin 2` is the number `n` in the copy `i` of the natural numbers.
-/

/-- The claim `m1`. -/
theorem certificate :
    ∃ f : Fin 2 × ℕ → ℕ, (∀ n, f (0, n) = 2 * n) ∧ (∀ n, f (1, n) = 2 * n + 1) ∧ Function.Bijective f := by
  refine ⟨fun x => 2 * x.2 + x.1, fun n => rfl, fun n => rfl, ?_, fun k => ?_⟩
  · rintro ⟨i, n⟩ ⟨j, m⟩ h
    have h' : 2 * n + (i : ℕ) = 2 * m + j := h
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (by dsimp only; omega)
  · exact ⟨(⟨k % 2, Nat.mod_lt _ two_pos⟩, k / 2), Nat.div_add_mod k 2⟩

end Arche.Developments.HowMany.Claim1
