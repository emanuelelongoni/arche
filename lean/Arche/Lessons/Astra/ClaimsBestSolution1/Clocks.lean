import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Clocks
noncomputable section

abbrev Maps (n : ℕ) := Zsqrtd (-1) →+* ZMod n
abbrev Roots (n : ℕ) := {r : ZMod n // r^2 = -1}

def translate (n : ℕ) : Roots n ≃ Maps n :=
  (Equiv.subtypeEquiv (Equiv.refl _) (by intro r; simp [pow_two])).trans
    (Zsqrtd.lift (d := -1))

lemma count (n : ℕ) [NeZero n] :
    Nat.card (Maps n) = Fintype.card (Roots n) :=
  (Nat.card_congr (translate n).symm).trans Nat.card_eq_fintype_card

set_option maxHeartbeats 1000000 in
theorem clocks :
    (∀ n, ∃ e : Roots n ≃ Maps n, ∀ r z, e r z = z.re + z.im * (r : ZMod n)) ∧
    Nat.card (Maps 5) = 2 ∧ Nat.card (Maps 10) = 2 ∧
    Nat.card (Maps 7) = 0 ∧ Nat.card (Maps 65) = 4 := by
  refine ⟨fun n => ⟨translate n, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  all_goals rw [count]; decide +kernel

end
end Arche.Lessons.Astra.ClaimsBestSolution1.Clocks
