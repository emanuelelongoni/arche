import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevPhysObserversFreeFallBelowDecks1.Flight

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def stays (u w c : V) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ r : ℝ, (t • u + t^2 • c) - t • w = r • c

lemma shift (u w c : V) (t : ℝ) :
    (t • u + t^2 • c) - t • w = t • (u-w) + t^2 • c := by
  rw [smul_sub]
  abel

lemma criterion (u w c : V) : stays u w c ↔ ∃ r : ℝ, u-w = r • c := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h 1 zero_le_one
    rw [shift, one_smul, one_pow, one_smul] at hr
    exact ⟨r-1, by rw [sub_smul, one_smul, ← hr, add_sub_cancel_right]⟩
  · rintro ⟨r, hr⟩ t _
    exact ⟨t*r+t^2, by rw [shift, hr, add_smul, mul_smul]⟩

theorem certificate :
    (∀ u w c : V, c ≠ 0 →
      (∀ t : ℝ, (t • u + t^2 • c) - t • w = t • (u-w) + t^2 • c) ∧
      (stays u w c ↔ ∃ r : ℝ, u-w = r • c)) ∧
    (∀ u₁ u₂ w₁ d : ℝ, d < 0 →
      (stays (u₁,u₂) (w₁,0) (0,d) ↔ w₁ = u₁)) := by
  refine ⟨fun u w c _ => ⟨shift u w c, criterion u w c⟩, ?_⟩
  intro u₁ u₂ w₁ d hd
  rw [criterion]
  constructor
  · rintro ⟨r, hr⟩
    exact (sub_eq_zero.mp (by simpa using congrArg Prod.fst hr : u₁-w₁ = 0)).symm
  · rintro rfl
    exact ⟨u₂/d, by ext <;> simp [div_mul_cancel₀ _ hd.ne]⟩

end Arche.Lessons.Astra.ClaimsDevPhysObserversFreeFallBelowDecks1.Flight
