import Arche.Lessons.First.W2Sequences.Ends

set_option autoImplicit false

namespace Arche.Developments.NotYetRight.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.sequences.short-five.not-yet-right`, the problem
"Five in a row".
-/

open Function Arche.Lessons.First.W2Sequences.Ends

/-- The claim `m5`, for left modules over any ring. The upper row has the maps `d₁, …, d₄`, the lower
one `e₁, …, e₄`. A row with five modules is exact if it is so at the second, the third and the fourth. -/
theorem certificate {R A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [Ring R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅] [Module R A₅]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    [AddCommGroup B₄] [Module R B₄] [AddCommGroup B₅] [Module R B₅]
    (d₁ : A₁ →ₗ[R] A₂) (d₂ : A₂ →ₗ[R] A₃) (d₃ : A₃ →ₗ[R] A₄) (d₄ : A₄ →ₗ[R] A₅)
    (e₁ : B₁ →ₗ[R] B₂) (e₂ : B₂ →ₗ[R] B₃) (e₃ : B₃ →ₗ[R] B₄) (e₄ : B₄ →ₗ[R] B₅)
    (φ₁ : A₁ →ₗ[R] B₁) (φ₂ : A₂ →ₗ[R] B₂) (φ₃ : A₃ →ₗ[R] B₃) (φ₄ : A₄ →ₗ[R] B₄) (φ₅ : A₅ →ₗ[R] B₅)
    -- both rows are exact
    (upper : ExactAt d₁ d₂ ∧ ExactAt d₂ d₃ ∧ ExactAt d₃ d₄)
    (lower : ExactAt e₁ e₂ ∧ ExactAt e₂ e₃ ∧ ExactAt e₃ e₄)
    -- the four squares commute
    (s₁ : ∀ a, φ₂ (d₁ a) = e₁ (φ₁ a)) (s₂ : ∀ a, φ₃ (d₂ a) = e₂ (φ₂ a))
    (s₃ : ∀ a, φ₄ (d₃ a) = e₃ (φ₃ a)) (s₄ : ∀ a, φ₅ (d₄ a) = e₄ (φ₄ a)) :
    (Surjective φ₂ → Surjective φ₄ → Injective φ₅ → Surjective φ₃) ∧
    (Injective φ₂ → Injective φ₄ → Surjective φ₁ → Injective φ₃) := by
  constructor
  · intro h₂ h₄ h₅ b
    obtain ⟨a₄, ha₄⟩ := h₄ (e₃ b)
    -- the element of `A₄` comes from `A₃`
    have z : φ₅ (d₄ a₄) = 0 := by
      rw [s₄, ha₄]; exact (lower.2.2.mem_iff _).2 ⟨b, rfl⟩
    obtain ⟨a₃, rfl⟩ := (upper.2.2.mem_iff a₄).1 (h₅ (z.trans (map_zero φ₅).symm))
    -- the error comes from the left
    have w : e₃ (b - φ₃ a₃) = 0 := by rw [map_sub, ← s₃, ha₄, sub_self]
    obtain ⟨b₂, hb₂⟩ := (lower.2.1.mem_iff _).1 w
    obtain ⟨a₂, rfl⟩ := h₂ b₂
    exact ⟨a₃ + d₂ a₂, by rw [map_add, s₂, hb₂, add_sub_cancel]⟩
  · intro h₂ h₄ h₁
    rw [injective_iff_map_eq_zero]
    intro a₃ h
    have z : φ₄ (d₃ a₃) = 0 := by rw [s₃, h, map_zero]
    obtain ⟨a₂, rfl⟩ := (upper.2.1.mem_iff a₃).1 (h₄ (z.trans (map_zero φ₄).symm))
    rw [s₂] at h
    obtain ⟨b₁, hb₁⟩ := (lower.1.mem_iff _).1 h
    obtain ⟨a₁, rfl⟩ := h₁ b₁
    rw [← s₁] at hb₁
    exact (upper.1.mem_iff a₂).2 ⟨a₁, h₂ hb₁⟩

end Arche.Developments.NotYetRight.Claim5
