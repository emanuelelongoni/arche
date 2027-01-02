import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Sequence
theorem recurrence {K : Type*} [Field K] [CharZero K] (a : ℕ → K)
    (h0 : a 0 = 1) (h1 : a 1 = 6)
    (h : ∀ j, a (j+2) = 4*a (j+1) - 4*a j) :
    (∀ j : ℕ, a j = (1 + 2*(j:K))*2^j) ∧ a 5 = 352 ∧
    ∀ α β : K, (∀ j : ℕ, a j = (α + β*(j:K))*2^j) ↔ α = 1 ∧ β = 2 := by
  have form (j : ℕ) : a j = (1 + 2*(j:K))*2^j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => norm_num [h1]
    | more j hj hk =>
      rw [h,hk,hj]
      push_cast
      ring
  refine ⟨form,by rw [form]; norm_num,fun α β => ⟨fun e => ?_,?_⟩⟩
  · have u := e 0
    have v := e 1
    norm_num [h0,h1] at u v
    exact ⟨u.symm,by linear_combination u - v / 2⟩
  · rintro ⟨rfl,rfl⟩
    exact form
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Sequence
