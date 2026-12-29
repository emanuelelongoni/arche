import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Quiet

theorem go_on (z : ℕ → ℝ) (h₀ : z 0 = 0) (h₁ : z 1 = 1)
    (h : ∀ k, z (k+2) = 3*z (k+1) - 2*z k) :
    z 2 = 3 ∧ z 3 = 7 ∧ z 4 = 15 ∧ (∀ k, z k = 2^k - 1) ∧
    (∀ w : ℂ, w^2 - 3*w + 2 = (w-1)*(w-2)) ∧
    IsGreatest {w : ℝ | w^2 - 3*w + 2 = 0} 2 := by
  have formula (k : ℕ) : z k = 2^k - 1 := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num [h₀]
    | one => norm_num [h₁]
    | more k hk hk' => rw [h, hk, hk', pow_add, pow_succ]; ring
  refine ⟨by norm_num [formula], by norm_num [formula], by norm_num [formula],
    formula, fun w => by ring, by norm_num, ?_⟩
  intro w hw
  change w^2 - 3*w + 2 = 0 at hw
  have hf : (w-1)*(w-2) = 0 := by linarith
  rcases mul_eq_zero.mp hf with h | h <;> linarith

def Bounded {K : Type*} [NormedAddCommGroup K] (z : ℕ → K) :=
  ∃ M : ℝ, ∀ k, ‖z k‖ ≤ M

lemma noGrowth {K : Type*} [NormedAddCommGroup K] (z : ℕ → K)
    (h : ∀ k, ‖z (k+2)‖ ≤ max ‖z k‖ ‖z (k+1)‖) : Bounded z := by
  refine ⟨max ‖z 0‖ ‖z 1‖, ?_⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact le_max_left _ _
  | one => exact le_max_right _ _
  | more k hk hk' => exact (h k).trans (max_le hk hk')

theorem which_stay_bounded (K : Type*) [RCLike K] :
    (∀ z : ℕ → K, (∀ k, z (k+2) = z k) → Bounded z) ∧
    ((∀ k : ℕ, ((k+2 : ℕ) : K) = 2*((k+1 : ℕ) : K) - k) ∧ ¬ Bounded (fun k : ℕ => (k : K))) ∧
    (∀ z : ℕ → K, (∀ k, z (k+2) = z (k+1)) → Bounded z) ∧
    (∀ z : ℕ → K, (∀ k, z (k+2) = (1/2)*z (k+1) + (1/2)*z k) → Bounded z) ∧
    ((∀ k : ℕ, (3 : K)^(k+2) = 2*3^(k+1) + 3*3^k) ∧ ¬ Bounded (fun k : ℕ => (3 : K)^k)) ∧
    (∀ w : ℂ, w^2 - 1 = (w-1)*(w+1) ∧ w^2 - 2*w + 1 = (w-1)^2 ∧
      w^2 - w = (w-1)*w ∧ w^2 - w/2 - 1/2 = (w-1)*(w+1/2) ∧
      w^2 - 2*w - 3 = (w-3)*(w+1)) := by
  refine ⟨fun z hz => noGrowth z ?_, ⟨?_,?_⟩, fun z hz => noGrowth z ?_,
    fun z hz => noGrowth z ?_, ⟨?_,?_⟩, fun w => ?_⟩
  · intro k
    rw [hz]
    exact le_max_left _ _
  · intro k
    push_cast
    ring
  · rintro ⟨M,h⟩
    obtain ⟨k,hk⟩ := exists_nat_gt M
    exact hk.not_ge (by simpa using h k)
  · intro k
    rw [hz]
    exact le_max_right _ _
  · intro k
    rw [hz]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_div,norm_one]
    norm_num
    rcases le_total ‖z k‖ ‖z (k+1)‖ with h | h
    · right; linarith
    · left; linarith
  · intro k
    rw [pow_add,pow_succ]
    ring
  · rintro ⟨M,h⟩
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 3)
    apply hk.not_ge
    have := h k
    rw [norm_pow] at this
    norm_num at this
    exact this
  · exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Quiet
