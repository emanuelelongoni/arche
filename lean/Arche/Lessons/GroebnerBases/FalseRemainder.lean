import Mathlib

namespace Arche.Lessons.GroebnerBases.FalseRemainder

open MonomialOrder MvPolynomial
variable (K : Type*) [Field K]
abbrev R := MvPolynomial (Fin 2) K
noncomputable section
def x : R K := X 0
def y : R K := X 1
def g₁ := x K * y K + 1
def g₂ := y K ^ 2 - 1
def f := x K * y K ^ 2 - x K
def r := -x K - y K
abbrev a : Fin 2 →₀ ℕ := Finsupp.single 0 1
abbrev b : Fin 2 →₀ ℕ := Finsupp.single 1 1

private lemma first (m : MonomialOrder (Fin 2)) :
    m.degree (g₁ K) = a+b ∧ m.degree (g₂ K) = b+b := by
  have dx : m.degree (x K) = a := degree_X
  have dy : m.degree (y K) = b := degree_X
  have h₁ : m.degree (x K * y K) = a+b := by
    rw [degree_mul (by simp [x]) (by simp [y]), dx, dy]
  have h₂ : m.degree (y K ^ 2) = b+b := by
    rw [sq, degree_mul (by simp [y]) (by simp [y]), dy]
  constructor
  · unfold g₁
    refine (degree_add_of_lt ?_).trans h₁
    rw [degree_one,h₁]
    apply m.toSyn_strictMono
    exact lt_of_le_of_ne bot_le (by intro h; simpa [a,b] using DFunLike.congr_fun h 0)
  · unfold g₂
    refine (degree_sub_of_lt ?_).trans h₂
    rw [degree_one,h₂]
    apply m.toSyn_strictMono
    exact lt_of_le_of_ne bot_le (by intro h; simpa [b] using DFunLike.congr_fun h 1)

private lemma tail : r K ≠ 0 ∧ ∀ c ∈ (r K).support, ¬ a+b ≤ c ∧ ¬ b+b ≤ c := by
  classical
  have formula (c : Fin 2 →₀ ℕ) :
      (r K).coeff c = -(if a = c then 1 else 0) - (if b = c then 1 else 0) := by
    simp [r,x,y,X,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_neg,
      coeff_monomial,a,b,eq_comm]
  have hba : b ≠ a := by
    intro h
    simpa [a,b] using DFunLike.congr_fun h 0
  constructor
  · intro h
    have hc := formula a
    simp [h,hba] at hc
  intro c hc
  have hn := mem_support_iff.mp hc
  rw [formula] at hn
  by_cases ha : a = c
  · subst c
    constructor <;> intro h <;> simpa [a,b] using h 1
  by_cases hb : b = c
  · subst c
    exact ⟨fun h => by simpa [a,b] using h 0, fun h => by simpa [b] using h 1⟩
  simp [ha,hb] at hn

/-- ring.groebner.false-remainder.witness -/
theorem certify :
    let m : MonomialOrder (Fin 2) := degLex
    f K = x K * g₂ K + 0 ∧ f K = y K * g₁ K + 0 * g₂ K + r K ∧
    f K ∈ Ideal.span {g₁ K, g₂ K} ∧ r K ≠ 0 ∧
    m.degree (g₁ K) = a+b ∧ m.degree (g₂ K) = b+b ∧
    m.degree (x K * g₂ K) = m.degree (f K) ∧
    m.degree (y K * g₁ K) = m.degree (f K) ∧
    ∀ c ∈ (r K).support, ¬ m.degree (g₁ K) ≤ c ∧ ¬ m.degree (g₂ K) ≤ c := by
  intro m
  have he : f K = x K * g₂ K := by unfold f g₂; ring
  obtain ⟨h₁,h₂⟩ := first K m
  have n₁ : g₁ K ≠ 0 := by
    intro h
    rw [h,degree_zero] at h₁
    simpa [a,b] using DFunLike.congr_fun h₁ 0
  have n₂ : g₂ K ≠ 0 := by
    intro h
    rw [h,degree_zero] at h₂
    simpa [b] using DFunLike.congr_fun h₂ 1
  refine ⟨by rw [he,add_zero], by unfold f g₁ r; ring, ?_, (tail K).1,h₁,h₂,
    by rw [he], ?_, by rw [h₁,h₂]; exact (tail K).2⟩
  · rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [he,degree_mul (by simp [y]) n₁, degree_mul (by simp [x]) n₂,h₁,h₂]
    unfold x y
    rw [degree_X,degree_X]
    unfold a b
    ac_rfl
end

end Arche.Lessons.GroebnerBases.FalseRemainder
