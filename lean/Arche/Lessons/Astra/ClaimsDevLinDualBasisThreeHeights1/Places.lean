import Arche.Developments.ThreeHeights.Claim2
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinDualBasisThreeHeights1.Places

open Polynomial Arche.Developments.ThreeHeights.Claim2

def Exact (a b u w : ℝ) := ∀ p : ℝ[X], p.natDegree ≤ 2 →
  u * p.eval a + w * p.eval b = ∫ x in (0:ℝ)..1, p.eval x

lemma moments (a b u w : ℝ) : Exact a b u w ↔
    u+w = 1 ∧ u*a+w*b = 1/2 ∧ u*a^2+w*b^2 = 1/3 := by
  constructor
  · intro h
    have i := h 1 (by simp)
    have j := h X (by simp)
    have k := h (X^2) (by simp)
    rw [integral_eq_rule (by simp)] at i j k
    simp only [eval_one,eval_X,eval_pow] at i j k
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨i,j,k⟩ p hp
    have h : p.natDegree < 3 := by omega
    rw [integral_eq_sum h]
    simp only [eval_eq_sum_range' h, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    linear_combination p.coeff 0 * i + p.coeff 1 * j + p.coeff 2 * k

lemma test (a b : ℝ) : (∫ x in (0:ℝ)..1, (x-a)*(x-b)) = 1/3 - (a+b)/2 + a*b := by
  have h := integral_eq_rule (p := (X-C a)*(X-C b)) (by compute_degree)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  rw [h]
  ring

lemma iff_zero (a b : ℝ) : (∃ u w, Exact a b u w) ↔
    (∫ x in (0:ℝ)..1, (x-a)*(x-b)) = 0 := by
  rw [test]
  constructor
  · rintro ⟨u,w,h⟩
    obtain ⟨i,j,k⟩ := (moments _ _ _ _).mp h
    linear_combination -a*b*i + (a+b)*j - k
  · intro h
    have ne : a-b ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e] at h
      nlinarith [sq_nonneg (b-1/2)]
    refine ⟨(1/2-b)/(a-b),(a-1/2)/(a-b),(moments _ _ _ _).mpr ⟨?_,?_,?_⟩⟩
    · field_simp; ring
    · field_simp; ring
    · rw [show (1/3:ℝ) = (a+b)/2-a*b by linarith]
      field_simp
      ring

theorem certificate :
    (∀ a b : ℝ, (∃ u w, Exact a b u w) ↔ (∫ x in (0:ℝ)..1, (x-a)*(x-b)) = 0) ∧
    (∀ u w, Exact 0 (2/3) u w ↔ u = 1/4 ∧ w = 3/4) ∧
    (∀ a, ¬ ∃ u w, Exact a a u w) := by
  refine ⟨iff_zero,?_,?_⟩
  · intro u w
    rw [moments]
    constructor
    · rintro ⟨i,j,_⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨rfl,rfl⟩
      norm_num
  · intro a
    rw [iff_zero,test]
    nlinarith [sq_nonneg (a-1/2)]

end Arche.Lessons.Astra.ClaimsDevLinDualBasisThreeHeights1.Places
