import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.Roots
noncomputable section

lemma square (q : ℍ) : q ^ 2 = -1 ↔ q.re = 0 ∧ ‖q‖ = 1 := by
  constructor
  · intro h
    have e := congrArg norm h
    rw [norm_pow, norm_neg, norm_one] at e
    have u : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
    have a : q * star q = 1 := by
      rw [self_mul_star, normSq_eq_norm_mul_self, u]; simp
    have b : q * (-q) = 1 := by rw [mul_neg, ← sq, h, neg_neg]
    exact ⟨star_eq_neg.mp (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [u]; norm_num))
      (a.trans b.symm)), u⟩
  · rintro ⟨h,u⟩
    have a := self_mul_star q
    rw [star_eq_neg.mpr h, mul_neg, normSq_eq_norm_mul_self, u] at a
    simp at a
    rw [sq]; exact neg_eq_iff_eq_neg.mp a

/-- x.geo.quaternions.roots.solution. Complete the square and compare evaluations. -/
theorem roots (q r s : ℍ) :
    (q^2 - 2*q + 5 = 0 ↔ ∃ u : ℍ, (u.re = 0 ∧ ‖u‖ = 1) ∧ q = 1 + 2*u) ∧
    (q^2 - (r+s)*q + r*s = (q-r)*(q-s) ↔ q*s = s*q) := by
  have two : (2 : ℍ) ≠ 0 := by
    intro h
    rw [← one_add_one_eq_two] at h
    have e := congrArg (fun x : ℍ => x.re) h
    change (1:ℝ) + 1 = 0 at e
    norm_num at e
  have four : (4 : ℍ) ≠ 0 := by rw [show (4 : ℍ) = 2*2 by norm_num]; exact mul_ne_zero two two
  have shift : q^2 - 2*q + 5 = (q-1)^2 + 4 := by noncomm_ring; rw [show (1 : ℍ) + 4 = 5 by norm_num]
  have scale (u : ℍ) : (1 + 2*u - 1)^2 + 4 = 4*(u^2+1) := by noncomm_ring; simp [add_comm]
  constructor
  · rw [shift]
    constructor
    · intro h
      let u := (2 : ℍ)⁻¹ * (q-1)
      have e : q = 1 + 2*u := by
        unfold u; rw [mul_inv_cancel_left₀ two]; abel
      rw [e, scale, mul_eq_zero] at h
      exact ⟨u, (square u).mp (eq_neg_of_add_eq_zero_left
        (h.resolve_left four)), e⟩
    · rintro ⟨u,hu,rfl⟩
      rw [scale, (square u).mpr hu]; simp
  · have diff : q^2 - (r+s)*q + r*s - (q-r)*(q-s) = q*s - s*q := by noncomm_ring
    rw [← sub_eq_zero, diff, sub_eq_zero]

open Polynomial

/-- x.geo.quaternions.roots.solution. Evaluation of the central indeterminate. -/
theorem evaluation (q r s : ℍ) :
    ((X - C r) * (X - C s)).eval q = (q-r)*(q-s) ↔ q*s = s*q := by
  have expand : (X - C r)*(X - C s) = X^2 - C (r+s)*X + C (r*s) := by
    rw [sub_mul,mul_sub,mul_sub,X_mul_C,map_add,map_mul,add_mul,sq]
    abel
  rw [expand,eval_add,eval_sub,eval_X_pow,eval_mul_X,eval_C,eval_C]
  exact (roots q r s).2

end
end Arche.Lessons.Quaternions.Roots