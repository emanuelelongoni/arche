import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.dimension.equal.two-for-one`,
stated in the pause on `p + p' = q`.

The claim holds over every field, whatever its characteristic: the derivative lowers the degree of
every polynomial other than 0, also where it lowers it by more than one.
-/

open Polynomial

variable {K : Type*} [Field K]

/-- If `p` is not 0, then `p + p'` has the same degree as `p`. -/
theorem degree_add_derivative {p : K[X]} (hp : p ≠ 0) :
    (p + derivative p).degree = p.degree :=
  degree_add_eq_left_of_degree_lt (degree_derivative_lt hp)

/-- If `p + p' = 0`, then `p = 0`. -/
theorem eq_zero {p : K[X]} (h : p + derivative p = 0) : p = 0 := by
  by_contra hp
  have hd := degree_add_derivative hp
  rw [h, degree_zero] at hd
  exact hp (degree_eq_bot.1 hd.symm)

/-- There is a solution: if `p` solves the equation for `q'`, then `q - p` solves it for `q`. -/
theorem exists_solution (n : ℕ) :
    ∀ q : K[X], q.natDegree ≤ n → ∃ p : K[X], p + derivative p = q := by
  induction n with
  | zero =>
    intro q hq
    exact ⟨q, by rw [derivative_of_natDegree_zero (Nat.le_zero.1 hq), add_zero]⟩
  | succ n ih =>
    intro q hq
    obtain ⟨p, hp⟩ := ih (derivative q) (by have := natDegree_derivative_le q; omega)
    refine ⟨q - p, ?_⟩
    rw [derivative_sub, ← hp]
    abel

/-- The claim `m2`, over every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- for every `q` there is exactly one `p` with `p + p' = q`
    (∀ q : K[X], ∃! p : K[X], p + derivative p = q) ∧
    -- if `p` is not 0, then `p + p'` is not 0 and has the same degree as `p`
    (∀ p : K[X], p ≠ 0 →
      p + derivative p ≠ 0 ∧ (p + derivative p).natDegree = p.natDegree) := by
  refine ⟨fun q => ?_, fun p hp => ⟨fun h => hp (eq_zero h),
    natDegree_eq_of_degree_eq (degree_add_derivative hp)⟩⟩
  obtain ⟨p, hp⟩ := exists_solution q.natDegree q le_rfl
  refine ⟨p, hp, fun r hr => ?_⟩
  have hr' : r + derivative r = q := hr
  refine sub_eq_zero.1 (eq_zero ?_)
  rw [derivative_sub, sub_add_sub_comm, hr', hp, sub_self]

end Arche.Developments.TwoForOne.Claim2
