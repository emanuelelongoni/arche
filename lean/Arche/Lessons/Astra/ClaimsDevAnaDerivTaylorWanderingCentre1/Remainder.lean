import Mathlib
import Arche.Developments.WanderingCentre.Claim2

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre1.Remainder

open Polynomial Nat Arche.Developments.WanderingCentre.Claim2

theorem certificate (f : ℝ[X]) (a : ℝ) (n : ℕ) :
    (f %ₘ ((X - C a)^(n+1)) =
      ∑ k ∈ Finset.range (n+1), C (iteratedDeriv k (fun x => f.eval x) a / k !) * (X-C a)^k) ∧
    f %ₘ ((X-C a)^(0+1)) = C (f.eval a) := by
  let q := (X - C a)^(n+1)
  have deg : q.natDegree = n+1 := by simp [q, natDegree_pow]
  have ne : q ≠ 1 := by intro h; simp [h] at deg
  have low := natDegree_modByMonic_lt f ((monic_X_sub_C a).pow (n+1)) ne
  rw [deg] at low
  refine ⟨?_, by simp⟩
  refine (Arche.Developments.WanderingCentre.Claim2.certificate (fun x => f.eval x) n a).2.1
    (f %ₘ q) (Nat.le_of_lt_succ low) ?_ |>.2.1
  intro k hk
  rw [step_eq,step_eq]
  have eq := congrArg (fun p : ℝ[X] => (taylor a p).coeff k) (modByMonic_add_div f q)
  simp only [map_add,coeff_add,taylor_mul] at eq
  have tq : taylor a q = X^(n+1) := by simp [q,taylor_pow]
  rw [tq,coeff_X_pow_mul',ite_eq_right (by omega),add_zero] at eq
  rw [eq]

end Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre1.Remainder
