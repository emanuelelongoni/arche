import Mathlib
import Arche.Lessons.QSeries.Shared

namespace Arche.Lessons.QSeries.Gauss
open PowerSeries PowerSeries.WithPiTopology Finset Shared
open Arche.Lessons.Partitions.Recursion (E)
open Arche.Lessons.Partitions.TripleProduct (theta)
noncomputable section

lemma E_converges : Multipliable fun i : ℕ => 1 - (X : ℤ⟦X⟧)^(i+1) :=
  converge_sub _ fun i => by omega

/-- Step 1. The triple product at `z = -1` is `∏ (1 - q^m) ∏ (1 - q^(2m-1))`. -/
theorem squares :
    HasSum (fun n : ℤ => PowerSeries.C ((-1)^n.natAbs : ℤ) * X^(n.natAbs^2)) (E * O) := by
  have h := triple (-1 : ℤ⟦X⟧) (-1) (by simp) 1 0 (by decide)
  have product : (∏' i : ℕ, (1 + -1*(X : ℤ⟦X⟧)^(1*(2*i+1)+0))) *
      (∏' i : ℕ, (1 + -1*(X : ℤ⟦X⟧)^(1*(2*i+1)-0))) * ∏' i : ℕ, (1 - X^(2*1*(i+1))) = E * O := by
    have odd : ∏' i : ℕ, (1 + -1*(X : ℤ⟦X⟧)^(1*(2*i+1)+0)) = O := by
      unfold O; apply tprod_congr; intro i; ring
    have even : ∏' i : ℕ, (1 - (X : ℤ⟦X⟧)^(2*1*(i+1))) = E * D := by
      rw [← double]; apply tprod_congr; intro i; ring
    have odd' : ∏' i : ℕ, (1 + -1*(X : ℤ⟦X⟧)^(1*(2*i+1)-0)) = O := odd
    rw [odd, odd', even]
    linear_combination E * O * odd_distinct
  rw [product] at h
  convert h using 1
  funext n
  have e : n.toNat + (-n).toNat = n.natAbs := by omega
  have p : ((1:ℕ):ℤ)*n^2 + (0:ℕ)*n = ((n.natAbs^2 : ℕ) : ℤ) := by push_cast; rw [sq_abs]; ring
  rw [theta, ← pow_add, e, p, Int.toNat_natCast]
  simp

/-- Step 2. The triple product at `q^(1/2)` and `z = q^(1/2)`; the factor of the second product
at `m = 1` is `2`. -/
theorem triangles : HasSum (fun n : ℤ => (X : ℤ⟦X⟧)^tri n) (2 * (E * D * D)) := by
  have h := triangular (1 : ℤ) 1 (by simp)
  have terms : triTerm (1 : ℤ) 1 = fun n : ℤ => (X : ℤ⟦X⟧)^tri n := by
    funext n; simp [triTerm]
  have first : ∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^i) = 2 * D := by
    rw [tprod_eq_zero_mul' (plus _ fun i => by omega), D, pow_zero, one_add_one_eq_two]
  simp only [map_one, one_mul, terms, first] at h
  convert h using 1
  change _ = D * _ * E
  ring

/-- The terms for `n` and `-n-1` are equal, so half of the sum remains. -/
theorem half : HasSum (fun n : ℕ => (X : ℤ⟦X⟧)^(n*(n+1)/2)) (E * D * D) := by
  have h := triangles.nat_add_neg_add_one
  simp only [tri_symm, tri_nat, ← two_mul] at h
  have s : Summable fun n : ℕ => (X : ℤ⟦X⟧)^(n*(n+1)/2) := by
    apply summable_of_low
    intro i j hj
    have : i*2 ≤ i*(i+1) := by nlinarith
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have two : (2 : ℤ⟦X⟧) ≠ 0 := fun h => by
    simpa [map_ofNat] using congrArg constantCoeff h
  rw [← mul_left_cancel₀ two ((s.hasSum.mul_left 2).unique h)]
  exact s.hasSum

/-- nt.q-series.gauss.proof. Both formulas of Gauss, with convergence of the products of
quotients; `quot f g` is the power series `f/g`. -/
theorem gauss :
    (Multipliable (fun m : ℕ => quot (1 - X^(m+1)) (1 + X^(m+1))) ∧
      HasSum (fun n : ℤ => PowerSeries.C ((-1)^n.natAbs : ℤ) * X^(n.natAbs^2))
        (∏' m : ℕ, quot (1 - X^(m+1)) (1 + X^(m+1)))) ∧
    (Multipliable (fun m : ℕ => quot (1 - X^(2*m+2)) (1 - X^(2*m+1))) ∧
      HasSum (fun n : ℕ => (X : ℤ⟦X⟧)^(n*(n+1)/2))
        (∏' m : ℕ, quot (1 - X^(2*m+2)) (1 - X^(2*m+1)))) := by
  constructor
  · obtain ⟨m, p⟩ := tprod_quot E_converges 1 (fun i => i+1) (fun i => by omega)
    simp only [one_mul] at m p
    refine ⟨m, ?_⟩
    change _ * D = E at p
    -- Euler's theorem turns division by `D` into multiplication by `O`.
    rw [show (∏' m : ℕ, quot (1 - X^(m+1)) (1 + X^(m+1))) = E * O by
      linear_combination O * p - (∏' m : ℕ, quot (1 - X^(m+1)) (1 + X^(m+1))) * odd_distinct]
    exact squares
  · obtain ⟨m, p⟩ := tprod_quot (f := fun i : ℕ => 1 - (X : ℤ⟦X⟧)^(2*i+2))
      (converge_sub _ fun i => by omega) (-1) (fun i => 2*i+1) (fun i => by omega)
    simp only [neg_mul, one_mul, ← sub_eq_add_neg] at m p
    refine ⟨m, ?_⟩
    have p : _ * O = E * D := p.trans double
    rw [show (∏' m : ℕ, quot (1 - X^(2*m+2)) (1 - X^(2*m+1))) = E * D * D by
      linear_combination D * p -
        (∏' m : ℕ, quot (1 - X^(2*m+2)) (1 - X^(2*m+1))) * odd_distinct]
    exact half

end
end Arche.Lessons.QSeries.Gauss
