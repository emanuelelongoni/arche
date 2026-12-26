import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation1.OneStep
open Finset Real
noncomputable section

/-- Step 2. Unroll the recursion before replacing its geometric
factor by an exponential. -/
lemma geometric (q ε : ℝ) (hq : 1 < q) (E : ℕ → ℝ) (N : ℕ)
    (step : ∀ k < N, E (k+1) ≤ q * E k + ε) (k : ℕ) (hk : k ≤ N) :
    E k ≤ q^k * E 0 + ε * ((q^k-1)/(q-1)) := by
  have bound : E k ≤ q^k * E 0 + ε * ∑ j ∈ range k, q^j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step k hk
      apply h.trans
      apply (add_le_add_left (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ q)) ε).trans
      rw [sum_range_succ',pow_succ]
      simp_rw [pow_succ',←mul_sum]
      exact le_of_eq (by ring)
  rwa [geom_sum_eq (ne_of_gt hq)] at bound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Step 1, for one pair of updates with perturbations on both sides. -/
lemma step (h L : ℝ) (hh : 0 < h) (φ : V → V) (x w d r : V)
    (lip : ‖φ x - φ w‖ ≤ L * ‖x - w‖) :
    ‖(x + h • φ x + d) - (w + h • φ w + r)‖ ≤
      (1+h*L)*‖x-w‖ + (‖d‖ + ‖r‖) := by
  rw [show (x + h • φ x + d) - (w + h • φ w + r) =
    (x-w + h • (φ x - φ w)) + (d-r) by rw [smul_sub]; abel]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (norm_sub_le _ _)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hh.le]
  linarith [mul_le_mul_of_nonneg_left lip hh.le]

/-- A positive grid step is arbitrary, so T = Nh can be chosen freely.
Both real and complex spaces have the required real scalar action.
The exponent may be any real number. -/
theorem certificate {N : ℕ} {h L C p ρ : ℝ} (hh : 0 < h) (hL : 0 < L)
    (φ : ℕ → V → V) (y z d r : ℕ → V)
    (lip : ∀ k < N, ∀ x w, ‖φ k x - φ k w‖ ≤ L * ‖x-w‖)
    (hy : ∀ k < N, y (k+1) = y k + h • φ k (y k) + d k)
    (hz : ∀ k < N, z (k+1) = z k + h • φ k (z k) + r k)
    (hd : ∀ k < N, ‖d k‖ ≤ C*h^(p+1))
    (hr : ∀ k < N, ‖r k‖ ≤ ρ) (k : ℕ) (hk : k ≤ N) :
    ‖y k-z k‖ ≤ exp (L*(k*h)) * ‖y 0-z 0‖ + (exp (L*(k*h))-1)/L * (C*h^p+ρ/h) := by
  by_cases hn : N = 0
  · have : k = 0 := by omega
    simp [this]
  let ε := C*h^(p+1)+ρ
  have hε : 0 ≤ ε := (add_nonneg (norm_nonneg (d 0)) (norm_nonneg (r 0))).trans
    (add_le_add (hd 0 (by omega)) (hr 0 (by omega)))
  have factor : (1+h*L)^k ≤ exp (L*(k*h)) := by
    rw [show L*(k*h) = k*(h*L) by ring,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h*L)]) _
  have g := geometric (1+h*L) ε (by nlinarith) (fun j => ‖y j-z j‖) N
    (fun j hj => by
      rw [hy j hj,hz j hj]
      exact (step h L hh _ _ _ _ _ (lip j hj _ _)).trans
        (add_le_add le_rfl (add_le_add (hd j hj) (hr j hj)))) k hk
  apply g.trans
  refine add_le_add (mul_le_mul_of_nonneg_right factor (norm_nonneg _)) ?_
  rw [add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_sub_right factor 1) (by positivity : 0 ≤ h*L)) hε).trans_eq
  unfold ε
  rw [Real.rpow_add hh,Real.rpow_one]
  field_simp

end
end Arche.Lessons.Astra.AnaStepsComputation1.OneStep
