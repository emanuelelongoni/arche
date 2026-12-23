import Mathlib

namespace Arche.Lessons.LinearOde.Logarithm
open NormedSpace
open scoped Matrix.Norms.Operator NNReal

/-- ana.ode.logarithm.proof, step 1. In a commuting decomposition of a unit,
subtracting the nilpotent part leaves a unit. The residual factor is unipotent. -/
theorem splitUnit {R : Type*} [Ring R] {D N : R} (h : Commute D N)
    (hn : IsNilpotent N) (hm : IsUnit (D + N)) :
    ∃ U : Rˣ, (U : R) = D ∧ ∃ Z : R, IsNilpotent Z ∧ Commute D Z ∧ D * (1 + Z) = D + N := by
  obtain ⟨V,hV⟩ := hm
  have cv : Commute (V : R) N := by rw [hV]; exact h.add_left (Commute.refl N)
  have ci : Commute (↑V⁻¹ : R) N := cv.units_inv_left
  have nil : IsNilpotent ((↑V⁻¹ : R) * N) := by
    obtain ⟨k,hk⟩ := hn
    exact ⟨k, by rw [ci.mul_pow, hk, mul_zero]⟩
  have du : IsUnit D := by
    have unit := V.isUnit.mul nil.isUnit_one_sub
    rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hV, add_sub_cancel_right] at unit
    exact unit
  obtain ⟨U,hU⟩ := du
  have cu : Commute (U : R) N := hU.symm ▸ h
  have iu : Commute (↑U⁻¹ : R) N := cu.units_inv_left
  refine ⟨U,hU, (↑U⁻¹ : R) * N, ?_, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hn
    exact ⟨k, by rw [iu.mul_pow, hk, mul_zero]⟩
  · rw [← hU]
    exact (show Commute (U : R) (↑U⁻¹ : R) from by
      show (U : R) * ↑U⁻¹ = ↑U⁻¹ * U
      rw [Units.mul_inv, Units.inv_mul]).mul_right cu
  · rw [← hU, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]


variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

private lemma unique {A X Y : ℝ → M} {T s : ℝ}
    (hc : Continuous A) (hp : Function.Periodic A T) (ht : 0 < T)
    (hx : ∀ t, HasDerivAt X (A t * X t) t)
    (hy : ∀ t, HasDerivAt Y (A t * Y t) t)
    (he : X s = Y s) : X = Y := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (hp.isBounded_of_continuous ht.ne' hc)
  apply ODE_solution_unique_univ (K := C.toNNReal) (v := fun t x => A t * x)
    (s := fun _ => Set.univ) _ (fun t => ⟨hx t, trivial⟩) (fun t => ⟨hy t, trivial⟩) he
  intro t
  apply LipschitzWith.lipschitzOnWith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hC _ ⟨t,rfl⟩).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))

variable [IsArtinianRing Mᵐᵒᵖ]

/-- ana.ode.logarithm.proof, step 2. Right multiplication tests all columns at once. -/
theorem fundamental {A X : ℝ → M} {T : ℝ}
    (hc : Continuous A) (hp : Function.Periodic A T) (ht : 0 < T)
    (hx : ∀ t, HasDerivAt X (A t * X t) t) (h0 : X 0 = 1) :
    (∀ t, IsUnit (X t)) ∧ ∀ t, X (t + T) = X t * X T := by
  have right (B : M) (t : ℝ) :
      HasDerivAt (fun u => X u * B) (A t * (X t * B)) t := by
    simpa [mul_assoc] using (hx t).mul_const B
  constructor
  · intro t
    rw [IsArtinianRing.isUnit_iff_isLeftRegular]
    intro B C h
    have e := unique hc hp ht (right B) (right C) (s := t) h
    simpa [h0] using congrFun e 0
  · have shift (t : ℝ) : HasDerivAt (fun u => X (u + T)) (A t * X (t + T)) t := by
      simpa [Function.comp_def, hp t] using
        (hx (t + T)).scomp t ((hasDerivAt_id' t).add_const T)
    exact congrFun (unique hc hp ht shift (right (X T)) (s := 0) (by simp [h0]))

variable [CompleteSpace M] [NormedAlgebra ℚ M]

omit [IsArtinianRing Mᵐᵒᵖ] [NormedAlgebra ℝ M] in
private lemma cancel (B : M) : exp B * exp (-B) = 1 := by
  rw [← exp_add_of_commute (Commute.refl B).neg_right, add_neg_cancel, exp_zero]

/-- ana.ode.logarithm.proof, step 2. The periodicity condition for each candidate B. -/
theorem periodicFactor {A X : ℝ → M} {T : ℝ}
    (hc : Continuous A) (hp : Function.Periodic A T) (ht : 0 < T)
    (hx : ∀ t, HasDerivAt X (A t * X t) t) (h0 : X 0 = 1) (B : M) :
    ∃ Q : ℝ → M, (∀ t, IsUnit (Q t)) ∧ (∀ t, X t = Q t * exp (t • B)) ∧
      (Function.Periodic Q T ↔ exp (T • B) = X T) := by
  obtain ⟨hu,hs⟩ := fundamental hc hp ht hx h0
  let Q := fun t : ℝ => X t * exp (-(t • B))
  have fac (t : ℝ) : X t = Q t * exp (t • B) := by
    have e := cancel (-(t • B))
    rw [neg_neg] at e
    simp [Q, mul_assoc, e]
  refine ⟨Q, fun t => (hu t).mul (isUnit_exp _), fac, ?_⟩
  constructor
  · intro h
    have e := fac T
    rw [show Q T = 1 by simpa [Q,h0] using h 0, one_mul] at e
    exact e.symm
  · intro h t
    dsimp [Q]
    rw [hs, ← h, add_comm t T, add_smul, neg_add,
      exp_add_of_commute (((Commute.refl B).smul_left T).smul_right t).neg_left.neg_right,
      mul_assoc, ← mul_assoc (exp (T • B)), cancel, one_mul]

end Arche.Lessons.LinearOde.Logarithm
