import Mathlib
import Arche.Lessons.LieGroups.Derivative

noncomputable section
namespace Arche.Lessons.LieGroups.Heisenberg
open NormedSpace Arche.Lessons.LieGroups.Derivative

section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

lemma exp_add' {x y : R} (h : Commute x y) : exp (x + y) = exp x * exp y := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  exact exp_add_of_commute h

/-- Step 1. The series for `e^{t ad X}(Y)` stops after the linear term, as `(ad X)² Y = 0`. -/
lemma conjugate {X Y C : R} (hC : C = X * Y - Y * X) (hX : Commute X C) (t : ℝ) :
    exp (t • X) * Y * exp (-(t • X)) = Y + t • C := by
  rw [conjugation]
  have a1 : adL X Y = C := by rw [adL_apply, hC]
  have a2 : adL X C = 0 := by rw [adL_apply, hX.eq, sub_self]
  have zero (k : ℕ) : (adL X ^ (k + 2)) Y = 0 := by
    rw [pow_add, pow_two]
    change (adL X ^ k) (adL X (adL X Y)) = 0
    rw [a1, a2, map_zero]
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • adL X)).mapL
    (ContinuousLinearMap.apply ℝ R Y)
  have h' : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • t ^ k • (adL X ^ k) Y)
      (exp (t • adL X) Y) := by
    refine h.congr_fun fun k => ?_
    change _ = (k.factorial : ℝ)⁻¹ • ((t • adL X) ^ k) Y
    rw [smul_iter]
  refine h'.unique ?_
  have fin := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range 2)
    (f := fun k : ℕ => (k.factorial : ℝ)⁻¹ • t ^ k • (adL X ^ k) Y) fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hk))
      simp only [zero, smul_zero]
  convert fin using 1
  simp [Finset.sum_range_succ, a1]

/-- Step 2. Both sides, with a parameter, solve `F' = (X + Y + tC) F` and `F(0) = 1`. -/
theorem first {X Y C : R} (hC : C = X * Y - Y * X) (hX : Commute X C) (hY : Commute Y C) :
    exp X * exp Y = exp (X + Y + (1 / 2 : ℝ) • C) := by
  let F : ℝ → R := fun t => exp (t • X) * exp (t • Y)
  have dF (t : ℝ) : HasDerivAt F ((X + Y + t • C) * F t) t := by
    have d := (hasDerivAt_exp_smul_const' X t).mul (hasDerivAt_exp_smul_const' Y t)
    refine d.congr_deriv ?_
    have s : exp (t • X) * Y = (Y + t • C) * exp (t • X) := by
      rw [← conjugate hC hX t, mul_assoc _ (exp (-(t • X))), (inv_exp _).2, mul_one]
    change X * exp (t • X) * exp (t • Y) + exp (t • X) * (Y * exp (t • Y)) = _
    rw [← mul_assoc, s]
    change _ = (X + Y + t • C) * (exp (t • X) * exp (t • Y))
    noncomm_ring
  have comm : Commute (X + Y) C := hX.add_left hY
  -- the inverse of `G(t) = e^{t(X+Y)} e^{t²C/2}`
  let G : ℝ → R := fun t => exp (t • (X + Y)) * exp ((t ^ 2 / 2) • C)
  let I : ℝ → R := fun t => exp ((t ^ 2 / 2) • -C) * exp (t • -(X + Y))
  have dI (t : ℝ) : HasDerivAt I (-(I t * (X + Y + t • C))) t := by
    have q : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      refine this.congr_deriv ?_
      norm_num
    have a := (hasDerivAt_exp_smul_const (-C) (t ^ 2 / 2)).scomp t q
    have b := hasDerivAt_exp_smul_const (-(X + Y)) t
    refine (a.mul b).congr_deriv ?_
    have c1 : C * exp (t • -(X + Y)) = exp (t • -(X + Y)) * C := by
      let _ := NormedAlgebra.restrictScalars ℚ ℝ R
      exact ((comm.symm.neg_right).smul_right t).exp_right.eq
    change t • (exp ((t ^ 2 / 2) • -C) * -C) * exp (t • -(X + Y)) +
      exp ((t ^ 2 / 2) • -C) * (exp (t • -(X + Y)) * -(X + Y)) =
      -(exp ((t ^ 2 / 2) • -C) * exp (t • -(X + Y)) * (X + Y + t • C))
    rw [mul_add _ (X + Y), mul_smul_comm, smul_mul_assoc]
    have : exp ((t ^ 2 / 2) • -C) * -C * exp (t • -(X + Y)) =
        -(exp ((t ^ 2 / 2) • -C) * exp (t • -(X + Y)) * C) := by
      rw [mul_neg, neg_mul, mul_assoc, c1, mul_assoc]
    rw [this, smul_neg, mul_neg, mul_neg, ← mul_assoc]
    abel
  have GI (t : ℝ) : G t * I t = 1 := by
    change exp (t • (X + Y)) * exp ((t ^ 2 / 2) • C) *
      (exp ((t ^ 2 / 2) • -C) * exp (t • -(X + Y))) = 1
    rw [smul_neg, smul_neg, mul_assoc, ← mul_assoc (exp ((t ^ 2 / 2) • C)), (inv_exp _).1,
      one_mul, (inv_exp _).1]
  -- `(G⁻¹F)' = 0`
  have zero (t : ℝ) : HasDerivAt (fun t => I t * F t) 0 t := by
    refine ((dI t).mul (dF t)).congr_deriv ?_
    noncomm_ring
  have const := is_const_of_deriv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).deriv) 1 0
  have at0 : I 0 * F 0 = 1 := by simp [I, F]
  have FG : F 1 = G 1 := by
    calc F 1 = G 1 * (I 1 * F 1) := by rw [← mul_assoc, GI, one_mul]
      _ = G 1 := by rw [show I 1 * F 1 = 1 from const.trans at0, mul_one]
  have e : G 1 = exp (X + Y + (1 / 2 : ℝ) • C) := by
    rw [exp_add' (comm.smul_right _)]
    simp [G]
  rw [← e, ← FG]
  simp [F]

/-- Step 3. The second formula. -/
theorem second {X Y C : R} (hC : C = X * Y - Y * X) (hX : Commute X C) (hY : Commute Y C) :
    exp X * exp Y = exp C * (exp Y * exp X) := by
  have swap : exp Y * exp X = exp (X + Y - (1 / 2 : ℝ) • C) := by
    have h := first (X := Y) (Y := X) (C := -C) (by rw [hC]; abel) hY.neg_right hX.neg_right
    rw [h, smul_neg, ← sub_eq_add_neg, add_comm Y X]
  have c : Commute C (X + Y - (1 / 2 : ℝ) • C) :=
    (hX.symm.add_right hY.symm).sub_right ((Commute.refl C).smul_right _)
  rw [swap, ← exp_add' c, first hC hX hY]
  congr 1
  module

end Algebra

open scoped Matrix.Norms.Operator in
/-- x.grp.lie.heisenberg.solution. Both formulas for complex matrices. -/
theorem solution {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : Commute X (X * Y - Y * X)) (hY : Commute Y (X * Y - Y * X)) :
    exp X * exp Y = exp (X + Y + (1 / 2 : ℂ) • (X * Y - Y * X)) ∧
    exp X * exp Y = exp (X * Y - Y * X) * exp Y * exp X := by
  have e : (1 / 2 : ℂ) • (X * Y - Y * X) = (1 / 2 : ℝ) • (X * Y - Y * X) := by
    ext i j; simp
  rw [e]
  refine ⟨first rfl hX hY, ?_⟩
  rw [mul_assoc]
  exact second rfl hX hY

end Arche.Lessons.LieGroups.Heisenberg
