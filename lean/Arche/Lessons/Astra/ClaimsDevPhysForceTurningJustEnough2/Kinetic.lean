import Mathlib
import Arche.Lessons.Astra.PhysForce1.Energy
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Kinetic
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem speeds {x v : ℝ} (h : 2/2*v^2 + x^2 = 10) :
    x ≠ 4 ∧ (x = 1 → |v| = 3) ∧ (x = 3 → |v| = 1) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · nlinarith [sq_nonneg v]
  · apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    rw [e] at h
    linarith
  · apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    rw [e] at h
    linarith

theorem spring {I : Set ℝ} {x v : ℝ → ℝ} (hi : Convex ℝ I) (h0 : 0 ∈ I)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (dv : ∀ t ∈ I, HasDerivWithinAt v (-x t) I t)
    (x0 : x 0 = 2) (v0 : v 0 = -3) :
    ∀ t ∈ I, 1/2*v t^2 + 1/2*x t^2 = 13/2 ∧ (x t = -2 → |v t| = 3) := by
  intro t ht
  have h := Arche.Lessons.Astra.PhysForce1.Energy.conserved hi (by norm_num : (0:ℝ) < 1)
    (V := fun z => 1/2*z^2) (D := fun z => z) dx (fun s hs => by simpa using dv s hs)
    (mapsTo_univ _ _) (fun z _ =>
      ((((hasDerivAt_id' z).pow 2).const_mul (1/2)).congr_deriv (by ring)).hasDerivWithinAt) ht h0
  rw [x0,v0] at h
  refine ⟨by linarith,fun e => ?_⟩
  apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  rw [e] at h
  linarith

/-- The second line fails. The inverted parabola supplies a genuine crossing. -/
theorem fault :
    (∀ (V : ℝ → ℝ) (b v : ℝ), 1/2*v^2 + V b = V b + 1 →
      v ≠ 0 ∧ (v = √2 ∨ v = -√2)) ∧
    ∃ (V x v : ℝ → ℝ), ContDiff ℝ 2 V ∧ deriv V 0 = 0 ∧
      (∀ s ≠ 0, V s < V 0) ∧ x 0 = 0 ∧ v 0 ≠ 0 ∧
      (∀ t < 0, x t < 0) ∧ (∀ t > 0, 0 < x t) ∧
      ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-deriv V (x t)) t ∧
        1/2*v t^2 + V (x t) = V 0 + 1 := by
  constructor
  · intro V b v h
    exact ⟨fun e => by rw [e] at h; linarith, sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [sq_sqrt (by norm_num)]; linarith)⟩
  let V : ℝ → ℝ := fun z => -(z^2)/2
  have d (s : ℝ) : deriv V s = -s :=
    ((((hasDerivAt_id' s).pow 2).neg.div_const 2).congr_deriv (by ring)).deriv
  refine ⟨V,fun t => √2*sinh t,fun t => √2*cosh t,by unfold V; fun_prop,
    by simp [d],fun s hs => by unfold V; nlinarith [sq_pos_of_ne_zero hs],
    by simp,by simp,fun t ht => mul_neg_of_pos_of_neg (by positivity) (sinh_neg_iff.mpr ht),
    fun t ht => mul_pos (by positivity) (sinh_pos_iff.mpr ht),fun t => ?_⟩
  refine ⟨(hasDerivAt_sinh t).const_mul _,by rw [d,neg_neg]; exact (hasDerivAt_cosh t).const_mul _,?_⟩
  unfold V
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num)]
  linarith [cosh_sq_sub_sinh_sq t]

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Kinetic
