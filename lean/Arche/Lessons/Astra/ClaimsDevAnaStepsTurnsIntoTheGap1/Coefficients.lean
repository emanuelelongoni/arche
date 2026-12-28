import Mathlib
import Arche.Lessons.LieGroups.Products


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Coefficients

open NormedSpace Filter Asymptotics LieGroups.Products
open scoped Matrix.Norms.Operator Topology
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def Quad (f : ℝ → R) (L Q : R) :=
  (fun h : ℝ => f h - 1 - h • L - h^2 • Q) =O[𝓝 0] fun h => h^3

variable [CompleteSpace R]

lemma single (A : R) : Quad (fun h => exp (h • A)) A ((1/2:ℝ) • (A^2)) := by
  have H := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 3
  have t : Tendsto (fun s : ℝ => s • A) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => s • A := by fun_prop
    simpa using hc.tendsto 0
  have e : (fun s : ℝ => ‖s • A‖ ^ 3) =O[𝓝 0] fun s => s ^ 3 := by
    simp_rw [norm_smul, mul_pow]
    exact IsBigO.of_bound (‖A‖ ^ 3) (Eventually.of_forall fun s => by
      rw [norm_mul, mul_comm, norm_pow ‖A‖, norm_norm, norm_pow, norm_pow, norm_norm])
  refine ((H.comp_tendsto t).trans e).congr_left fun s => ?_
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial, smul_pow, smul_smul]
  module

lemma append {f : ℝ → R} {A Q : R} (hq : Quad f A Q)
    (hs : (fun h => f h - 1 - h • A) =O[𝓝 0] fun h => h^2) (B : R) :
    Quad (fun h => f h * exp (h • B)) (A+B) (Q + A*B + (1/2:ℝ) • (B^2)) := by
  have lin : (fun s : ℝ => s • A) =O[𝓝 0] fun s => s :=
    IsBigO.of_bound ‖A‖ (Eventually.of_forall fun s => by rw [norm_smul, mul_comm])
  have a := (hs.mul (first B)).congr_right fun s => (pow_succ s 2).symm
  have b := (lin.mul (second B)).congr_right fun s => (pow_succ' s 2).symm
  unfold Quad at *
  have singleB := single B
  unfold Quad at singleB
  refine (((hq.add singleB).add a).add b).congr_left fun s => ?_
  simp only [smul_add]
  rw [show s^2 • (A*B) = (s • A)*(s • B) by rw [smul_mul_smul_comm, sq]]
  noncomm_ring

theorem certificate {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Quad (fun h => exp (h • A)*exp (h • B)) (A+B)
      ((1/2:ℝ) • (A^2) + A*B + (1/2:ℝ) • (B^2)) ∧
    Quad (fun h => exp (h • (A+B))) (A+B)
      ((1/2:ℝ) • (A^2 + A*B + B*A + B^2)) ∧
    Quad (fun h => exp ((h/2) • A)*exp (h • B)*exp ((h/2) • A)) (A+B)
      ((1/2:ℝ) • ((A+B)^2)) := by
  refine ⟨append (single A) (second A) B, ?_, ?_⟩
  · rw [show A^2 + A*B + B*A + B^2 = (A+B)^2 by noncomm_ring]
    exact single (A+B)
  let C := (1/2:ℝ) • A
  have hs : (fun h : ℝ => exp (h • C)*exp (h • B) - 1 - h • (C+B)) =O[𝓝 0] fun h => h^2 := by
    refine ((sumStep C B).add (second (C+B))).congr_left fun h => ?_
    rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel]
    rfl
  have q := append (append (single C) (second C) B) hs C
  have hl : C+B+C = A+B := by unfold C; module
  have hc : (1/2:ℝ) • (C^2) + C*B + (1/2:ℝ) • (B^2) + (C+B)*C + (1/2:ℝ) • (C^2) =
      (1/2:ℝ) • ((A+B)^2) := by
    unfold C
    simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [hl, hc] at q
  simpa only [C, smul_smul, div_eq_mul_inv, one_mul] using! q

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Coefficients
