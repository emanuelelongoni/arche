import Mathlib
import Arche.Lessons.LieGroups.Products


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Coefficients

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

theorem other_order {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    let P := (1/2:ℝ) • (A^2) + A*B + (1/2:ℝ) • (B^2)
    let Q := (1/2:ℝ) • (B^2) + B*A + (1/2:ℝ) • (A^2)
    let W := (1/2:ℝ) • ((A+B)^2)
    Quad (fun h => exp (h • A)*exp (h • B)) (A+B) P ∧
    Quad (fun h => exp (h • B)*exp (h • A)) (B+A) Q ∧
    Quad (fun h => exp (h • (A+B))) (A+B) W ∧
    P-Q = A*B-B*A ∧ P-W = (1/2:ℝ) • (A*B-B*A) ∧ Q-W = (1/2:ℝ) • (B*A-A*B) ∧
    ((fun h : ℝ => exp (h • A)*exp (h • B) - exp (h • B)*exp (h • A) -
      h^2 • (A*B-B*A)) =O[𝓝 0] fun h => h^3) := by
  refine ⟨append (single A) (second A) B, append (single B) (second B) A,
    single (A+B), ?_, ?_, ?_, ?_⟩
  · abel
  · simp only [pow_two,add_mul,mul_add]; module
  · simp only [pow_two,add_mul,mul_add]; module
  · exact LieGroups.Products.difference A B

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap2.Coefficients
