import Arche.Lessons.Next.CxWaves.Localisation
import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Wave

open Arche.Lessons.Next.CxWaves Shift Localisation
open intervalIntegral
theorem certificate (g : ℝ → ℂ) (hg : Continuous g) (_hp : Function.Periodic g 1) :
    let f := fun x => (wave 1 x - 1) * g x
    (∀ n, coeff f n = coeff g (n-1) - coeff g n) ∧
    ∀ N : ℕ, partialSum N f 0 = coeff g (-N-1) - coeff g N := by
  intro f
  have eq (n : ℤ) : coeff f n = coeff g (n-1) - coeff g n := by
    unfold coeff
    rw [← integral_sub ((hg.mul (wave_continuous _)).intervalIntegrable _ _)
      ((hg.mul (wave_continuous _)).intervalIntegrable _ _)]
    apply integral_congr
    intro x _
    have a : wave (-(n-1)) x = wave 1 x * wave (-n) x := by
      unfold wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp [f]
    rw [a]
    ring
  refine ⟨eq, fun N => ?_⟩
  have b := Finset.sum_Ico_int_sub N (fun j => coeff g (j-1))
  simp only [add_sub_cancel_right] at b
  unfold partialSum
  simp only [eq, wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero,mul_one]
  rw [← Finset.Ico_insert_right (show -(N:ℤ) ≤ N by omega),Finset.sum_insert (by simp),b]
  abel
#check Function.Periodic.intervalIntegral_add_eq
#check intervalIntegral.norm_integral_le_of_norm_le_const
#check intervalIntegral.integral_comp_add_right
#check Complex.exp_neg_pi_mul_I
end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Wave
