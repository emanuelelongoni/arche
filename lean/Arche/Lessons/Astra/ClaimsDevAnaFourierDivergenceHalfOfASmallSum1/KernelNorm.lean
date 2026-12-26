import Arche.Lessons.FourierPointwise.FejerPolynomials
import Arche.Lessons.FourierSeries.Divergence
open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.FejerPolynomials
open scoped Real Topology
open MeasureTheory Filter Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.KernelNorm
open Arche.Lessons.FourierSeries

def mass (n : ℕ) := ∫ t in (-(1/2):ℝ)..(1/2), |D n t|

lemma same (n : ℕ) : mass n = Divergence.mass n := by
  unfold mass Divergence.mass
  rw [neg_div]
  apply intervalIntegral.integral_congr
  intro t _
  change |D n t| = |Divergence.D n t|
  rw [D, Divergence.coeD,Finset.mul_sum]
  apply congrArg (fun x : ℝ => |1+x|)
  exact Finset.sum_congr rfl fun k _ => by ring_nf

lemma atZero {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1) (n : ℕ) :
    S f n 0 = ∫ t in (-(1/2):ℝ)..(1/2), f (-t) * D n t := by
  have e := (per_cont hp hc).conv (Finset.Icc (-(n:ℤ)) n) (fun _ => 1) 0
  simpa only [S,one_mul, ← D_waves,zero_sub] using e

def sizes (n : ℕ) : Set ℝ := {v | ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ v = ‖S f n 0‖}

theorem sharp (n : ℕ) :
    IsLUB (sizes n) (mass n) ∧ 4/π^2 * H n ≤ mass n := by
  refine ⟨⟨?_,?_⟩,by rw [same]; exact Divergence.lower n⟩
  · rintro v ⟨f,hc,hp,hb,rfl⟩
    rw [atZero hc hp]
    unfold mass
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
    intro t _
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  · intro b hb
    rw [same]
    by_contra! h
    obtain ⟨g,hg,test⟩ := Divergence.test n (half_pos (sub_pos.mpr h))
    let f : ℝ → ℂ := fun t => g (t : Divergence.A)
    have hc : Continuous f := by unfold f; fun_prop
    have hp : Function.Periodic f 1 := fun t => by simp [f]
    have eq : S f n 0 = Divergence.S g n := by
      simp only [S, wave_at,mul_one,pair,Divergence.S]
      simp only [← bridge (fun x : Divergence.A => (g x : ℂ)), f]
      simp [add_comm]
    have mem : ‖S f n 0‖ ∈ sizes n := by
      refine ⟨f,hc,hp,fun x => ?_,rfl⟩
      rw [show f x = (g (x : Divergence.A) : ℂ) from rfl, Complex.norm_real]
      exact (g.norm_le zero_le_one).mp hg _
    have e := hb mem
    rw [eq,Divergence.representation,Complex.norm_real,Real.norm_eq_abs] at e
    linarith [le_abs_self (Divergence.L n g)]

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.KernelNorm
