import Arche.Lessons.FourierSeries.Parseval
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Lengths
open Arche.Lessons.FourierSeries Bessel Fejer Parseval
open scoped Real

theorem geometric (f : F) (h : ∀ n : ℤ, a f n = (1/2 : ℂ)^n.natAbs) :
    ‖L f‖ ^ 2 = 5/3 ∧ ‖L (f - poly (band 1) (a f))‖ ^ 2 = 1/6 := by
  have sq (n : ℤ) : ‖a f n‖ ^ 2 = (1/4 : ℝ)^n.natAbs := by
    rw [h,norm_pow,pow_right_comm]
    norm_num [norm_div]
  have g : HasSum (fun n : ℕ => (1/4 : ℝ)^(n+1)) (1/3) := by
    simp_rw [pow_succ]
    convert (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num)).mul_right (1/4) using 1
    norm_num
  have s : HasSum (fun i => ‖a f i‖ ^ 2) (1/3 + ‖a f 0‖ ^ 2 + 1/3) := by
    apply HasSum.of_add_one_of_neg_add_one <;> simpa only [sq, Int.natAbs_neg, show ∀ n : ℕ, ((n:ℤ)+1).natAbs = n+1 by intro n; omega] using g
  have val := (show HasSum _ (‖L f‖ ^ 2) from correlationEnergy f).unique s
  norm_num [sq] at val
  refine ⟨val, ?_⟩
  rw [squares,val,show band 1 = {-1,0,1} by decide]
  norm_num [sq]

theorem product (f g : F) (h : ∀ n : ℤ, a f n = (1/2 : ℂ)^n.natAbs)
    (hg : ∀ x : ℝ, g x = 1 + 4 * (Real.cos (2*π*x) : ℂ)) :
    (∫ x : ℝ in 0..1, f x * g x) = 3 := by
  let u := fun (n : ℤ) (x : ℝ) => (e (-n) x) * f x
  have uval (n : ℤ) : (∫ x in (0:ℝ)..1, u n x) = (1/2 : ℂ)^n.natAbs := by
    simpa [a,AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,u,e] using h n
  have cont (n : ℤ) : Continuous (u n) := by unfold u; fun_prop
  have eq (x : ℝ) : f x * g x = u 0 x + 2 * (u 1 x + u (-1) x) := by
    rw [hg]
    simp only [u,e,AddCircle.fourier_coe_apply]
    norm_num [Complex.ofReal_cos,Complex.cos]
    ring_nf
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((cont 0).intervalIntegrable _ _)
    ((show Continuous (fun x => 2 * (u 1 x + u (-1) x)) from continuous_const.mul ((cont 1).add (cont (-1)))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((cont 1).intervalIntegrable _ _) ((cont (-1)).intervalIntegrable _ _)]
  norm_num [uval]
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Lengths

