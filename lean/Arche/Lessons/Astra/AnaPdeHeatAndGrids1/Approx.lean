import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Approx
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}
variable {F H : ℕ → ℝ → ℝ} {R : ℝ}

def evalP (p : Polynomial ℝ) (x : ℝ) := p.eval x

theorem polySm (p : Polynomial ℝ) : Sm (evalP p) := by
  simpa using! p.contDiff_aeval (𝕜 := ℝ) ∞

theorem anti (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, ∀ x : ℝ, evalP q x = ∫ s in (0:ℝ)..x, evalP p s := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    obtain ⟨P,hP⟩ := u
    obtain ⟨Q,hQ⟩ := v
    refine ⟨P+Q,fun x => ?_⟩
    have e (p q : Polynomial ℝ) (s) : evalP (p+q) s = evalP p s + evalP q s :=
      Polynomial.eval_add
    simp only [e,hP,hQ,intervalIntegral.integral_add ((polySm p).continuous.intervalIntegrable _ _)
      ((polySm q).continuous.intervalIntegrable _ _)]
  | monomial i a =>
    refine ⟨Polynomial.monomial (i+1) (a / ((i:ℝ)+1)),fun x => ?_⟩
    simp only [evalP,Polynomial.eval_monomial,intervalIntegral.integral_const_mul,
      integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    ring

theorem polynomial_primitive (p : Polynomial ℝ) (d : ℝ) :
    ∃ q : Polynomial ℝ, (∀ x, evalP q x = d + ∫ s in (0:ℝ)..x, evalP p s) ∧
      deriv (evalP q) = evalP p := by
  obtain ⟨P,hP⟩ := anti p
  let q := Polynomial.C d + P
  have t (x : ℝ) : evalP q x = d + ∫ s in (0:ℝ)..x, evalP p s := by
    rw [← hP];simp [q,evalP]
  refine ⟨q,t,?_⟩
  have cv := (polySm p).continuous
  funext x
  rw [funext t]
  exact ((intervalIntegral.integral_hasDerivAt_right (a := 0)
    (cv.intervalIntegrable _ _) cv.stronglyMeasurable.stronglyMeasurableAtFilter
    cv.continuousAt).const_add d).deriv

/-- Approximate the highest derivative, and take successive primitives
with the correct constants of integration. -/
theorem approximate (h : Sm m) (r : 0 ≤ R) (k : ℕ) :
    ∃ p : ℕ → Polynomial ℝ, Jets R k (fun j => evalP (p j)) m := by
  induction k generalizing m with
  | zero =>
    choose p hp using fun j : ℕ => exists_polynomial_near_of_continuousOn (-R) R m
      h.continuous.continuousOn (1 / ((j:ℝ)+1)) (by positivity)
    refine ⟨p,?_⟩
    change UC R _ _
    intro ε he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
      with j hj x hx
    exact (hp j x (abs_le.mp hx)).le.trans (le_of_lt hj)
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (smD h)
    choose q hq dq using fun j => polynomial_primitive (p j) (m 0)
    refine ⟨q,?_,?_⟩
    · apply bound r (val hp)
      intro j δ hd d x hx
      have main := (smD h).continuous
      have eq := intervalIntegral.integral_deriv_eq_sub
        (fun s _ => (diff h s).differentiableAt) (main.intervalIntegrable 0 x)
      have est : ‖∫ s in (0:ℝ)..x, evalP (p j) s - deriv m s‖ ≤ δ * |x-0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [Real.norm_eq_abs]
        exact d s (abs_le.mpr (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-R) R by simp [r])
          (abs_le.mp hx) (uIoc_subset_uIcc hs)))
      rw [intervalIntegral.integral_sub ((polySm _).continuous.intervalIntegrable _ _)
        (main.intervalIntegrable _ _),eq,Real.norm_eq_abs,sub_zero] at est
      rw [hq]
      rw [show ∀ z : ℝ, m 0 + z - m x = z - (m x - m 0) by intro;ring,mul_comm R δ]
      exact est.trans (mul_le_mul_of_nonneg_left hx hd.le)
    · simpa only [dq] using hp
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Approx

