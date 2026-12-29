import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

theorem poly_zero (h : Continuous m) (zero : ∀ j, moment B m j = 0)
    (p : Polynomial ℝ) : (∫ s in Icc (0:ℝ) B, m s * p.eval (s^2)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    have int (p : Polynomial ℝ) : IntegrableOn (fun s => m s * p.eval (s^2)) (Icc 0 B) :=
      (h.mul (p.continuous.comp (continuous_id.pow 2))).continuousOn.integrableOn_compact
        isCompact_Icc
    simp only [Polynomial.eval_add,mul_add,integral_add (int p) (int q),a,b,add_zero]
  | monomial j a =>
    calc
      _ = a * moment B m j := by
        rw [moment,← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro s _
        simp only [Polynomial.eval_monomial,pow_mul];ring
      _ = 0 := by rw [zero,mul_zero]

/-- Approximate m(√s) on [0,B²]. Thus all its even moments detect
a continuous density, including at the endpoints. -/
theorem moments_zero (hb : 0 < B) (h : Continuous m) (zero : ∀ j, moment B m j = 0) :
    ∀ x ∈ Icc 0 B, m x = 0 := by
  let μ := volume.restrict (Icc (0:ℝ) B)
  have hc : Continuous (fun s => m s * m s) := h.mul h
  have int : Integrable (fun s => m s * m s) μ :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have pos : 0 ≤ (fun s => m s * m s) := fun s => mul_self_nonneg _
  have small : (∫ s, m s * m s ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg pos)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 B) h.continuousOn
    apply le_of_forall_pos_le_add
    intro ε he
    let C := |M| * μ.real univ
    have cp : 0 < C+1 := by unfold C; positivity
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 (B^2) (fun s => m (Real.sqrt s))
      (h.comp Real.continuous_sqrt).continuousOn _ (div_pos he cp)
    have i : Integrable (fun s => m s * p.eval (s^2)) μ :=
      (h.mul (p.continuous.comp (continuous_id.pow 2))).continuousOn.integrableOn_compact
        isCompact_Icc
    have est : ∀ᵐ s ∂μ, ‖m s*m s - m s * p.eval (s^2)‖ ≤ |M| * (ε/(C+1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have q := hp (s^2) ⟨sq_nonneg _,pow_le_pow_left₀ hs.1 hs.2 _⟩
      rw [Real.sqrt_sq hs.1,abs_sub_comm] at q
      rw [← mul_sub,norm_mul]
      exact mul_le_mul ((hM s hs).trans (le_abs_self _)) q.le (norm_nonneg _) (abs_nonneg _)
    have b := norm_integral_le_of_norm_le_const est
    rw [integral_sub int i,show (∫ s, m s*p.eval (s^2) ∂μ) = 0 from poly_zero h zero p,
      sub_zero,Real.norm_eq_abs] at b
    refine (le_abs_self _).trans (b.trans ?_)
    rw [zero_add,show |M| * (ε/(C+1)) * μ.real univ = (C*ε)/(C+1) by unfold C;ring,
      div_le_iff₀ cp];nlinarith
  have eq := Measure.eqOn_Icc_of_ae_eq volume hb.ne
    ((integral_eq_zero_iff_of_nonneg pos int).mp small) hc.continuousOn continuousOn_const
  intro x hx
  exact mul_self_eq_zero.mp (eq hx)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments

