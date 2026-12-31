import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Formula
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}

theorem sin_subst (j : ℕ) (m : ℝ → ℝ) (hr : 0 < r) :
    (∫ ρ in (0:ℝ)..r, ρ^j * m ρ / Real.sqrt (r^2 - ρ^2)) =
      r^j * mix (π/2) (fun s => Real.sin s ^ j) Real.sin m r := by
  let f (s : ℝ) := r * Real.sin s
  let D (s : ℝ) := r * Real.cos s
  let g (ρ : ℝ) := ρ^j * m ρ / Real.sqrt (r^2 - ρ^2)
  have hc : Continuous f := by unfold f;fun_prop
  have hp := Real.pi_div_two_pos
  have d (s) : HasDerivAt f (D s) s := (Real.hasDerivAt_sin s).const_mul r
  have pos (s) (hs : s ∈ Ioo (0:ℝ) (π/2)) : 0 < D s :=
    mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1],hs.2⟩)
  have change := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := π/2) (g := g) hc.continuousOn (fun s _ => d s)
    (fun s hs => (pos s (by simpa [min_eq_left hp.le,max_eq_right hp.le] using hs)).le)
  rw [show f 0 = 0 by simp [f],show f (π/2) = r by simp [f]] at change
  change (∫ ρ in (0:ℝ)..r, g ρ) = _
  rw [← change,intervalIntegral.integral_of_le hp.le,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    mix,← integral_const_mul,← setIntegral_congr_set Ioo_ae_eq_Icc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have root : Real.sqrt (r^2 - f s^2) = D s := by
    rw [show r^2 - f s^2 = D s ^ 2 by
      unfold f D; rw [mul_pow,mul_pow,Real.cos_sq']; ring]
    exact Real.sqrt_sq (pos s hs).le
  simp only [comp_apply,g,root,div_mul_cancel₀ _ (pos s hs).ne']
  simp only [f,mul_pow]
  ring

theorem raw (hn : 2 ≤ n) (m : ℝ → ℝ) (hr : 0 < r) :
    G n m r = r^(2*N n+1)*base n m r := by
  unfold G base
  rcases dim_cases hn with ⟨a,b⟩|⟨a,b⟩
  · rw [ite_eq_left b,ite_eq_left b,show n-2=2*N n+1 by omega]
  · rw [ite_eq_right b,ite_eq_right b,sin_subst _ _ hr,show n-1=2*N n+1 by omega]

theorem literal (hn : 2 ≤ n) (h : Sm m) (hr : 0 < r) :
    L n m r = lower^[N n] (G n m) r / df (n-2) := by
  have eq : G n m =ᶠ[𝓝 r] fun y => y^(2*N n+1)*base n m y :=
    Eventually.mono (Ioi_mem_nhds hr) fun _ d => raw hn _ d
  rw [(lower_congr (N n) eq).eq_of_nhds,core_eq _ (smBase n h) hr];rfl
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Formula

