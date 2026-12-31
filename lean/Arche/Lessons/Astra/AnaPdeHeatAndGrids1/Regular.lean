import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}

abbrev Sm (m : ℝ → ℝ) := ContDiff ℝ ∞ m

theorem diff (h : Sm m) (r : ℝ) : HasDerivAt m (deriv m r) r :=
  (h.differentiable (by simp) r).hasDerivAt

theorem smD (h : Sm m) : Sm (deriv m) := (contDiff_infty_iff_deriv.mp h).2

theorem df_pos (i) : 0 < df i := by unfold df; positivity

theorem df_two (i : ℕ) : df (i+2) = (i+2:ℝ) * df i := by
  simp [df]

theorem dim_cases (hn : 2 ≤ n) :
    (n=2 * N n + 3 ∧ Odd n) ∨ (n=2 * N n + 2 ∧ ¬Odd n) := by
  unfold N
  rw [Nat.odd_iff]
  omega

theorem smMix (a : ℝ) (hw : Sm w) (hp : Sm φ) (h : Sm m) :
    Sm (mix a w φ m) := by
  apply ContDiff.parametric_integral isCompact_Icc Subset.rfl (measure_Icc_lt_top.ne)
  unfold Function.uncurry
  unfold Sm at *
  fun_prop

theorem mixD (a : ℝ) (hw : Sm w) (hp : Sm φ) (h : Sm m) :
    deriv (mix a w φ m) = mix a (fun s => w s * φ s) φ (deriv m) := by
  let F (r s : ℝ) := w s * m (r * φ s)
  have f : ContDiff ℝ ∞ (uncurry F) := by
    unfold F Function.uncurry;unfold Sm at *;fun_prop
  funext r
  have d := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (x₀ := r) (μ := volume)
    (f := F) univ_mem isCompact_Icc measure_Icc_lt_top.ne (Subset.rfl : Icc 0 a ⊆ _)
    ((f.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn)
  have sm : ContDiff ℝ 1 (uncurry (fun s r => F r s)) :=
    (f.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp (contDiff_snd.prodMk contDiff_fst)
  have ct : Continuous (fun s => fderiv ℝ (fun x => F x s) r) :=
    (sm.fderiv contDiff_const (by simp : (0:ℕ∞ω)+1 ≤ 1)).continuous
  change deriv (fun r => ∫ s in Icc (0:ℝ) a, F r s) r = _
  rw [deriv, d.fderiv,ContinuousLinearMap.integral_apply
    (ct.continuousOn.integrableOn_compact isCompact_Icc)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  change deriv (fun x => w s * m (x * φ s)) r = _
  erw [(((diff h _).comp r ((hasDerivAt_id' r).mul_const (φ s))).const_mul (w s)).deriv]
  ring

theorem smBase (n) (h : Sm m) : Sm (base n m) := by
  unfold base
  split
  · exact h
  · exact smMix _ (by unfold Sm;fun_prop) (by unfold Sm;fun_prop) h

def raise (k : ℕ) (m : ℝ → ℝ) (r : ℝ) :=
  (2*(k:ℝ)+3) * m r + r * deriv m r

theorem smRaise (k) (h : Sm m) : Sm (raise k m) :=
  (contDiff_const.mul h).add (contDiff_id.mul (smD h))

theorem smCore (k : ℕ) (h : Sm m) : Sm (core k m) := by
  induction k generalizing m with
  | zero => exact contDiff_id.mul h
  | succ k ih => exact ih (smRaise k h)

theorem smL (n) (h : Sm m) : Sm (L n m) :=
  (smCore _ (smBase n h)).div_const _

theorem smA (n) (h : Sm m) : Sm (A n m) :=
  (smD (smD h)).add (contDiff_const.mul
    (smMix _ contDiff_const contDiff_id (smD (smD h))))

theorem lower_congr {f g : ℝ → ℝ} (j : ℕ) (h : f =ᶠ[𝓝 r] g) :
    lower^[j] f =ᶠ[𝓝 r] lower^[j] g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ih.deriv.div (EventuallyEq.refl _ _)

theorem core_eq (k : ℕ) (h : Sm m) (hr : 0 < r) :
    lower^[k] (fun y => y^(2*k+1)*m y) r = core k m r := by
  induction k generalizing m with
  | zero => simp [core]
  | succ k ih =>
    rw [iterate_succ_apply]
    have eq : lower (fun y => y^(2*(k+1)+1) * m y) =ᶠ[𝓝 r]
        fun y => y^(2*k+1)*raise k m y := by
      filter_upwards [Ioi_mem_nhds hr] with y (hy : 0 < y)
      have hd := ((hasDerivAt_pow (2*(k+1)+1) y).mul (diff h y)).deriv
      unfold Shared.lower raise
      erw [hd]
      simp only [show 2*(k+1)+1=2*k+3 by omega]
      push_cast
      rw [show 2*k+3=2*k+1+2 by omega,show 2*k+2=2*k+1+1 by omega,pow_add y (2*k+1) 2,
        pow_succ y (2*k+1)]
      field_simp
    exact (lower_congr k eq).eq_of_nhds.trans (ih (smRaise k h))
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular

