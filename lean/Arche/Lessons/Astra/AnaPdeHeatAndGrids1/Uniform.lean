import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}
variable {F H : ℕ → ℝ → ℝ} {R : ℝ}

def UC (R : ℝ) (F : ℕ → ℝ → ℝ) (m : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : ℝ, |x| ≤ R → |F j x - m x| ≤ ε

theorem point (h : UC R F m) (x : ℝ) (hx : |x| ≤ R) :
    Tendsto (fun j => F j x) atTop (𝓝 (m x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε/2) (half_pos he)] with j hj
  rw [Real.dist_eq]
  exact (hj x hx).trans_lt (half_lt_self he)

theorem bound {B : ℝ} (hb : 0 ≤ B) (h : UC R F m)
    (test : ∀ j (δ : ℝ), 0 < δ → (∀ x, |x| ≤ R → |F j x - m x| ≤ δ) →
      ∀ x, |x| ≤ R → |H j x - l x| ≤ B * δ) : UC R H l := by
  intro ε he
  have pos : 0 < B+1 := by positivity
  filter_upwards [h _ (div_pos he pos)] with j hj x hx
  refine (test j _ (div_pos he pos) hj x hx).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ pos]
  nlinarith

theorem sumUC (h : UC R F m) (g : UC R H l) :
    UC R (fun j x => F j x+H j x) (fun x => m x+l x) := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with j a b x hx
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (a x hx) (b x hx)).trans (le_of_eq (add_halves ε)))

theorem multUC (h : UC R F m) (c : ℝ) :
    UC R (fun j x => c*F j x) (fun x => c*m x) := by
  apply bound (abs_nonneg c) h
  intro j δ _ d x hx
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (d x hx) (abs_nonneg c)

theorem varUC (h : UC R F m) (r : 0 ≤ R) :
    UC R (fun j x => x*F j x) (fun x => x*m x) := by
  apply bound r h
  intro j δ _ d x hx
  rw [← mul_sub,abs_mul]
  exact mul_le_mul hx (d x hx) (abs_nonneg _) r

theorem negUC (h : UC R F m) : UC R (fun j x => F j (-x)) (fun x => m (-x)) := by
  intro ε he
  filter_upwards [h ε he] with j hj x hx
  exact hj (-x) (by rwa [abs_neg])

theorem mixUC (h : UC R F m) (u : ∀ j, Sm (F j)) (v : Sm m)
    (hw : Sm w) (hp : Sm φ) (le : ∀ s ∈ Icc 0 a, |φ s| ≤ 1) :
    UC R (fun j => mix a w φ (F j)) (mix a w φ m) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 a) hw.continuous.continuousOn
  let μ := volume.restrict (Icc (0:ℝ) a)
  have bd : 0 ≤ |B| * μ.real univ := by positivity
  apply bound bd h
  intro j δ hd d x hx
  have int {f : ℝ → ℝ} (g : Sm f) :
      Integrable (fun s => w s * f (x * φ s)) μ :=
    (hw.continuous.mul (g.continuous.comp (continuous_const.mul hp.continuous))).continuousOn.integrableOn_compact
      isCompact_Icc
  have est : ∀ᵐ s ∂μ, ‖w s * F j (x*φ s) - w s * m (x*φ s)‖ ≤ |B| * δ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (F j _ - _)]
    exact mul_le_mul ((hB s hs).trans (le_abs_self _)) (d _ (by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (le s hs)).trans hx))
      (abs_nonneg _) (abs_nonneg _)
  unfold mix
  rw [← integral_sub (int (u j)) (int v),← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const est).trans (by exact le_of_eq (by ring))
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform

