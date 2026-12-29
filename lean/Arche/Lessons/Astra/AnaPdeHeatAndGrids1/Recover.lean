import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Recover
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Moments


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}
variable {x : E n} {R t₁ t₂ : ℝ} {f g : E n → ℝ}

theorem recover [NeZero n] (hb : 0 < B) (cut : ‖x‖+R ≤ B) (u : ContDiff ℝ ∞ f)
    (p : Supported R f) (zero : ∀ j, moment B (wt f x) j = 0) : ∀ s, mean f x s = 0 := by
  have d := moments_zero hb (wtC u x) zero
  have pos (s : ℝ) (hs : 0 < s) : mean f x s = 0 := by
    rcases le_or_gt s B with h|h
    · exact (mul_eq_zero.mp (d s ⟨hs.le,h⟩)).resolve_left (pow_ne_zero _ hs.ne')
    exact mean_off p x (cut.trans_lt h)
  have e : EqOn (mean f x) (fun _ => 0) {0}ᶜ := by
    intro s hs
    rcases lt_or_gt_of_ne (show s ≠ 0 from hs) with h|h
    · rw [← Surface.even u.continuous x s];exact pos _ (neg_pos.mpr h)
    exact pos _ h
  exact fun s => e.closure (sliceT (smMean u) x).continuous continuous_const
    (dense_compl_singleton (0:ℝ) s)

theorem degenerate [NeZero n] (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g)
    (p : Supported R f) (d : Supported R g) (a : R ≤ 0) (x : E n) (c t : ℝ) :
    wave c f g x t = 0 := by
  rw [nonzero_radius u.continuous p a,nonzero_radius v.continuous d a]
  simp [wave,dt,Wzero]

theorem odd_silence [NeZero n] (hn : 2 ≤ n) (o : Odd n) (hc : 0 < c)
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) (p : Supported R f) (d : Supported R g)
    (x : E n) (hR : ‖x‖+R < c*t) : wave c f g x t = 0 := by
  rcases le_or_gt R 0 with a|a
  · exact degenerate u v p d a x c t
  exact odd_wave hn o hc u v p d x (pos_of_mul_pos_right
    ((add_pos_of_nonneg_of_pos (norm_nonneg _) a).trans hR) hc.le) hR

/-- Part (c), with equality allowed at the left endpoint. -/
theorem silence [NeZero n] (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c)
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) (p : Supported R f) (d : Supported R g)
    (ht : t₁ < t₂) (lo : ‖x‖+R ≤ c*t₁) (quiet : ∀ t ∈ Ioo t₁ t₂, wave c f g x t = 0) :
    ∀ t, wave c f g x t = 0 := by
  rcases le_or_gt R 0 with a|a
  · exact degenerate u v p d a x c
  have hb := add_pos_of_nonneg_of_pos (norm_nonneg x) a
  obtain ⟨q,r⟩ := lost hn e hc hb le_rfl u v p d ht lo quiet
  exact all_quiet f g x c (recover hb le_rfl u p q) (recover hb le_rfl v d r)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Recover

