import Arche.Lessons.Astra.AnaTilesCarleson1.Scale
import Arche.Lessons.Astra.AnaTilesCarleson1.Bounds

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Lower
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Decay
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms
open Arche.Lessons.Astra.AnaTilesCarleson1.Bounds
open Arche.Lessons.Astra.AnaTilesCarleson1.Scale
open scoped Classical


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def C (φ : Wave) := A φ * (4 * B)
theorem Cnn (φ : Wave) : 0 ≤ C φ :=
  mul_nonneg (Ann _) (mul_nonneg (by norm_num) Bnn)

theorem scale (φ : Wave) (h : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) {l : ℝ} (p : ∀ s ∈ U, s.I.len = l) (x : ℝ) :
    ∑ s ∈ U, ‖piece (packet φ) a s x‖ ≤ C φ * σ := by
  have st : Tree U t := fun _ hs => q _ (b hs)
  have f := mul_nonneg h.1 (Ann φ)
  calc
    _ ≤ ∑ s ∈ U, σ * A φ * bell s.I x :=
      Finset.sum_le_sum fun _ hs => point φ h (b hs) x
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (one_scale st p x) f).trans_eq (by unfold C;ring)

theorem selected (E : Set ℝ) (ξ : ℝ → ℝ) (φ : Wave) (a : Tile → ℂ) (U : Finset Tile)
    (x : ℝ) : sel (packet φ) a E ξ U x =
      ∑ s ∈ U with x ∈ active E ξ s, piece (packet φ) a s x := by
  classical
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by simp [Set.indicator]

/-- Step 6. At a fixed point all active lower tiles have one scale. -/
theorem lower (E : Set ℝ) (ξ : ℝ → ℝ) (φ : Wave) (h : Size T a σ) (q : Tree T t)
    (b : U ⊆ T) (p : ∀ s ∈ U, ¬High t s) (x : ℝ) :
    ‖sel (packet φ) a E ξ U x‖ ≤ C φ * σ := by
  classical
  rw [selected]
  let V := U.filter fun s => x ∈ active E ξ s
  have sub : V ⊆ U := Finset.filter_subset _ _
  rcases V.eq_empty_or_nonempty with z|⟨s,hs⟩
  · change ‖∑ s ∈ V, _‖ ≤ _
    rw [z,Finset.sum_empty,norm_zero]
    exact mul_nonneg (Cnn _) h.1
  have d (r) (hr : r ∈ V) := (Finset.mem_filter.mp hr).2.2
  have l (r) (hr : r ∈ V) : r.I.len = s.I.len := unique_scale (q _ (b (sub hr))) (p _ (sub hr))
    (q _ (b (sub hs))) (p _ (sub hs)) (d _ hr) (d _ hs)
  exact (norm_sum_le _ _).trans (scale φ h q (sub.trans b) l x)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Lower

