import Arche.Lessons.Astra.AnaTilesCarleson1.Bounds

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Basic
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {h f : Sig}
theorem meas (he : MeasurableSet E) (r : Measurable ξ) (ω : D) : MeasurableSet (region E ξ ω) :=
  he.inter (r measurableSet_Ico)
theorem switch (he : MeasurableSet E) (r : Measurable ξ) (s : Tile) :
    MeasurableSet (active E ξ s) := meas he r _

theorem mod_cont (a : ℝ) : Continuous (cis a) :=
  (continuous_subtypeVal.comp Real.continuous_fourierChar).comp (continuous_const.mul continuous_id)

theorem packet_cont (φ : Wave) (s : Tile) : Continuous (packet φ s) :=
  (continuous_const.mul (φ.continuous.comp
    ((continuous_id.sub continuous_const).div_const _))).mul (mod_cont _)

theorem packet_int (φ : Wave) (s : Tile) : Integrable (packet φ s) := by
  apply (((bell_int s.I).const_mul (A φ)).const_mul (Real.sqrt s.I.len)⁻¹).mono'
    (packet_cont φ s).aestronglyMeasurable
  exact Eventually.of_forall (normalized φ s)

theorem piece_int (φ : Wave) (a : Tile → ℂ) (s : Tile) : Integrable (piece (packet φ) a s) :=
  (packet_int φ s).const_mul _

theorem selected_int (φ : Wave) (a : Tile → ℂ) (he : MeasurableSet E) (r : Measurable ξ)
    (s : Tile) : Integrable ((active E ξ s).indicator (piece (packet φ) a s)) :=
  (piece_int φ a s).indicator (switch he r s)

theorem sum_int (φ : Wave) (a : Tile → ℂ) (he : MeasurableSet E) (r : Measurable ξ)
    (T : Finset Tile) : Integrable (sel (packet φ) a E ξ T) :=
  integrable_finsetSum _ (fun s _ => selected_int φ a he r s)

/-- Step 1, with any uniform upper bound for the extra decay factor
on the integration set. -/
theorem one (φ : Wave) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (p : s ∈ T)
    {Y : Set ℝ} (hy : MeasurableSet Y) {w : ℝ} (hw : 0 ≤ w)
    (bound : ∀ x ∈ Y, 1/(slow s.I x)^10 ≤ w) :
    (∫ x in Y, ‖(active E ξ s).indicator (piece (packet φ) a s) x‖) ≤
      σ * A φ * s.I.len * w * m := by
  let c := σ * A φ * s.I.len * w
  have b := h.1
  have d := Ann φ
  have e := pos s.I
  have cp : 0 ≤ c := by unfold c;positivity
  have sub : Y ∩ active E ξ s ⊆ region E ξ s.ω := fun _ hx =>
    ⟨hx.2.1,high _ hx.2.2⟩
  have ident (x : ℝ) :
      ‖(active E ξ s).indicator (piece (packet φ) a s) x‖ =
      (active E ξ s).indicator (fun z => ‖piece (packet φ) a s z‖) x := by
    by_cases q : x ∈ active E ξ s <;> simp [q]
  simp_rw [ident]
  rw [setIntegral_indicator (switch he r s)]
  calc
    _ ≤ ∫ x in Y ∩ active E ξ s, c * weight s.I x := by
      apply setIntegral_mono_on (piece_int φ a s).norm.integrableOn
        ((weight_int _).const_mul c).integrableOn (hy.inter (switch he r s))
      intro x hx
      exact (single φ h p x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (bound x hx.1) (by positivity)) (weight_pos _ _).le)
    _ ≤ c * m := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (?_ : (∫ x in Y ∩ active E ξ s, weight s.I x) ≤ m) cp
      exact (setIntegral_mono_set (weight_int _).integrableOn
        (Eventually.of_forall fun _ => (weight_pos _ _).le) (Eventually.of_forall sub)).trans
        (q.2 s p s (reflex _))
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Basic

