import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Extract
import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Entropy

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {Λ : ℝ} {a : ℕ → ℝ} {U : ℕ → Field}
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Extract

def entropy (f : State) (u : Field) : Prop :=
  ∀ k φ, Test Upper φ → (∀ p, 0 ≤ φ p) →
    0 ≤ pair Upper (fun p => |u p-k|) (fun p => q f (u p) k) φ

def initial (w : State) (u : Field) : Prop :=
  ∃ S : Set ℝ, volume S = 0 ∧ ∀ R > 0,
    Tendsto (fun t => D R (slice u t) w) (𝓝[Ioi 0 \ S] 0) (𝓝 0)

def between (w : State) (u : Field) : Prop :=
  ∀ a b : ℝ, (∀ x, a ≤ w x ∧ w x ≤ b) → ∀ᵐ p ∂volume.restrict Upper, a ≤ u p ∧ u p ≤ b

def approaches (f : State) (L : ℝ) (w : State) (u : Field) : Prop :=
  ∀ R > 0, ∀ T > 0, Tendsto (fun τ => distBox R T (game f L w τ) u) (𝓝[>] 0) (𝓝 0)

lemma solution (hu : Data M u) (he : entropy f u) (hi : initial w u) :
    IsEntropySolution f w u := by
  obtain ⟨S,hS,e⟩ := hi
  refine ⟨hu.meas,⟨M,fun p _ => hu.bd p⟩,he,S,hS,fun R hR => ?_⟩
  exact (e R hR).congr fun t => D_eq hR.le _ _

lemma inherit (h : Pointwise U u) {a b : ℝ}
    (hU : ∀ n, ∀ᵐ p ∂volume.restrict Upper, a ≤ U n p ∧ U n p ≤ b) :
    ∀ᵐ p ∂volume.restrict Upper, a ≤ u p ∧ u p ≤ b := by
  filter_upwards [h,ae_all_iff.mpr hU] with p hp h
  exact ⟨ge_of_tendsto' hp (fun n => (h n).1),le_of_tendsto' hp (fun n => (h n).2)⟩

lemma between_game (H : Speed f M L) (hw : Data M w) (τ : ℝ) : between w (game f L w τ) := by
  intro a b h
  have inv (n : ℕ) (x : ℝ) : a ≤ run f L τ w n x ∧ run f L τ w n x ≤ b := by
    induction n generalizing x with
    | zero => exact h _
    | succ n ih =>
      have d := run_data H hw τ n
      exact step_bounds H (d.bd _) (d.bd _) (ih _) (ih _)
  exact ae_of_all _ fun p => inv _ _

/-- Dominated convergence for the entropy expression. Apply continuity
of q also when the constant k is outside the solution range. -/
lemma entropy_lim (hf : Continuous f) (h : Pointwise U u) (hu : ∀ n, Data M (U n))
    (hφ : Test Upper φ) (k : ℝ) :
    Tendsto (fun n => pair Upper (fun p => |U n p-k|) (fun p => q f (U n p) k) φ) atTop
      (𝓝 (pair Upper (fun p => |u p-k|) (fun p => q f (u p) k) φ)) := by
  have cq : Continuous (fun x => q f x k) :=
    (q_continuous hf).comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn cq.continuousOn
  have i : Integrable (dt φ) := hφ.continuous_dt.integrable_of_hasCompactSupport
    (hφ.compact.fderiv_apply ℝ _)
  have j : Integrable (dx φ) := hφ.continuous_dx.integrable_of_hasCompactSupport
    (hφ.compact.fderiv_apply ℝ _)
  apply tendsto_integral_of_dominated_convergence
    (fun p => (M+|k|)*‖dt φ p‖ + B*‖dx φ p‖)
  · intro n
    exact ((((hu n).meas.sub_const k).abs.mul hφ.continuous_dt.measurable).add
      ((cq.measurable.comp (hu n).meas).mul hφ.continuous_dx.measurable)).aestronglyMeasurable
  · exact ((i.norm.const_mul _).add (j.norm.const_mul _)).integrableOn
  · intro n
    refine ae_of_all _ fun p => ?_
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (show ‖|U n p-k|‖ ≤ M+|k| by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add_left ((hu n).bd p) _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hB _ ((hu n).mem p)) (norm_nonneg _))
  · filter_upwards [h] with p hp
    exact ((hp.sub_const _).abs.mul_const _).add
      (((cq.tendsto _).comp hp).mul_const _)

lemma game_entropy (H : Speed f M L) (hw : Data M w) (ta : Tendsto a atTop (𝓝[>] 0))
    (h : Pointwise (fun n => game f L w (a n)) u) : entropy f u := by
  intro k φ hφ nn
  obtain ⟨C,c⟩ := Entropy.error H hw k hφ nn
  have z : Tendsto (fun n => -C*a n) atTop (𝓝 0) := by
    simpa using (ta.mono_right nhdsWithin_le_nhds).const_mul (-C)
  exact le_of_tendsto_of_tendsto z (entropy_lim H.diff.continuous h
    (fun n => game_data H hw _) hφ k) (ta.eventually c)

lemma box_congr (e : u =ᵐ[volume.restrict Upper] v) (r t : ℝ) (g : Field) :
    distBox r t g u = distBox r t g v := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show box r t ⊆ Upper from fun _ hp => hp.2.1) e] with p hp
  rw [hp]

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage
