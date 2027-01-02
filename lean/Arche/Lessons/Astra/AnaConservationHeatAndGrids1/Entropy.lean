import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Taylor
import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Entropy
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Taylor
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

lemma clearance (hφ : Test Upper φ) :
    ∃ δ > 0, ∀ p : Pt, φ p ≠ 0 → δ ≤ p.2 := by
  rcases (tsupport φ).eq_empty_or_nonempty with h|h
  · refine ⟨1,one_pos,fun p hp => ?_⟩
    exact (h ▸ subset_tsupport φ (show p ∈ Function.support φ from hp) : p ∈ (∅ : Set Pt)).elim
  obtain ⟨a,ha,e⟩ := hφ.compact.isCompact.exists_isMinOn h continuous_snd.continuousOn
  exact ⟨a.2,hφ.sub ha,fun p hp => e (subset_tsupport φ hp)⟩

lemma translate (_hφ : Test Upper φ) (_hu : Data B u) (a : Pt) :
    (∫ p, u (p-a) * φ p) = ∫ p, u p * φ (p+a) := by
  have e := integral_add_right_eq_self (fun p => u (p-a) * φ p) a (μ := volume)
  simpa only [add_sub_cancel_right] using e.symm

lemma weights (H : Speed f M L) (k : ℝ) :
    ∃ A B, ∀ u : Field, Data M u →
      Data A (fun p => right f L k (u p)) ∧ Data B (fun p => left f L k (u p)) := by
  have cq : Continuous (fun x => q f x k) :=
    (q_continuous H.diff.continuous).comp (continuous_id.prodMk continuous_const)
  have ca : Continuous (fun x : ℝ => |x-k|) := (continuous_id.sub continuous_const).abs
  have cr : Continuous (right f L k) := (ca.add (cq.div_const L)).div_const _
  have cl : Continuous (left f L k) := (ca.sub (cq.div_const L)).div_const _
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn cr.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn cl.continuousOn
  exact ⟨A,B,fun u hu => ⟨⟨cr.measurable.comp hu.meas,fun p => hA _ (hu.mem p)⟩,
    ⟨cl.measurable.comp hu.meas,fun p => hB _ (hu.mem p)⟩⟩⟩

def contribution (a : Pt) (φ u : Field) := (∫ p, u p * φ (p+a)) - ∫ p, u p * φ p

/-- Apply the discrete entropy inequality at all times in each slab
and integrate. This averages the telescoping sum over its time offset. -/
lemma discrete (H : Speed f M L) (hw : Data M w) (k : ℝ) (hφ : Test Upper φ)
    (nn : ∀ p, 0 ≤ φ p) (hτ : 0 < τ) (far : ∀ p : Pt, φ p ≠ 0 → τ ≤ p.2)
    {A : ℝ} (ha : Data A (fun p => right f L k (game f L w τ p)))
    (hb : Data B (fun p => left f L k (game f L w τ p))) :
    0 ≤ contribution (offset L τ) φ (fun p => right f L k (game f L w τ p)) +
      contribution (offset (-L) τ) φ (fun p => left f L k (game f L w τ p)) := by
  let U := game f L w τ
  let a := fun p => right f L k (U p)
  let b := fun p => left f L k (U p)
  let r := offset L τ
  let l := offset (-L) τ
  have hu := game_data H hw τ
  have h : (∫ p, a p * φ p) + (∫ p, b p * φ p) ≤
      (∫ p, a (p-r) * φ p) + ∫ p, b (p-l) * φ p := by
    have a1 := test_int₀ hφ ha
    have b1 := test_int₀ hφ hb
    have a2 : Integrable fun p => a (p-r) * φ p := test_int₀ hφ (ha.pre (measurable_id.sub_const r))
    have b2 : Integrable fun p => b (p-l) * φ p := test_int₀ hφ (hb.pre (measurable_id.sub_const l))
    rw [← integral_add a1 b1,← integral_add a2 b2]
    refine integral_mono (a1.add b1) (a2.add b2) fun p => ?_
    change a p * φ p + b p * φ p ≤ a (p-r) * φ p + b (p-l) * φ p
    rw [← add_mul,← add_mul]
    by_cases h : φ p = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_right _ (nn p)
    have t : 0 ≤ p.2-τ := sub_nonneg.mpr (far p h)
    have en := Step.entropy H (hu.bd (p-r)) (hu.bd (p-l)) k
    have e : U p = P f L (U (p-r)) + N f L (U (p-l)) := by
      have g := game_step f L w hτ t p.1
      rw [sub_add_cancel] at g
      have er : p-r = (p.1 + -(L*τ),p.2-τ) := rfl
      have el : p-l = (p.1 + L*τ,p.2-τ) := by
        ext <;> simp [l,offset]
      rw [er,el]
      exact g
    rw [show a p + b p = |U p-k| by simp only [a,b,right,left]; ring,e]
    exact en
  rw [translate hφ ha r,translate hφ hb l] at h
  change 0 ≤ contribution r φ a + contribution l φ b
  unfold contribution
  linarith

lemma identify (H : Speed f M L) (k : ℝ) (hφ : Test Upper φ) {A : ℝ}
    (ha : Data A (fun p => right f L k (u p))) (hb : Data B (fun p => left f L k (u p))) :
    (∫ p, right f L k (u p) * slope L φ p) + (∫ p, left f L k (u p) * slope (-L) φ p) =
      pair Upper (fun p => |u p-k|) (fun p => q f (u p) k) φ := by
  rw [← integral_add (slope_int hφ _ ha) (slope_int hφ _ hb),← setIntegral_univ,
    ← pair_restrict (MeasurableSet.univ) (subset_univ _) hφ,pair]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hL := H.pos
  simp only [Taylor.slope,right,left]
  field_simp
  ring

/-- Step 3. The constant multiplying τ does not depend on τ. -/
theorem error (H : Speed f M L) (hw : Data M w) (k : ℝ) (hφ : Test Upper φ) (nn : ∀ p, 0 ≤ φ p) :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] (0:ℝ), -C*τ ≤ pair Upper
      (fun p => |game f L w τ p-k|) (fun p => q f (game f L w τ p) k) φ := by
  obtain ⟨A,B,h⟩ := weights H k
  obtain ⟨δ,hδ,dist⟩ := clearance hφ
  obtain ⟨C,c⟩ := estimate hφ L A
  obtain ⟨D,d⟩ := estimate hφ (-L) B
  refine ⟨C+D,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with τ hτ a b
  change 0 < τ at hτ
  obtain ⟨ha,hb⟩ := h _ (game_data H hw τ)
  have disc := discrete H hw k hφ nn hτ (fun p hp => a.le.trans (dist p hp)) ha hb
  have cmp := disc.trans (add_le_add (c τ hτ b.le _ ha) (d τ hτ b.le _ hb))
  rw [← identify H k hφ ha hb]
  apply le_of_mul_le_mul_left _ hτ
  linarith

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Entropy
