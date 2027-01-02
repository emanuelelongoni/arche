import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Regular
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
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage

def width (n : ℕ) := 1/((n:ℝ)+1)
lemma positive (n : ℕ) : 0 < width n := by unfold width; positivity
lemma vanishes : Tendsto width atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall positive⟩

def near (L Λ : ℝ) (w : State) (u : Field) : Prop :=
  ∀ᵐ t : ℝ, 0 < t → t ≤ 1 → ∀ R > 0, D R (slice u t) w ≤ coeff R 1 Λ L * t

lemma init (h : near L Λ w u) : initial w u := by
  let S := {t : ℝ | ¬ (0 < t → t ≤ 1 → ∀ R > 0, D R (slice u t) w ≤ coeff R 1 Λ L * t)}
  refine ⟨S,ae_iff.mp h,fun R hR => ?_⟩
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[Ioi 0 \ S] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => D_nn _ _ _) ?_
    (by simpa using t0.const_mul (coeff R 1 Λ L))
  filter_upwards [self_mem_nhdsWithin,t0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with t ht ht'
  exact (not_not.mp ht.2) ht.1 ht'.le _ hR

/-- Step 4 along a subsequence of any vanishing mesh. -/
lemma along (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w)
    (ha : ∀ n, 0 < a n) (ta : Tendsto a atTop (𝓝[>] 0)) :
    ∃ (σ : ℕ → ℕ) (u : Field), Data M u ∧ Pointwise (fun n => game f L w (a (σ n))) u ∧
      IsEntropySolution f w u ∧ near L Λ w u ∧ between w u := by
  obtain ⟨σ,s,c⟩ := Compact.sub H hw lip ha (ta.mono_right nhdsWithin_le_nhds)
  obtain ⟨ρ,u,r,hu,h⟩ := obtain_limit (fun n => game_data H hw (a (σ n))) c
  let g := σ ∘ ρ
  have pw : Pointwise (fun n => game f L w (a (g n))) u := h
  have b : near L Λ w u := by
    filter_upwards [pw.on_slices (fun n => game_data H hw _)] with t ht ht' ht1 R hR
    exact le_of_tendsto' (ht ht' R w hw) fun n => Estimates.trace H hw lip
      (ha (g n)) hR.le ht'.le ht1
  have tg := ta.comp (s.comp r).tendsto_atTop
  exact ⟨g,u,hu,pw,solution hu (game_entropy H hw tg pw) (init b),b,
    fun x y e => inherit pw (fun n => between_game H hw _ x y e)⟩

theorem regular (H : Speed f M L) (hw : Data M w) (lip : Lip Λ w) :
    ∃ u : Field, Data M u ∧ IsEntropySolution f w u ∧ near L Λ w u ∧
      between w u ∧ approaches f L w u := by
  obtain ⟨_,u,hu,_,e,n,b⟩ := along H hw lip positive vanishes
  refine ⟨u,hu,e,n,b,fun R hR T hT => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro a ta
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ta.eventually self_mem_nhdsWithin)
  let a' := fun n => a (n+N)
  have ha : ∀ n, 0 < a' n := fun n => hN _ (Nat.le_add_left _ _)
  have ta' : Tendsto a' atTop (𝓝[>] 0) := ta.comp (tendsto_add_atTop_nat N)
  obtain ⟨σ,v,hv,pw,hv',_⟩ := along H hw lip ha ta'
  have eq := Kruzhkov.unique H.diff hw.meas ⟨M,hw.bd⟩ hv' e
  refine ⟨fun n => σ n + N,?_⟩
  exact (pw.on_boxes (fun n => game_data H hw _) hv R T).congr fun _ =>
    box_congr eq _ _ _

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Regular
