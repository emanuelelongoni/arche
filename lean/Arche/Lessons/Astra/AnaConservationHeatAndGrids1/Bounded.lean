import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Stability

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Bounded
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
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Stability

variable {b : ℕ → State} {C : ℕ → ℝ}
def goodTime (L : ℝ) (w : State) (u : Field) (b : ℕ → State) (C : ℕ → ℝ) (t : ℝ) :=
  0 < t → t ≤ 1 → ∀ R > 0, ∀ i, D R (slice u t) w ≤ 2*D (R+L) (b i) w + coeff R 1 (C i) L*t

lemma trace_bound (H : Speed f M L) (hw : Data M w) (hb : ∀ i, Data M (b i))
    (hu : ∀ i, Data M (U i)) (e : ∀ i, IsEntropySolution f (b i) (U i))
    (n : ∀ i, near L (C i) (b i) (U i)) {σ : ℕ → ℕ}
    (lim : ∀ R, Tendsto (fun n => D R (b n) w) atTop (𝓝 0)) (ss : StrictMono σ)
    (du : Data M u) (pw : Pointwise (U ∘ σ) u) :
    ∀ᵐ t : ℝ, goodTime L w u b C t := by
  have cmp : ∀ᵐ t : ℝ, ∀ i j, 0 < t → ∀ S ≥ t, ∀ R > 0,
      D R (slice (U i) t) (slice (U j) t) ≤ D (R+L*S) (b i) (b j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      stability H (hb i) (hb j) (hu i) (hu j) (e i) (e j)
  filter_upwards [cmp,ae_all_iff.mpr n,pw.on_slices (fun j => hu (σ j))]
    with t ht ht' hd ht0 ht1 R hR i
  have dl : D R (slice u t) (slice (U i) t) ≤ D (R+L) (b i) w := by
    have d := hd ht0 R (slice (U i) t) ((hu i).slice t)
    have z := ((lim (R+L)).comp ss.tendsto_atTop).add_const (D (R+L) (b i) w)
    rw [zero_add] at z
    apply le_of_tendsto_of_tendsto d z
    refine Eventually.of_forall fun j => ?_
    have htj := ht (σ j) i ht0 1 ht1 R hR
    rw [mul_one] at htj
    apply htj.trans
    exact (D_tri (hb _) hw (hb i) _).trans_eq (congrArg (_ + ·) (D_symm _ _ _))
  have di := ht' i ht0 ht1 R hR
  have bi := D_mono (hb i) hw (show R ≤ R+L by linarith [H.pos])
  apply (D_tri (du.slice t) ((hu i).slice t) hw R).trans
  linarith [D_tri ((hu i).slice t) (hb i) hw R]

lemma init (h : ∀ᵐ t : ℝ, goodTime L w u b C t)
    (lim : ∀ R, Tendsto (fun n => D R (b n) w) atTop (𝓝 0)) : initial w u := by
  let S := {t | ¬goodTime L w u b C t}
  refine ⟨S,ae_iff.mp h,fun R hR => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩ := ((lim (R+L)).eventually (gt_mem_nhds (by positivity : 0 < ε/4))).exists
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[Ioi 0 \ S] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have e : Tendsto (fun t => coeff R 1 (C i) L * t) (𝓝[Ioi 0 \ S] 0) (𝓝 0) := by
    simpa using t0.const_mul (coeff R 1 (C i) L)
  filter_upwards [self_mem_nhdsWithin,t0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    e.eventually (gt_mem_nhds (half_pos hε))] with t ht ht1 he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (D_nn _ _ _)]
  have g : goodTime L w u b C t := not_not.mp ht.2
  linarith [g ht.1 ht1.le R hR i]

def bounded_between (w : State) (u : Field) : Prop :=
  ∀ c d : ℝ, (∀ᵐ x : ℝ, c ≤ w x ∧ w x ≤ d) →
    ∀ᵐ p ∂volume.restrict Upper, c ≤ u p ∧ u p ≤ d

/-- Step 5 and convergence in Step 6. -/
theorem existence (H : Speed f M L) (hw : Data M w) :
    ∃ u : Field, Data M u ∧ IsEntropySolution f w u ∧ bounded_between w u ∧ approaches f L w u := by
  let b := fun i => avg (width i) w
  let C := fun i => 2*M/width i
  have hb (i : ℕ) : Data M (b i) := avg_data hw (positive i)
  have lim (R : ℝ) : Tendsto (fun n => D R (b n) w) atTop (𝓝 0) :=
    (Means.converge hw R).comp vanishes
  choose V hv e n bw app using (fun i => regular H (hb i) (avg_lip hw (positive i)))
  obtain ⟨σ,u,s,hu,pw⟩ := obtain_limit hv (Stability.cauchy H hw hb hv e lim)
  have he : entropy f u := by
    intro k φ hφ nn
    exact ge_of_tendsto' (entropy_lim H.diff.continuous pw (fun n => hv (σ n)) hφ k)
      fun n => (e (σ n)).entropy k φ hφ nn
  have hi := init (trace_bound H hw hb hv e n lim s hu pw) lim
  have sol := solution hu he hi
  refine ⟨u,hu,sol,?_,extension H hw hu sol hb hv e lim app⟩
  intro c d h
  exact inherit pw fun j => bw (σ j) c d (avg_bounds hw (positive _) h)

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Bounded
