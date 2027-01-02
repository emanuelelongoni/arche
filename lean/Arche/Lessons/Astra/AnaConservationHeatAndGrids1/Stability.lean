import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Regular

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Stability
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

lemma max_speed (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M) :
    ∃ c : ℝ, IsGreatest ((fun r => |deriv f r|) '' Icc (-M) M) c :=
  ((isCompact_Icc (a := -M) (b := M)).image (hf.continuous_deriv le_rfl).abs).exists_isGreatest
    ((nonempty_Icc.mpr (by linarith)).image _)

/-- The cited contraction, enlarged to the speed chosen for the scheme. -/
lemma stability (H : Speed f M L) (hw : Data M w) (hz : Data M z) (hu : Data M u)
    (hv : Data M v) (eu : IsEntropySolution f w u) (ev : IsEntropySolution f z v) :
    ∀ᵐ t : ℝ, 0 < t → ∀ T ≥ t, ∀ R > 0,
      D R (slice u t) (slice v t) ≤ D (R+L*T) w z := by
  obtain ⟨c,hc⟩ := max_speed H.diff hw.nonneg
  have cmp := Kruzhkov.contraction H.diff hw.meas ⟨M,hw.bd⟩ hz.meas ⟨M,hz.bd⟩ eu ev
    (fun p _ => hu.bd p) (fun p _ => hv.bd p) hc
  obtain ⟨r,hr,rfl⟩ := hc.1
  filter_upwards [cmp] with t ht ht0 T hT R hR
  apply le_trans _ (D_mono hw hz (S := R+L*T) (R := R+|deriv f r| * t)
    (add_le_add_right (mul_le_mul (H.bound r hr) hT ht0.le H.pos.le) R))
  rw [D_eq hR.le,D_eq (by positivity)]
  exact ht ht0 R hR

variable {b : ℕ → State}

lemma cauchy (H : Speed f M L) (hw : Data M w) (hb : ∀ i, Data M (b i))
    (hu : ∀ i, Data M (U i)) (e : ∀ i, IsEntropySolution f (b i) (U i))
    (lim : ∀ R, Tendsto (fun n => D R (b n) w) atTop (𝓝 0)) : Local U := by
  intro R hR T hT
  have h : ∀ᵐ t : ℝ, ∀ i j, 0 < t → ∀ S ≥ t, ∀ r > 0,
      D r (slice (U i) t) (slice (U j) t) ≤ D (r+L*S) (b i) (b j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      stability H (hb i) (hb j) (hu i) (hu j) (e i) (e j)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have l := lim (R+L*T)
  have both := (l.comp fst_top).add (l.comp snd_top)
  rw [add_zero] at both
  refine squeeze_zero (fun p => D_nn _ _ _) (fun p => ?_) both
  apply (ht p.1 p.2 ht'.1 T ht'.2 R hR).trans
  exact (D_tri (hb _) hw (hb _) _).trans_eq (congrArg (_ + ·) (D_symm _ _ _))

/-- The spatial triangle inequality integrated over a box. -/
lemma triangle {r : Field} (hu : Data M u) (hv : Data M v) (hr : Data M r) (R T : ℝ) :
    distBox R T u r ≤ distBox R T u v + distBox R T v r := by
  have a := (hu.gap hv).int (fin_box R T)
  have b := (hv.gap hr).int (fin_box R T)
  unfold distBox
  rw [← integral_add a b]
  exact integral_mono ((hu.gap hr).int (fin_box R T)) (a.add b) (fun p => abs_sub_le _ _ _)

lemma integrated {A : ℝ} (hu : Data M u) (hv : Data M v) (hT : 0 < T)
    (h : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → D R (slice u t) (slice v t) ≤ A) :
    distBox R T u v ≤ T*A := by
  have i : ∫ _t in Ioc (0:ℝ) T, A = T*A := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul]
  rw [← i,distBox_eq hu hv]
  exact integral_mono_ae (slice_int hu hv R T) (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Ioc).mpr h)

/-- Step 6(c). Use the same initial approximation on both sides
of the convergence assertion. -/
lemma extension (H : Speed f M L) (hw : Data M w) (hu : Data M u) (eu : IsEntropySolution f w u)
    (hb : ∀ i, Data M (b i)) (hv : ∀ i, Data M (U i)) (ev : ∀ i, IsEntropySolution f (b i) (U i))
    (lim : ∀ R, Tendsto (fun n => D R (b n) w) atTop (𝓝 0))
    (app : ∀ i, approaches f L (b i) (U i)) : approaches f L w u := by
  intro R hR T hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  have z : Tendsto (fun n => T*D (R+L*T) (b n) w) atTop (𝓝 0) := by
    simpa using (lim (R+L*T)).const_mul T
  obtain ⟨i,hi⟩ := (z.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).exists
  have k := stability H (hb i) hw (hv i) hu (ev i) eu
  have right : distBox R T (U i) u < ε/3 :=
    lt_of_le_of_lt (integrated (hv i) hu hT (k.mono fun t ht ht' =>
      ht ht'.1 _ ht'.2 _ hR)) hi
  filter_upwards [self_mem_nhdsWithin,(app i R hR T hT).eventually
    (gt_mem_nhds (by positivity : 0 < ε/3))] with τ hτ h
  have x := game_data H hw τ
  have y := game_data H (hb i) τ
  have left : distBox R T (game f L w τ) (game f L (b i) τ) < ε/3 := by
    apply lt_of_le_of_lt (integrated x y hT ?_) hi
    refine ae_of_all _ fun t ht => ?_
    rw [D_symm (R+L*T)]
    exact Step.contraction H hw (hb i) hτ hR.le ht.1.le ht.2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (distBox_nn _ _ _ _)]
  linarith [triangle x y hu R T, triangle y (hv i) hu R T]

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Stability
