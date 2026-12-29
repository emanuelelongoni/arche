import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Extract
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {Λ : ℝ} {a : ℕ → ℝ} {U : ℕ → Field}
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact

def Pointwise (U : ℕ → Field) (u : Field) : Prop :=
  ∀ᵐ p ∂volume.restrict Upper, Tendsto (fun n => U n p) atTop (𝓝 (u p))

lemma mono {r t : ℝ} (hu : Data M u) (hv : Data B v) (e : r ≤ R) (h : t ≤ T) :
    distBox r t u v ≤ distBox R T u v := by
  refine setIntegral_mono_set ((hu.gap hv).int (fin_box _ _)) (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun p hp => ?_)
  exact ⟨Ioc_subset_Ioc (neg_le_neg e) e hp.1,Ioc_subset_Ioc le_rfl h hp.2⟩

/-- On the nth space-time box arrange a geometric bound on the jump
from term n to term n+1. -/
lemma fast (hu : ∀ n, Data M (U n)) (c : Local U) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n : ℕ,
      distBox (n+1) (n+1) (U (σ n)) (U (σ (n+1))) ≤ (1/2:ℝ)^n := by
  have pick (n : ℕ) : ∃ N : Ind, ∀ p : Ind, N ≤ p →
      distBox (n+1) (n+1) (U p.1) (U p.2) ≤ (1/2:ℝ)^n :=
    eventually_atTop.mp ((box_cauchy hu c (show (0:ℝ) < n+1 by positivity)
      (show (0:ℝ) < n+1 by positivity)).eventually_le_const (by positivity))
  choose N hN using pick
  let k := fun n => max (N n).1 (N n).2
  let σ : ℕ → ℕ := Nat.rec (k 0) fun n m => max (k (n+1)) (m+1)
  have ss : StrictMono σ := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_right _ _)
  have e (n : ℕ) : k n ≤ σ n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  exact ⟨σ,ss,fun n => hN n (σ n,σ (n+1))
    ⟨(le_max_left _ _).trans (e n), (le_max_right _ _).trans ((e n).trans (ss (Nat.lt_succ_self n)).le)⟩⟩

lemma one_box (hu : ∀ n, Data M (U n)) (s : Summable fun n =>
    distBox R T (U n) (U (n+1))) :
    ∀ᵐ p ∂volume.restrict (box R T), CauchySeq (fun n => U n p) := by
  let g (n : ℕ) := fun p => U n p - U (n+1) p
  let μ := volume.restrict (box R T)
  have eq (n : ℕ) : eLpNorm (g n) 1 μ =
      ENNReal.ofReal (distBox R T (U n) (U (n+1))) := by
    have hi : Integrable (g n) μ := ((hu n).sub (hu (n+1))).int (fin_box R T)
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi]
    rfl
  have summ : ∑' n, eLpNorm (g n) 1 μ ≠ ⊤ := by
    simp_rw [eq]
    exact s.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (le_refl 1) summ] with p hp
  apply cauchySeq_of_summable_dist
  simpa only [dist_eq_norm,g] using hp

/-- A measurable representative on the entire plane. Clipping is
immaterial at points of convergence. -/
theorem obtain_limit (hu : ∀ n, Data M (U n)) (c : Local U) :
    ∃ (σ : ℕ → ℕ) (u : Field), StrictMono σ ∧ Data M u ∧ Pointwise (U ∘ σ) u := by
  obtain ⟨σ,ss,e⟩ := fast hu c
  have small (k : ℕ) : Summable (fun n => distBox (k+1) (k+1) (U (σ n)) (U (σ (n+1)))) := by
    apply (summable_nat_add_iff k).mp
    refine Summable.of_nonneg_of_le (fun n => distBox_nn _ _ _ _) (fun n => ?_)
      ((summable_nat_add_iff k).mpr
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
    have h : (k:ℝ)+1 ≤ ((n+k:ℕ):ℝ)+1 := by push_cast; linarith
    exact (mono (hu _) (hu _) h h).trans (e (n+k))
  let lim := fun p => limsup (fun n => U (σ n) p) atTop
  let u := fun p => min M (max (-M) (lim p))
  have hm : Measurable lim := Measurable.limsup fun n => (hu (σ n)).meas
  have hM := (hu 0).nonneg
  have b : Data M u :=
    ⟨measurable_const.min (measurable_const.max hm),fun p =>
      abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩⟩
  refine ⟨σ,u,ss,b,(ae_restrict_iff' meas_upper).mpr ?_⟩
  have all : ∀ᵐ p : ℝ × ℝ, ∀ k : ℕ, p ∈ box (k+1) (k+1) →
      CauchySeq (fun n => U (σ n) p) :=
    ae_all_iff.mpr fun k => (ae_restrict_iff' (meas_box _ _)).mp
      (one_box (fun n => hu (σ n)) (small k))
  filter_upwards [all] with p hp hp'
  obtain ⟨k,hk⟩ := exists_nat_gt (max |p.1| p.2)
  obtain ⟨a,d⟩ := abs_lt.mp ((le_max_left _ _).trans_lt hk)
  have hk' := (le_max_right _ _).trans_lt hk
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete
    (hp k ⟨⟨by linarith,by linarith⟩,hp',by linarith⟩)
  have hr' := abs_le.mp (le_of_tendsto' hr.abs (fun n => (hu (σ n)).bd p))
  have hh : u p = r := by
    rw [show u p = min M (max (-M) (lim p)) from rfl,show lim p = r from hr.limsup_eq,
      max_eq_right hr'.1,min_eq_right hr'.2]
  rw [hh]
  exact hr

lemma Pointwise.slices (h : Pointwise U u) :
    ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x : ℝ, Tendsto (fun n => U n (x,t)) atTop (𝓝 (u (x,t))) := by
  have ha := (ae_restrict_iff' meas_upper).mp h
  rw [Measure.volume_eq_prod] at ha
  have sw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha
  filter_upwards [Measure.ae_ae_of_ae_prod sw] with t ht ht'
  exact ht.mono fun x hx => hx ht'

lemma pass {α : Type} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤)
    {g : ℕ → α → ℝ} {a b : α → ℝ} (hg : ∀ n, Data M (g n)) (hb : Data B b)
    (h : ∀ᵐ x ∂μ.restrict s, Tendsto (fun n => g n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => ∫ x in s, |g n x - b x| ∂μ) atTop (𝓝 (∫ x in s, |a x - b x| ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => M+B)
    (fun n => ((hg n).gap hb).meas.aestronglyMeasurable) (integrableOn_const hs)
    (fun n => ae_of_all _ ((hg n).gap hb).bd) (h.mono fun x hx => (hx.sub_const _).abs)

lemma Pointwise.on_boxes (h : Pointwise U u) (hu : ∀ n, Data M (U n)) (b : Data M u) (R T : ℝ) :
    Tendsto (fun n => distBox R T (U n) u) atTop (𝓝 0) := by
  have e := pass (fin_box R T) hu b (ae_restrict_of_ae_restrict_of_subset
    (show box R T ⊆ Upper from fun _ hp => hp.2.1) h)
  simp only [sub_self,abs_zero,integral_zero] at e
  exact e

lemma Pointwise.on_slices (h : Pointwise U u) (hu : ∀ n, Data M (U n)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ R : ℝ, ∀ b : State, Data M b →
      Tendsto (fun n => D R (slice (U n) t) b) atTop (𝓝 (D R (slice u t) b)) := by
  filter_upwards [h.slices] with t ht ht' R b hb
  exact pass (s := I R) (μ := volume) (by simp [I]) (fun n => (hu n).slice t) hb
    (ae_restrict_of_ae (ht ht'))

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Extract
