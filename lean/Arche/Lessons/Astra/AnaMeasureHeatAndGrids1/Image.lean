import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Maps
import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Estimates

/-! The limiting law is the image of length. Use the same oscillation estimate on X and on the interval. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Image

open Set MeasureTheory Filter Topology Shared Estimates
open scoped Classical
noncomputable section

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

def length : Measure ℝ := volume.restrict Shared.segment

theorem unit : IsProbabilityMeasure length := by
  constructor
  rw [length,Measure.restrict_apply_univ,Shared.segment,Real.volume_Ico,sub_zero,ENNReal.ofReal_one]

omit [MetricSpace X] in
lemma push {h : ℝ → X} (hh : Measurable h) :
    IsProbabilityMeasure (length.map h) ∧
    ∀ E : Set X, MeasurableSet E → (length.map h) E = volume (h ⁻¹' E ∩ Shared.segment) := by
  refine ⟨⟨?_⟩,fun E m => ?_⟩
  · rw [Measure.map_apply hh MeasurableSet.univ,preimage_univ]
    exact unit.measure_univ
  · rw [Measure.map_apply hh m,length,Measure.restrict_apply (hh m)]

variable {P : Grid X} {p : Set X → ℝ} {b : ℕ → Set X → ℝ}

lemma exact_length (w : Weights P p) (q : ∀ n, Split (P.cells n) Shared.segment (slab p (b n)))
    (n) (A) (a : A ∈ P.cells n) : length.real (slab p (b n) A) = p A := by
  rw [length, measureReal_restrict_apply ((q n).meas A a),
    inter_eq_self_of_subset_left ((q n).inside A a), slab, Real.volume_real_Ico,
    add_sub_cancel_left, max_eq_left (w.nonneg n A a)]

variable [CompactSpace X] [BorelSpace X] [Nonempty X]

theorem test (μ : ℕ → Measure X) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (w : Weights P p)
    (cv : ∀ n, ∀ A ∈ P.cells n, Tendsto (fun i => (μ i).real A) atTop (𝓝 (p A)))
    (q : ∀ n, Split (P.cells n) Shared.segment (slab p (b n)))
    {r : Set X → X} (rep : ∀ n, ∀ A ∈ P.cells n, r A ∈ A)
    {h : ℝ → X} (hh : Measurable h)
    (near : ∀ n, ∀ A ∈ P.cells n, ∀ t ∈ slab p (b n) A, dist (h t) (r A) ≤ mesh n) :
    Weak μ (length.map h) := by
  let : IsProbabilityMeasure length := unit
  let : IsProbabilityMeasure (length.map h) := (push hh).1
  intro f hf
  obtain ⟨ω,hw,_,osc⟩ := modulus hf
  let S (n i : ℕ) := ∑ A ∈ P.cells n, f (r A) * (μ i).real A
  let T (n : ℕ) := ∑ A ∈ P.cells n, f (r A) * p A
  have sums (n) : Tendsto (S n) atTop (𝓝 (T n)) :=
    tendsto_finsetSum (P.cells n) fun A a => (cv n A a).const_mul _
  have int (ν : Measure X) [IsProbabilityMeasure ν] : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have first (n i) : |(∫ x, f x ∂μ i) - S n i| ≤ ω n :=
    sumError (P.split n) (μ i) (Eventually.of_forall mem_univ) (int (μ i))
      (fun A => f (r A)) (fun A a x hx => osc n _ _ (P.small n A a x hx _ (rep n A a)))
  have second (n) : |(∫ x, f x ∂length.map h) - T n| ≤ ω n := by
    have e : T n = ∑ A ∈ P.cells n, f (r A) * length.real (slab p (b n) A) :=
      Finset.sum_congr rfl fun A a => by rw [exact_length w q n A a]
    rw [e, integral_map hh.aemeasurable hf.aestronglyMeasurable]
    exact sumError (q n) length (ae_restrict_mem measurableSet_Ico)
      ((int _).comp_measurable hh) (fun A => f (r A))
      (fun A a t ht => osc n _ _ (near n A a t ht))
  exact (passage _ _ S T ω hw sums first second).2

/-- All choices precede the test function. In particular neither the
subsequence nor the limit map depends on f. -/
theorem law (P : Grid X) (μ : ℕ → Measure X) (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ (k : ℕ → ℕ) (h : ℝ → X),
      StrictMono k ∧ Measurable h ∧ Weak (μ ∘ k) (length.map h) := by
  obtain ⟨k,p,hk,w,cv⟩ := Masses.extract P μ hμ
  obtain ⟨b,r,u,h,q,_,rep,_,_,_,hh,near⟩ := Maps.follow w
  exact ⟨k,h,hk,hh,test (μ ∘ k) (fun i => hμ (k i)) w cv q rep hh
    (fun n A a t ht => (near n A a t ht).2)⟩

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Image
