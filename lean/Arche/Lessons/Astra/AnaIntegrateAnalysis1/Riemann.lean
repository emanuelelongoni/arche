import Arche.Lessons.RiemannIntegral.Defs

noncomputable section
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Riemann
open MeasureTheory Set Filter Topology
open Arche.Lessons.RiemannIntegral.Defs hiding Integrable integral
open scoped ENNReal

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Assign each boundary point to the piece on the left. -/
theorem steps (h : Bounded f a b) (p : Partition a b) :
    ∃ l u : ℝ → ℝ, Measurable l ∧ Measurable u ∧ Integrable l ∧ Integrable u ∧
      l ≤ (Ioc a b).indicator f ∧ (Ioc a b).indicator f ≤ u ∧
      (∫ x, l x) = lower f p ∧ (∫ x, u x) = upper f p := by
  induction p with
  | @one x y e =>
    let g (c : ℝ) := (Ioc x y).indicator (fun _ => c)
    have m (c) : Measurable (g c) := measurable_const.indicator measurableSet_Ioc
    have i (c) : Integrable (g c) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
    have v (c) : (∫ t, g c t) = c * (y - x) := by
      unfold g
      rw [integral_indicator_const c measurableSet_Ioc,
        Real.volume_real_Ioc_of_le e.le, smul_eq_mul, mul_comm]
    refine ⟨_, _, m (lo f x y), m (hi f x y), i _, i _, ?_, ?_, v _, v _⟩
    · intro t
      by_cases k : t ∈ Ioc x y
      · simpa [g,k] using (h.bounds (Ioc_subset_Icc_self k)).1
      · simp [g,k]
    · intro t
      by_cases k : t ∈ Ioc x y
      · simpa [g,k] using (h.bounds (Ioc_subset_Icc_self k)).2
      · simp [g,k]
  | @join x y z p q L R =>
    obtain ⟨l,u,ml,mu,il,iu,le,ue,vl,vu⟩ := L (h.sub le_rfl q.lt.le)
    obtain ⟨r,v,mr,mv,ir,iv,re,ve,vr,vv⟩ := R (h.sub p.lt.le le_rfl)
    rw [← Ioc_union_Ioc_eq_Ioc p.lt.le q.lt.le,
      indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine ⟨_, _, ml.add mr, mu.add mv, il.add ir, iu.add iv, add_le_add le re,
      add_le_add ue ve, ?_, ?_⟩
    · rw [integral_add il ir,vl,vr]; rfl
    · rw [integral_add iu iv,vu,vv]; rfl

#check measurable_iSup
#check Measurable.iSup
#check Measurable.iInf
#check setLIntegral_iUnion_of_directed
#check tendsto_atTop_iSup
#check setLIntegral_mono_set
#check Set.exists_isOpen_le_add
#check intervalIntegral.continuous_primitive
#check integral_indicator_one
#check MeasureTheory.Integrable.congr
#check Set.indicator_le_indicator
#check MeasureTheory.Integrable.aemeasurable
