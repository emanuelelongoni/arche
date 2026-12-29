import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Glue
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

omit [FiniteDimensional ℝ E] in
lemma congrSol (hx : Solves F U S x) (eq : EqOn y x S) : Solves F U S y where
  maps t ht := by rw [eq ht]; exact hx.maps ht
  deriv t ht := by
    rw [eq ht]
    exact (hx.deriv t ht).congr eq (eq ht)

omit [FiniteDimensional ℝ E] in
/-- At the common endpoint both one-sided derivatives have the same value.
This includes the case where the first interval is a singleton. -/
theorem splice (ac : a ≤ c) (ct : c ≤ t)
    (hx : Solves F U (Icc a c) x) (hy : Solves F U (Icc c t) y) (e : y c = x c) :
    ∃ z, Solves F U (Icc a t) z ∧ EqOn z x (Icc a c) ∧ EqOn z y (Icc c t) := by
  let z := fun s => if s ≤ c then x s else y s
  have zx : EqOn z x (Icc a c) := fun _ h => ite_eq_left h.2
  have zy : EqOn z y (Icc c t) := by
    intro s h
    rcases h.1.eq_or_lt with rfl|hs
    · exact (ite_eq_left le_rfl).trans e.symm
    · exact ite_eq_right hs.not_ge
  have l := congrSol hx zx
  have r := congrSol hy zy
  refine ⟨z,⟨?_,?_⟩,zx,zy⟩
  · rw [← Icc_union_Icc_eq_Icc ac ct]
    exact l.maps.union r.maps
  · intro s hs
    rcases lt_trichotomy s c with h|rfl|h
    · refine (l.deriv s ⟨hs.1,h.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with u hu hu'
      exact ⟨hu.1,le_of_lt hu'⟩
    · rw [← Icc_union_Icc_eq_Icc ac ct]
      exact (l.deriv _ (right_mem_Icc.mpr ac)).union (r.deriv _ (left_mem_Icc.mpr ct))
    · refine (r.deriv s ⟨h.le,hs.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
        with u hu hu'
      exact ⟨le_of_lt hu',hu.2⟩
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Glue

