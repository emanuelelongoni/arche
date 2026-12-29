import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Longest

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Escape
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Step 4. A single visit after max(a, ω-δ) suffices for the contradiction. -/
theorem leaves (h : Law a b U F) (m : Maximal F U a b p ω x) (early : ω < b)
    (k : IsCompact K) (sub : K ⊆ U) :
    ∃ s ∈ span a ω, ∀ t ∈ span a ω, s < t → x t ∉ K := by
  obtain ⟨w,rfl,wb⟩ := WithTop.lt_iff_exists_coe.mp early
  have aw := WithTop.coe_lt_coe.mp m.pos
  obtain ⟨δ,pδ,end',step⟩ := Uniform.step h aw.le wb k sub
  refine ⟨max a (w-δ),⟨le_max_left _ _,WithTop.coe_lt_coe.mpr (max_lt aw (by linarith))⟩,?_⟩
  intro t ht st visit
  have tw := WithTop.coe_lt_coe.mp ht.2
  obtain ⟨y,hy,base⟩ := step t ⟨ht.1,tw.le⟩ (x t) visit
  obtain ⟨z,hz,zx,_⟩ := Glue.splice ht.1 (show t ≤ t+δ by linarith)
    (m.sol.mono (toSpan ht.2)) hy base
  have endlt : (↑(t+δ) : WithTop ℝ) < b :=
    (WithTop.coe_le_coe.mpr (by linarith : t+δ ≤ w+δ)).trans_lt end'
  have len : a < t+δ := by linarith [ht.1]
  have allowed := m.restrict _ z (startsIcc len endlt) hz
    ((zx (left_mem_Icc.mpr ht.1)).trans m.initial)
  have short := WithTop.coe_lt_coe.mp (allowed.1 (right_mem_Icc.mpr len.le)).2
  linarith [le_max_right a (w-δ)]

theorem stays (h : Law a b U F) (m : Maximal F U a b p ω x)
    (k : IsCompact K) (sub : K ⊆ U) (stay : MapsTo x (span a ω) K) : ω = b := by
  refine m.le.eq_or_lt.resolve_right fun early => ?_
  obtain ⟨s,hs,out⟩ := leaves h m early k sub
  obtain ⟨t,st,tw⟩ := later hs.2
  have ht : t ∈ span a ω := ⟨hs.1.trans st.le,tw⟩
  exact out t ht st (stay ht)
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Escape

