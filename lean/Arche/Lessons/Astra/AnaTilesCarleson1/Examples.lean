import Arche.Lessons.Astra.AnaTilesCarleson1.Packets
import Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Examples
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Fourier
open Arche.Lessons.Astra.AnaTilesCarleson1.Cutoff Arche.Lessons.Astra.AnaTilesCarleson1.Packets


/-- A concrete admissible bump, normalized at frequency zero. -/
theorem admissible : ∃ φ : Wave, Allowed φ := by
  let ψ := dilation (l := 1/2) (by norm_num) cutoff
  have v (x) : ψ x = (bump (x/(1/2)) : ℂ) := rfl
  refine ⟨𝓕⁻ ψ,?_⟩
  rw [Allowed,FourierTransform.fourier_fourierInv_eq]
  refine ⟨fun x => ?_,?_,?_⟩
  · rw [v,Complex.ofReal_re,Complex.ofReal_im];exact ⟨bump.nonneg,rfl⟩
  · intro h
    have d : ψ 0 = 0 := by rw [h];rfl
    have e : ψ 0 = 1 := Cutoff.one _ (by norm_num)
    exact one_ne_zero (e.symm.trans d)
  intro x hx
  exact Cutoff.zero (x/(1/2)) (by rw [abs_div];norm_num;linarith)

def unit (i : ℤ) : Tile := ⟨⟨0,0⟩,⟨0,i⟩,by norm_num [D.len]⟩
def child : Tile := ⟨⟨-1,0⟩,⟨1,0⟩,by norm_num [D.len]⟩

theorem single (t : Tile) : Upper {t} t := by
  constructor
  · intro s hs;rw [Finset.mem_singleton.mp hs];exact reflex _
  intro s hs;rw [Finset.mem_singleton.mp hs];exact Subset.rfl

theorem two_halves :
    Under child (unit 0) ∧ Under child (unit 1) ∧ ¬High (unit 0) child ∧ High (unit 1) child := by
  norm_num [Under,High,child,unit,D.second,D.box,D.lo,D.hi,D.len,Ico_subset_Ico_iff]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Examples

