import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevAnaContExtremeFastestKilometre1.Peak
open Set Filter Topology

/-- The two open halves avoid every point at which the data may change. -/
def halves : Set ℝ := Ioo 0 (1/2) ∪ Ioo (1/2) 1

lemma denseHalves : closure halves = Icc (0 : ℝ) 1 := by
  rw [halves,closure_union,closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2),
    closure_Ioo (by norm_num : (1:ℝ)/2 ≠ 1)]
  ext z
  simp only [mem_union,mem_Icc]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩) <;> constructor <;> linarith
  · rintro ⟨h,k⟩
    exact (le_total z (1/2)).imp (fun l => ⟨h,l⟩) (fun l => ⟨l,k⟩)
