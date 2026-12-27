import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Greedy

open MeasureTheory Set
open scoped Classical

def pick : List (Set ℝ) → List (Set ℝ) → Prop
  | [], out => out = []
  | s :: rest, out =>
    (∀ t ∈ rest, volume.real t < volume.real s) ∧
      ∃ tail, out = s :: tail ∧ pick (rest.filter fun t => decide (Disjoint s t)) tail
termination_by l _ => l.length
decreasing_by simp only [List.length_unattach,List.length_cons]; apply Nat.lt_succ_of_le; simpa using List.length_filter_le (fun x : {x // x ∈ rest} => decide (Disjoint s x.val)) rest.attach

noncomputable def allFive : List (Set ℝ) :=
  [Ioo 0 10, Ioo 8 12, Ioo 9 11, Ioo 11 17, Ioo 16 20]

theorem choose_disjoint :
    let chosen : List (Set ℝ) := [Ioo 0 10,Ioo 11 17]
    pick allFive chosen ∧ chosen.length = 2 ∧
      (chosen.map volume.real).sum = 16 ∧ volume.real (⋃₀ (allFive.toFinset : Set (Set ℝ))) = 20 := by
  intro chosen
  have h1 : ¬ Disjoint (Ioo (0:ℝ) 10) (Ioo 8 12) :=
    fun h => disjoint_left.mp h (show (9:ℝ) ∈ Ioo 0 10 by norm_num) (by norm_num)
  have h2 : ¬ Disjoint (Ioo (0:ℝ) 10) (Ioo 9 11) :=
    fun h => disjoint_left.mp h (show (9.5:ℝ) ∈ Ioo 0 10 by norm_num) (by norm_num)
  have h3 : Disjoint (Ioo (0:ℝ) 10) (Ioo 11 17) := by
    exact disjoint_left.mpr fun x h k => by linarith [h.2,k.1]
  have h4 : Disjoint (Ioo (0:ℝ) 10) (Ioo 16 20) := by
    exact disjoint_left.mpr fun x h k => by linarith [h.2,k.1]
  have h5 : ¬ Disjoint (Ioo (11:ℝ) 17) (Ioo 16 20) :=
    fun h => disjoint_left.mp h (show (16.5:ℝ) ∈ Ioo 11 17 by norm_num) (by norm_num)
  refine ⟨?_,rfl,?_,?_⟩
  · norm_num [pick,allFive,chosen,Real.volume_real_Ioo,h1,h2,h3,h4,h5]
  · norm_num [chosen,Real.volume_real_Ioo]
  · have e : ⋃₀ (allFive.toFinset : Set (Set ℝ)) = Ioo (0:ℝ) 20 := by
      ext x
      simp [allFive]
      grind
    rw [e]
    norm_num [Real.volume_real_Ioo]

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Greedy
