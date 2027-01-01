import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Laws

/-! A fixed neighborhood at each vertex and the exact set with upright fraction one. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Corners

open Labels Band Laws Concentration Real Finset Filter
open scoped Classical Topology
noncomputable section

theorem vertex_gap (i : Fin 6) : separated (vertex i) (fraction i) := by
  fin_cases i <;> norm_num [separated,vertex,fraction,D,H,β,η]

/-- At each corner there are valid cells tending to that corner. Their
uniform tiling laws cannot have two different deterministic limits. -/
theorem incompatible (i : Fin 6) (h₀ : frozen (vertex i) 0) (h₁ : frozen (vertex i) 1) : False := by
  obtain ⟨p,hp,ht⟩ := Boxes.corner i
  let W : Windows := fun n => {p n}
  have hw : admissible W := by
    filter_upwards [hp] with n hn
    simp [W,hn]
  have hw' : focuses W (vertex i) := by
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp ht δ hδ] with n hn
    simp [W,hn]
  obtain ⟨δ,hδ,h⟩ := h₀
  obtain ⟨δ',hδ',h'⟩ := h₁
  have a := h W hw (hw' δ hδ) (1/2) (by norm_num)
  have b := h' W hw (hw' δ' hδ') (1/2) (by norm_num)
  obtain ⟨n,⟨ha,hb⟩,hn⟩ := ((a.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and
    (b.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)) |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨fin,ne⟩ := Uniform.sample n hn
  let f (z : Hex n) := count (W n) (upright n) z / (W n).card
  let bad (c : ℝ) (z : Hex n) := if (1:ℝ)/2 ≤ |f z - c| then (1:ℝ) else 0
  change avg (bad 0) < 1/2 at ha
  change avg (bad 1) < 1/2 at hb
  have hle : avg (fun z => 1 - bad 0 z) ≤ avg (bad 1) := by
    apply avg_mono
    intro z
    unfold bad
    split_ifs <;> linarith [le_abs_self (f z - 0),neg_le_abs (f z - 1)]
  rw [avg_const_sub] at hle
  linarith

theorem which_corners :
    (∀ i, localChance (vertex i) (fraction i) ∧ frozen (vertex i) (fraction i)) ∧
    (univ.filter fun i => frozen (vertex i) 1) = ({2,5} : Finset (Fin 6)) ∧
    (univ.filter fun i => frozen (vertex i) 1).card = 2 := by
  have h (i : Fin 6) := frozen_patch (vertex_gap i)
  have he : (univ.filter fun i => frozen (vertex i) 1) = ({2,5} : Finset (Fin 6)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases hi : i = 2 ∨ i = 5
    · exact iff_of_true (by simpa only [fraction,ite_eq_left hi] using h i) hi
    · exact iff_of_false (incompatible i (by simpa only [fraction,ite_eq_right hi] using h i)) hi
  refine ⟨fun i => ⟨at_separated (vertex_gap i),h i⟩,he,?_⟩
  rw [he]
  decide

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Corners
