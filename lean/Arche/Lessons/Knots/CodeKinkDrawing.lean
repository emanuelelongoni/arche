import Arche.Lessons.Knots.CodeDrawing

/-! The definition `Drawing` has examples: the circle with one kink, drawn as two triangles that meet
in one crossing. -/
namespace Arche.Lessons.Knots.CodeKinkDrawing

open TauCeti CodeSides CodeDrawing

noncomputable section

/-- The two triangles, each read from both of its ends at the crossing `(0, 0)`. -/
def vertex : ℕ → ℕ → ℝ × ℝ
  | 0, 1 => (1, 0)
  | 0, 2 => (0, 1)
  | 1, 1 => (0, 1)
  | 1, 2 => (1, 0)
  | 2, 1 => (-1, 0)
  | 2, 2 => (0, -1)
  | 3, 1 => (0, -1)
  | 3, 2 => (-1, 0)
  | _, _ => (0, 0)

theorem slot (s : Fin 4) : PDCode.crossingSlotEquiv 1 (0, s) = s :=
  Fin.ext (by rw [PDCode.crossingSlotEquiv_apply_val]; simp)

theorem e_kink (h : Fin 4) : e PDCode.kink h = PDCode.slotSmoothing true h := by
  have := PDCode.kink_edgePair_apply 0 h
  rwa [slot, slot] at this

theorem r_kink (h : Fin 4) : r PDCode.kink h = h + 1 := by
  have := PDCode.kink.crossingRotation_crossing 0 h
  rw [PDCode.crossing_apply, PDCode.kink_halfEdge] at this
  simpa only [slot, Equiv.Perm.one_apply] using this

theorem e_val (h : Fin 4) : (e PDCode.kink h).val = [1, 0, 3, 2][h.val]! := by
  rw [e_kink, PDCode.slotSmoothing_true]; revert h; decide

/-- The kinked circle has a drawing. -/
def drawing : Drawing PDCode.kink where
  pos _ := (0, 0)
  len _ := 3
  pt h k := vertex h.val k
  pos_injective _ _ _ := Subsingleton.elim _ _
  len_pos _ := by norm_num
  pt_zero h := by
    change Fin 4 at h
    fin_cases h <;> rfl
  len_e _ := rfl
  pt_e h k hk := by
    change Fin 4 at h
    rw [e_val h]
    fin_cases h <;> interval_cases k <;> simp [vertex]
  pt_ne h k hk := by
    change Fin 4 at h
    fin_cases h <;> interval_cases k <;> simp [vertex]
  meet h k h' k' hk hk' h1 h2 p hp hp' := by
    change Fin 4 at h h'
    rw [Fin.ext_iff, e_val h] at h2
    rw [segment_eq_image'] at hp hp'
    obtain ⟨a, ⟨a0, a1⟩, rfl⟩ := hp
    obtain ⟨b, ⟨b0, b1⟩, hb⟩ := hp'
    rw [Prod.ext_iff] at hb
    fin_cases h <;> interval_cases k <;> fin_cases h' <;> interval_cases k' <;>
      simp [vertex] at h1 h2 hb ⊢ <;> first
        | (left; linarith)
        | (right; linarith)
        | (right; constructor <;> linarith)
  start h k h' k' hk hk' H := by
    change Fin 4 at h h'
    rw [Fin.ext_iff (b := e PDCode.kink h), e_val h]
    have : crossingOf PDCode.kink h' = crossingOf PDCode.kink h := Subsingleton.elim _ _
    simp only [this]
    fin_cases h <;> interval_cases k <;> fin_cases h' <;> interval_cases k' <;>
      simp [vertex] at H ⊢ <;> norm_num at H
  straight h := by
    change Fin 4 at h
    refine ⟨1, one_pos, ?_⟩
    rw [r_kink h, r_kink]
    fin_cases h <;> simp [vertex]
  turn h := by
    change Fin 4 at h
    rw [r_kink h]
    fin_cases h <;> simp [vertex, det]

end

end Arche.Lessons.Knots.CodeKinkDrawing
