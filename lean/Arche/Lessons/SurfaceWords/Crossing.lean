import Arche.Lessons.SurfaceWords.Calculus

/-! top.surfaces.normal-form.proof, Step 3: if all corners of `aXa⁻¹Y` are one point, some letter occurs
in `X` and in `Y`. Otherwise the closed part of the border that belongs to `X` would only be glued to
itself, and it contains the end of the side `a`, but not its start. -/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Calculus
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
namespace Arche.Lessons.SurfaceWords.Crossing

variable {α : Type*}

/-- The points of the border between the corners `1` and `m + 1`. -/
def Arc (n m : ℕ) (p : Disc) : Prop := ∃ x : ℝ, 1 ≤ x ∧ x ≤ m + 1 ∧ p = circ n x

lemma arc_iff {n m : ℕ} (h : m + 1 < n) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ n) :
    Arc n m (circ n x) ↔ 1 ≤ x ∧ x ≤ m + 1 := by
  have h' : (m : ℝ) + 1 < n := by exact_mod_cast h
  refine ⟨?_, fun ⟨a, b⟩ => ⟨x, a, b, rfl⟩⟩
  rintro ⟨y, a, b, e⟩
  rcases hx.lt_or_eq with lt | rfl
  · obtain rfl := circ_inj (by omega) ⟨h0, lt⟩ ⟨by linarith, by linarith⟩ e
    exact ⟨a, b⟩
  · rw [circ_zero n (by omega)] at e
    have := circ_inj (k := n) (by omega) ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
      ⟨by linarith, by linarith⟩ e
    linarith

theorem crossing (a : α × Bool) (X Y : Word α) (aX : a.1 ∉ names X) (aY : a.1 ∉ names Y)
    (one : (poly (a :: X ++ bar a :: Y)).OneCorner) : ∃ b ∈ names X, b ∈ names Y := by
  by_contra hn
  push Not at hn
  set W := a :: X ++ bar a :: Y with hW
  have len : W.length = X.length + Y.length + 2 := by simp [hW]; omega
  have hm : X.length + 1 < W.length := by omega
  -- the side with the number `i` and the point with the parameter `d` on it
  have side (i : ℕ) (hi : i < W.length) (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
      Arc W.length X.length (circ W.length (i + d)) ↔ 1 ≤ i + d ∧ i + d ≤ X.length + 1 := by
    have : (i : ℝ) + 1 ≤ W.length := by exact_mod_cast hi
    exact arc_iff hm (by positivity) (by linarith)
  have kind (i : ℕ) (hi : i < W.length) : (i = 0 ∧ W[i] = a) ∨ (i = X.length + 1 ∧ W[i] = bar a) ∨
      (1 ≤ i ∧ i ≤ X.length ∧ W[i].1 ∈ names X) ∨ (X.length + 2 ≤ i ∧ W[i].1 ∈ names Y) := by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact Or.inl ⟨rfl, rfl⟩
    rcases lt_trichotomy i (X.length + 1) with h | rfl | h
    · refine Or.inr (Or.inr (Or.inl ⟨h0, by omega, ?_⟩))
      have : W[i] = X[i - 1] := by
        simp only [hW]
        rw [List.getElem_append_left (by simp; omega), List.getElem_cons, dite_eq_right (by omega)]
      rw [this]
      exact List.mem_map_of_mem (List.getElem_mem _)
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      simp only [hW]
      rw [List.getElem_append_right (by simp)]
      simp
    · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
      have : W[i] = Y[i - (X.length + 2)]'(by omega) := by
        simp only [hW]
        rw [List.getElem_append_right (by simp; omega), List.getElem_cons, dite_eq_right (by simp; omega)]
        congr 1
      rw [this]
      exact List.mem_map_of_mem (List.getElem_mem _)
  -- the property to belong to the arc respects the gluing
  have key (i j : Fin W.length) (t : unitInterval) (h : W[(i : ℕ)].1 = W[(j : ℕ)].1) :
      Arc W.length X.length ((poly W).path i t) → Arc W.length X.length ((poly W).path j t) := by
    change Arc _ _ (circ _ ((i : ℕ) + dir W[(i : ℕ)].2 t)) → Arc _ _ (circ _ ((j : ℕ) + dir W[(j : ℕ)].2 t))
    have mi := dir_mem W[(i : ℕ)].2 t
    have mj := dir_mem W[(j : ℕ)].2 t
    rw [side i i.2 _ mi.1 mi.2, side j j.2 _ mj.1 mj.2]
    have cast (n k : ℕ) (h : n ≤ k) : (n : ℝ) ≤ k := by exact_mod_cast h
    have pos := Nat.cast_nonneg (α := ℝ) X.length
    rcases kind i i.2 with ⟨ei, wi⟩ | ⟨ei, wi⟩ | ⟨ei, ei', wi⟩ | ⟨ei, wi⟩ <;>
    rcases kind j j.2 with ⟨ej, wj⟩ | ⟨ej, wj⟩ | ⟨ej, ej', wj⟩ | ⟨ej, wj⟩
    · rw [wi, wj, ei, ej]; exact id
    · rw [wi, wj, ei, ej]
      rw [wi] at mi
      change _ → 1 ≤ _ + dir (!a.2) t ∧ _ + dir (!a.2) t ≤ _
      rw [dir_not]; push_cast
      rintro ⟨p, q⟩; constructor <;> linarith [mi.1, mi.2]
    · exact absurd (by rw [← h, wi] at wj; exact wj) aX
    · exact absurd (by rw [← h, wi] at wj; exact wj) aY
    · rw [wi, wj, ei, ej]
      rw [wj] at mj
      change 1 ≤ _ + dir (!a.2) t ∧ _ + dir (!a.2) t ≤ _ → _
      rw [dir_not]; push_cast
      rintro ⟨p, q⟩; constructor <;> linarith [mj.1, mj.2]
    · rw [wi, wj, ei, ej]; exact id
    · exact absurd (by rw [← h, wi] at wj; exact wj) aX
    · exact absurd (by rw [← h, wi] at wj; exact wj) aY
    · exact absurd (by rw [h, wj] at wi; exact wi) aX
    · exact absurd (by rw [h, wj] at wi; exact wi) aX
    · intro _
      have := cast _ _ ej; have := cast _ _ ej'
      push_cast at *
      constructor <;> linarith [mj.1, mj.2]
    · exact absurd (h ▸ wj) (hn _ wi)
    · exact absurd (by rw [h, wj] at wi; exact wi) aY
    · exact absurd (by rw [h, wj] at wi; exact wi) aY
    · exact absurd (h ▸ wi) (hn _ wj)
    · rintro ⟨-, q⟩
      have := cast _ _ ei
      push_cast at *
      linarith [mi.1, mi.2]
  -- so the corners `0` and `1` are different points
  obtain ⟨p, hp⟩ := (oneCorner_poly W).mp one
  have e : (poly W).pt (circ W.length 0) = (poly W).pt (circ W.length 1) := by
    have h0 := hp 0 (by omega)
    have h1 := hp 1 (by omega)
    rw [Nat.cast_zero] at h0; rw [Nat.cast_one] at h1
    exact h0.trans h1.symm
  have := congrArg (Quot.lift (Arc W.length X.length) (by
    rintro _ _ ⟨i, j, t, h, rfl, rfl⟩
    exact propext ⟨key i j t h, key j i t h.symm⟩)) e
  change Arc _ _ _ = Arc _ _ _ at this
  have n0 : (1 : ℝ) ≤ W.length := by exact_mod_cast (by omega : 1 ≤ W.length)
  rw [arc_iff hm le_rfl (by linarith), arc_iff hm zero_le_one n0] at this
  have := this.mpr ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) X.length]⟩
  linarith [this.1]

end Arche.Lessons.SurfaceWords.Crossing
