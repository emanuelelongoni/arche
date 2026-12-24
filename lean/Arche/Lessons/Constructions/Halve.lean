import Arche.Lessons.Constructions.RulerOnly

/-! The midpoint with a parallel, `x.geo.constructions.halve`. -/

noncomputable section
namespace Arche.Lessons.Constructions.Halve
open Ruler

/-- `T` lies on the other side of the line `CD` than `A`. -/
def Opposite (C D A T : Pt) : Prop :=
  ((D.1 - C.1) * (T.2 - C.2) - (D.2 - C.2) * (T.1 - C.1)) *
    ((D.1 - C.1) * (A.2 - C.2) - (D.2 - C.2) * (A.1 - C.1)) < 0

/-- `q` is the intersection of the different lines `ab` and `cd`. -/
def Meet (a b c d q : Pt) : Prop :=
  a ≠ b ∧ c ≠ d ∧ Line a b ≠ Line c d ∧ q ∈ Line a b ∧ q ∈ Line c d

theorem meet_of {a b c d q : Pt} (h : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1))
    (h1 : q ∈ Line a b) (h2 : q ∈ Line c d) : Meet a b c d q :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h, line_ne h, h1, h2⟩

/-- Steps 1 and 2: the construction succeeds for every `T` on the other side of `CD`. -/
theorem every_choice {A B C D T : Pt} (hC : C ∉ Line A B) (hCD : C ≠ D)
    (par : ∃ t : ℝ, D = C + t • (B - A)) (hT : Opposite C D A T) :
    ∃ P Q X, Meet T A C D P ∧ Meet T B C D Q ∧ Meet A Q B P X ∧
      Meet T X A B (midpoint ℝ A B) := by
  obtain ⟨V, rfl⟩ : ∃ V, B = A + V := ⟨B - A, by simp⟩
  obtain ⟨W, rfl⟩ : ∃ W, C = A + W := ⟨C - A, by simp⟩
  obtain ⟨t, rfl⟩ := par
  have hV : V.1 * W.2 - V.2 * W.1 ≠ 0 := by simpa [Line, sub_eq_zero] using hC
  have t0 : t ≠ 0 := by rintro rfl; simp at hCD
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, T = A + x • V + y • W := by
    generalize hδ : V.1 * W.2 - V.2 * W.1 = δ at hV
    refine ⟨((T.1 - A.1) * W.2 - (T.2 - A.2) * W.1) / δ,
      (V.1 * (T.2 - A.2) - V.2 * (T.1 - A.1)) / δ, ?_⟩
    ext <;> simp <;> field_simp <;> rw [← hδ] <;> ring
  have hy : 1 < y := by
    have : -(t * (V.1 * W.2 - V.2 * W.1)) ^ 2 * (y - 1) < 0 := by
      unfold Opposite at hT
      convert hT using 1; simp; ring
    have : 0 < (t * (V.1 * W.2 - V.2 * W.1)) ^ 2 := by positivity
    nlinarith
  have y0 : y ≠ 0 := by linarith
  have y1 : y - 1 ≠ 0 := by linarith
  have y2 : 2 * y - 1 ≠ 0 := by linarith
  have y3 : y * 2 - 1 ≠ 0 := by linarith
  have mid : midpoint ℝ A (A + V) = A + (1 / 2 : ℝ) • V := by
    rw [midpoint_eq_smul_add]; ext <;> simp <;> ring
  rw [mid]
  -- With the origin in `T` these are `P = kA`, `Q = kB`, `X = k/(1+k) (A+B)`, where `k = (y-1)/y`.
  refine ⟨A + (x / y) • V + W, A + (x / y + (y - 1) / y) • V + W,
    A + ((x + y - 1) / (2 * y - 1)) • V + (y / (2 * y - 1)) • W,
    meet_of ?_ ?_ ?_, meet_of ?_ ?_ ?_, meet_of ?_ ?_ ?_, meet_of ?_ ?_ ?_⟩
  · intro h
    apply mul_ne_zero (mul_ne_zero t0 y0) hV
    simp at h
    linear_combination h
  · simp [Line]; field_simp; ring
  · simp [Line]; ring
  · intro h
    apply mul_ne_zero (mul_ne_zero t0 y0) hV
    simp at h
    linear_combination h
  · simp [Line]; field_simp; ring
  · simp [Line]; ring
  · intro h
    apply mul_ne_zero (mul_ne_zero y0 y2) hV
    simp at h
    field_simp at h
    linear_combination h
  · simp [Line]; field_simp; ring
  · simp [Line]; field_simp; ring
  · intro h
    apply mul_ne_zero (mul_ne_zero y0 y1) hV
    simp at h
    field_simp at h
    linear_combination h / 2
  · simp [Line]; field_simp; ring
  · simp [Line]; ring

/-- `x.geo.constructions.halve.solution`. For `A ≠ B` and marked points `C ≠ D` of a line parallel
to `AB` and different from it: the allowed points `T` form a nonempty open set, the construction
of the answer gives the midpoint for each of them, so the midpoint can be constructed; and it
cannot be constructed from `A` and `B` alone. -/
theorem halve {A B C D : Pt} (hAB : A ≠ B) (hC : C ∉ Line A B) (hCD : C ≠ D)
    (par : ∃ t : ℝ, D = C + t • (B - A)) :
    (IsOpen {T | Opposite C D A T} ∧ {T | Opposite C D A T}.Nonempty ∧
      ∀ T, Opposite C D A T → ∃ P Q X, Meet T A C D P ∧ Meet T B C D Q ∧ Meet A Q B P X ∧
        Meet T X A B (midpoint ℝ A B)) ∧
    Con ∅ {A, B, C, D} (midpoint ℝ A B) ∧ ¬ Con ∅ {A, B} (midpoint ℝ A B) := by
  have o : IsOpen {T | Opposite C D A T} := by
    unfold Opposite; exact isOpen_lt (by fun_prop) continuous_const
  have n : {T | Opposite C D A T}.Nonempty := by
    refine ⟨A + (2 : ℝ) • (C - A), ?_⟩
    obtain ⟨t, rfl⟩ := par
    have t0 : t ≠ 0 := by rintro rfl; simp at hCD
    have hV : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := by
      simpa [Line, sub_eq_zero] using hC
    have : 0 < (t * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1))) ^ 2 := by positivity
    simp [Opposite]
    linarith
  have all := fun T => every_choice (T := T) hC hCD par
  refine ⟨⟨o, n, all⟩, .free o n fun T hT => ?_, RulerOnly.midpoint_not hAB⟩
  obtain ⟨P, Q, X, ⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩,
    ⟨d1, d2, d3, d4, d5⟩⟩ := all T hT
  refine .cross (by simp) (by simp) (by simp) (by simp) a1 a2 a3 a4 a5 ?_
  refine .cross (by simp) (by simp) (by simp) (by simp) b1 b2 b3 b4 b5 ?_
  refine .cross (by simp) (by simp) (by simp) (by simp) c1 c2 c3 c4 c5 ?_
  exact .cross (by simp) (by simp) (by simp) (by simp) d1 d2 d3 d4 d5 (.mem (by simp))

end Arche.Lessons.Constructions.Halve
