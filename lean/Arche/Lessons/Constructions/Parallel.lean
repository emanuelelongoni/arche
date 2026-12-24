import Arche.Lessons.Constructions.Ruler

/-! The complete quadrilateral, `geo.constructions.parallel`. -/

noncomputable section
namespace Arche.Lessons.Constructions.Parallel
open Ruler

/-- Step 2 for the points of step 1, with vectors: `B = A + V`, `P = A + W`, and the free point is
`T = A + β V + π W`. All intersections exist, the lines of each pair are different, and `R` is a
second point of the parallel. -/
theorem quadrilateral {A V W : Pt} (hV : V.1 * W.2 - V.2 * W.1 ≠ 0) {β π : ℝ} (h1 : β < 1)
    (hπ : 1 - β < π) :
    let s := π / (1 - β)
    let T := A + β • V + π • W
    let Q := A + s • W
    let X := A + ((s - 1) / (2 * s - 1)) • V + (s / (2 * s - 1)) • W
    let R := A + W + ((s - 1) / s) • V
    let M := A + (1 / 2 : ℝ) • V
    1 < s ∧
    (A ≠ A + W ∧ A + V ≠ T ∧ Line A (A + W) ≠ Line (A + V) T ∧ Q ∈ Line A (A + W) ∧
      Q ∈ Line (A + V) T) ∧
    (A + W ≠ A + V ∧ Q ≠ M ∧ Line (A + W) (A + V) ≠ Line Q M ∧ X ∈ Line (A + W) (A + V) ∧
      X ∈ Line Q M) ∧
    (A ≠ X ∧ Q ≠ A + V ∧ Line A X ≠ Line Q (A + V) ∧ R ∈ Line A X ∧ R ∈ Line Q (A + V)) := by
  intro s T Q X R M
  have b0 : 0 < 1 - β := by linarith
  have hs : 1 < s := (one_lt_div b0).mpr hπ
  have hπs : π = s * (1 - β) := (div_mul_cancel₀ _ b0.ne').symm
  clear_value s
  subst hπs
  have s0 : s ≠ 0 := by linarith
  have s1 : s - 1 ≠ 0 := by linarith
  have s2 : 2 * s - 1 ≠ 0 := by linarith
  have s3 : s * 2 - 1 ≠ 0 := by linarith
  -- Each pair of lines has directions with a determinant different from 0.
  have ne_of {a b : Pt} (c d : Pt)
      (h : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)) : a ≠ b := by
    rintro rfl; simp at h
  have ne_of' (a b : Pt) {c d : Pt}
      (h : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)) : c ≠ d := by
    rintro rfl; simp at h
  have e1 : ((A + W).1 - A.1) * (T.2 - (A + V).2) ≠ ((A + W).2 - A.2) * (T.1 - (A + V).1) := by
    intro h
    apply mul_ne_zero b0.ne' hV
    simp [T] at h
    linear_combination h
  have e2 : ((A + V).1 - (A + W).1) * (M.2 - Q.2) ≠ ((A + V).2 - (A + W).2) * (M.1 - Q.1) := by
    intro h
    apply mul_ne_zero s2 hV
    simp [M, Q] at h
    linear_combination -2 * h
  have e3 : (X.1 - A.1) * ((A + V).2 - Q.2) ≠ (X.2 - A.2) * ((A + V).1 - Q.1) := by
    intro h
    apply mul_ne_zero (mul_ne_zero s0 s0) hV
    simp [X, Q] at h
    field_simp at h
    linear_combination -h
  refine ⟨hs, ⟨ne_of _ _ e1, ne_of' _ _ e1, line_ne e1, ?_, ?_⟩,
    ⟨ne_of _ _ e2, ne_of' _ _ e2, line_ne e2, ?_, ?_⟩,
    ⟨ne_of _ _ e3, ne_of' _ _ e3, line_ne e3, ?_, ?_⟩⟩ <;>
    simp [Line, T, Q, X, R, M] <;> field_simp <;> ring

/-- `geo.constructions.parallel.proof`, in the form of the last paragraph of the statement: a point
that can be constructed with any second point `R` of the parallel can be constructed. -/
theorem parallel {Γ S : Set Pt} {A B P q : Pt} (hAB : A ≠ B) (hP : P ∉ Line A B)
    (hA : A ∈ S) (hM : midpoint ℝ A B ∈ S) (hB : B ∈ S) (hPS : P ∈ S)
    (h : ∀ R : Pt, R ≠ P → (∃ t : ℝ, R = P + t • (B - A)) → Con Γ (insert R S) q) :
    Con Γ S q := by
  obtain ⟨V, rfl⟩ : ∃ V, B = A + V := ⟨B - A, by simp⟩
  obtain ⟨W, rfl⟩ : ∃ W, P = A + W := ⟨P - A, by simp⟩
  have hV : V.1 * W.2 - V.2 * W.1 ≠ 0 := by
    simpa [Line, sub_eq_zero] using hP
  have V0 : V ≠ 0 := by simpa using hAB
  have mid : midpoint ℝ A (A + V) = A + (1 / 2 : ℝ) • V := by
    rw [midpoint_eq_smul_add]; ext <;> simp <;> ring
  rw [mid] at hM
  -- Step 1. The coordinates `β` and `π` of a point `T`; the choice is free in an open set.
  let D := V.1 * W.2 - V.2 * W.1
  let β : Pt → ℝ := fun T => ((T.1 - A.1) * W.2 - (T.2 - A.2) * W.1) / D
  let π : Pt → ℝ := fun T => (V.1 * (T.2 - A.2) - V.2 * (T.1 - A.1)) / D
  have co (x y : ℝ) : β (A + x • V + y • W) = x ∧ π (A + x • V + y • W) = y := by
    constructor <;> simp only [β, π] <;> rw [div_eq_iff hV] <;> simp <;> ring
  have cβ : Continuous β := by simp only [β]; fun_prop
  have cπ : Continuous π := by simp only [π]; fun_prop
  have o : IsOpen {T : Pt | 0 < β T ∧ β T < 1 ∧ 1 < π T} :=
    (isOpen_lt continuous_const cβ).and
      ((isOpen_lt cβ continuous_const).and (isOpen_lt continuous_const cπ))
  refine .free o ⟨A + (1 / 2 : ℝ) • V + (2 : ℝ) • W, ?_⟩ ?_
  · rw [Set.mem_ofPred_eq, (co _ _).1, (co _ _).2]; norm_num
  rintro T ⟨t0, t1, t2⟩
  have hT : T = A + β T • V + π T • W := by
    have hD : D ≠ 0 := hV
    ext <;> simp [β, π] <;> field_simp <;> simp only [D] <;> ring
  generalize β T = x at *
  generalize π T = y at *
  subst hT
  obtain ⟨hs, ⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩⟩ :=
    quadrilateral (A := A) hV t1 (by linarith : 1 - x < y)
  -- Mark `Q`, `X` and `R`.
  refine .cross (by simp [hA]) (by simp [hPS]) (by simp [hB]) (by simp) a1 a2 a3 a4 a5 ?_
  refine .cross (by simp [hPS]) (by simp [hB]) (by simp) (.inr (.inr hM)) b1 b2 b3 b4 b5 ?_
  refine .cross (by simp [hA]) (by simp) (by simp) (by simp [hB]) c1 c2 c3 c4 c5 ?_
  refine (h _ ?_ ⟨_, by rw [add_sub_cancel_left]⟩).mono (Set.insert_subset_insert ?_)
  · rw [Ne, add_eq_left, smul_eq_zero, not_or]
    exact ⟨div_ne_zero (by linarith) (by linarith), V0⟩
  · exact fun z hz => by simp [hz]

end Arche.Lessons.Constructions.Parallel
