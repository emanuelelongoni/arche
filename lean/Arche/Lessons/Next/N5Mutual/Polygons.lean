import Arche.Lessons.Reciprocity.GaussSums

/-! `nt.mutual.eg-pentagon`: the quadratic Gauss sums of `5` and `7` in the complex plane. -/

namespace Arche.Lessons.Next.N5Mutual.Polygons

open Finset Complex Reciprocity.GaussSums

/-- The corner `e^{2πi/p}`. -/
noncomputable def corner (p : ℕ) : ℂ := exp (2 * Real.pi * I / p)

lemma corner_pow (p k : ℕ) :
    corner p ^ k = (Real.cos (2 * Real.pi * k / p) : ℂ) + Real.sin (2 * Real.pi * k / p) * I := by
  rw [corner, ← exp_natCast_mul, ofReal_cos, ofReal_sin, ← exp_mul_I]
  congr 1
  push_cast
  ring

lemma corner_root (p : ℕ) (h : 1 < p) : corner p ^ p = 1 ∧ corner p ≠ 1 := by
  have r := isPrimitiveRoot_exp p (by omega)
  exact ⟨r.pow_eq_one, r.ne_one h⟩

/-- The cosine and the sine at the corner opposite in the real axis. -/
lemma reflected (p k l : ℕ) (h : 0 < p) (e : k + l = p) :
    Real.cos (2 * Real.pi * l / p) = Real.cos (2 * Real.pi * k / p) ∧
    Real.sin (2 * Real.pi * l / p) = -Real.sin (2 * Real.pi * k / p) := by
  have ne : (p : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have angle : 2 * Real.pi * l / p = 2 * Real.pi - 2 * Real.pi * k / p := by
    have : (k : ℝ) + l = p := by exact_mod_cast e
    field_simp
    linear_combination this
  rw [angle, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  exact ⟨rfl, rfl⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma squares_five : ({t : ZMod 5 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 5)) = {1, 4} := by decide

lemma squares_seven : ({t : ZMod 7 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 7)) = {1, 2, 4} := by
  decide

/-- The sign at a corner is read off from the list of the nonzero squares. -/
lemma sign_at {p : ℕ} [Fact p.Prime] {s : Finset (ZMod p)}
    (h : ({t : ZMod p | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod p)) = s) (t : ZMod p) :
    quadraticChar (ZMod p) t = if t = 0 then 0 else if t ∈ s then 1 else -1 := by
  rw [quadraticChar_apply, quadraticCharFun]
  by_cases z : t = 0
  · simp [z]
  · have m : t ∈ s ↔ IsSquare t := by
      rw [← h, mem_filter]
      simp only [mem_univ, true_and, z, not_false_eq_true, ne_eq]
      exact ⟨fun ⟨r, e⟩ => ⟨r, e.symm⟩, fun ⟨r, e⟩ => ⟨r, e.symm⟩⟩
    simp [z, m]

lemma sum_five (z : ℂ) : g z (1 : ZMod 5) = z - z ^ 2 - z ^ 3 + z ^ 4 := by
  unfold g
  simp_rw [sign_at squares_five, one_mul]
  have places (f : ZMod 5 → ℂ) : ∑ t, f t = f 0 + f 1 + f 2 + f 3 + f 4 :=
    Fin.sum_univ_five f
  rw [places]
  rw [show (if (0 : ZMod 5) = 0 then (0 : ℤ) else if (0 : ZMod 5) ∈ ({1, 4} : Finset (ZMod 5))
    then 1 else -1) = 0 by decide, show (0 : ZMod 5).val = 0 from rfl]
  rw [show (if (1 : ZMod 5) = 0 then (0 : ℤ) else if (1 : ZMod 5) ∈ ({1, 4} : Finset (ZMod 5))
    then 1 else -1) = 1 by decide, show (1 : ZMod 5).val = 1 from rfl]
  rw [show (if (2 : ZMod 5) = 0 then (0 : ℤ) else if (2 : ZMod 5) ∈ ({1, 4} : Finset (ZMod 5))
    then 1 else -1) = -1 by decide, show (2 : ZMod 5).val = 2 from rfl]
  rw [show (if (3 : ZMod 5) = 0 then (0 : ℤ) else if (3 : ZMod 5) ∈ ({1, 4} : Finset (ZMod 5))
    then 1 else -1) = -1 by decide, show (3 : ZMod 5).val = 3 from rfl]
  rw [show (if (4 : ZMod 5) = 0 then (0 : ℤ) else if (4 : ZMod 5) ∈ ({1, 4} : Finset (ZMod 5))
    then 1 else -1) = 1 by decide, show (4 : ZMod 5).val = 4 from rfl]
  push_cast
  ring

lemma sum_seven (z : ℂ) : g z (1 : ZMod 7) = z + z ^ 2 - z ^ 3 + z ^ 4 - z ^ 5 - z ^ 6 := by
  unfold g
  simp_rw [sign_at squares_seven, one_mul]
  have places (f : ZMod 7 → ℂ) : ∑ t, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    Fin.sum_univ_seven f
  rw [places]
  rw [show (if (0 : ZMod 7) = 0 then (0 : ℤ) else if (0 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = 0 by decide, show (0 : ZMod 7).val = 0 from rfl]
  rw [show (if (1 : ZMod 7) = 0 then (0 : ℤ) else if (1 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = 1 by decide, show (1 : ZMod 7).val = 1 from rfl]
  rw [show (if (2 : ZMod 7) = 0 then (0 : ℤ) else if (2 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = 1 by decide, show (2 : ZMod 7).val = 2 from rfl]
  rw [show (if (3 : ZMod 7) = 0 then (0 : ℤ) else if (3 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = -1 by decide, show (3 : ZMod 7).val = 3 from rfl]
  rw [show (if (4 : ZMod 7) = 0 then (0 : ℤ) else if (4 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = 1 by decide, show (4 : ZMod 7).val = 4 from rfl]
  rw [show (if (5 : ZMod 7) = 0 then (0 : ℤ) else if (5 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = -1 by decide, show (5 : ZMod 7).val = 5 from rfl]
  rw [show (if (6 : ZMod 7) = 0 then (0 : ℤ) else if (6 : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7))
    then 1 else -1) = -1 by decide, show (6 : ZMod 7).val = 6 from rfl]
  push_cast
  ring

/-- nt.mutual.eg-pentagon, the pentagon. -/
theorem pentagon :
    let z := corner 5
    let c := 2 * Real.cos (2 * Real.pi / 5) - 2 * Real.cos (4 * Real.pi / 5)
    ({t : ZMod 5 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 5)) = {1, 4} ∧
    g z (1 : ZMod 5) = z - z ^ 2 - z ^ 3 + z ^ 4 ∧
    g z (1 : ZMod 5) = c ∧ g z (1 : ZMod 5) ^ 2 = 5 ∧
    0 < Real.cos (2 * Real.pi / 5) ∧ Real.cos (4 * Real.pi / 5) < 0 ∧
    c = √5 := by
  intro z c
  have pi := Real.pi_pos
  have value : g z (1 : ZMod 5) = c := by
    have r₁ := reflected 5 1 4 (by norm_num) rfl
    have r₂ := reflected 5 2 3 (by norm_num) rfl
    have p₁ := corner_pow 5 1
    rw [pow_one] at p₁
    rw [sum_five]
    simp only [z]
    rw [corner_pow 5 2, corner_pow 5 3, corner_pow 5 4, p₁, r₁.1, r₁.2, r₂.1, r₂.2]
    have a₁ : 2 * Real.pi * (1 : ℕ) / (5 : ℕ) = 2 * Real.pi / 5 := by push_cast; ring
    have a₂ : 2 * Real.pi * (2 : ℕ) / (5 : ℕ) = 4 * Real.pi / 5 := by push_cast; ring
    rw [a₁, a₂]
    simp only [c]
    push_cast
    ring
  have root := corner_root 5 (by norm_num)
  have square : g z (1 : ZMod 5) ^ 2 = 5 := by
    rw [(gaussSquare (p := 5) (by norm_num) root.1 root.2).2]
    norm_num
  have pos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have neg : Real.cos (4 * Real.pi / 5) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  refine ⟨squares_five, sum_five z, value, square, pos, neg, ?_⟩
  have real : c ^ 2 = 5 := by
    rw [value] at square
    exact_mod_cast square
  rw [← real, Real.sqrt_sq (by simp only [c]; linarith)]

/-- nt.mutual.eg-pentagon, the heptagon. -/
theorem heptagon :
    let z := corner 7
    let s := Real.sin (2 * Real.pi / 7) + Real.sin (4 * Real.pi / 7) - Real.sin (6 * Real.pi / 7)
    ({t : ZMod 7 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 7)) = {1, 2, 4} ∧
    g z (1 : ZMod 7) = z + z ^ 2 - z ^ 3 + z ^ 4 - z ^ 5 - z ^ 6 ∧
    (∀ t : ZMod 7, quadraticChar (ZMod 7) (-t) = -quadraticChar (ZMod 7) t) ∧
    g z (1 : ZMod 7) = 2 * I * s ∧ g z (1 : ZMod 7) ^ 2 = -7 ∧
    Real.sin (6 * Real.pi / 7) = Real.sin (Real.pi / 7) ∧
    Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) ∧ 0 < s ∧
    2 * Real.sin (2 * Real.pi / 7) + 2 * Real.sin (4 * Real.pi / 7) -
      2 * Real.sin (6 * Real.pi / 7) = √7 := by
  intro z s
  have pi := Real.pi_pos
  have value : g z (1 : ZMod 7) = 2 * I * s := by
    have r₁ := reflected 7 1 6 (by norm_num) rfl
    have r₂ := reflected 7 2 5 (by norm_num) rfl
    have r₃ := reflected 7 3 4 (by norm_num) rfl
    have p₁ := corner_pow 7 1
    rw [pow_one] at p₁
    rw [sum_seven]
    simp only [z]
    rw [corner_pow 7 2, corner_pow 7 3, corner_pow 7 4, corner_pow 7 5, corner_pow 7 6, p₁,
      r₁.1, r₁.2, r₂.1, r₂.2, r₃.1, r₃.2]
    have a₁ : 2 * Real.pi * (1 : ℕ) / (7 : ℕ) = 2 * Real.pi / 7 := by push_cast; ring
    have a₂ : 2 * Real.pi * (2 : ℕ) / (7 : ℕ) = 4 * Real.pi / 7 := by push_cast; ring
    have a₃ : 2 * Real.pi * (3 : ℕ) / (7 : ℕ) = 6 * Real.pi / 7 := by push_cast; ring
    rw [a₁, a₂, a₃]
    simp only [s]
    push_cast
    ring
  have root := corner_root 7 (by norm_num)
  have square : g z (1 : ZMod 7) ^ 2 = -7 := by
    rw [(gaussSquare (p := 7) (by norm_num) root.1 root.2).2]
    norm_num
  have odd (t : ZMod 7) : quadraticChar (ZMod 7) (-t) = -quadraticChar (ZMod 7) t := by
    rw [sign_at squares_seven, sign_at squares_seven]
    revert t
    decide
  have mirror : Real.sin (6 * Real.pi / 7) = Real.sin (Real.pi / 7) := by
    rw [← Real.sin_pi_sub]
    congr 1
    ring
  have less : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have second : 0 < Real.sin (4 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have pos : 0 < s := by simp only [s]; linarith
  refine ⟨squares_seven, sum_seven z, odd, value, square, mirror, less, pos, ?_⟩
  have real : (2 * s) ^ 2 = 7 := by
    rw [value] at square
    have e : ((2 * s) ^ 2 : ℂ) = 7 := by linear_combination -square + 4 * (s : ℂ) ^ 2 * I_sq
    exact_mod_cast e
  have last : √7 = 2 * s := by rw [← real, Real.sqrt_sq (by linarith)]
  rw [last]
  simp only [s]
  ring

/-- What one sees: the sign of the square is `(-1/p)`, and the reflection `t ↦ -t` in the real axis
multiplies all signs at the corners by `(-1/p)`. -/
theorem reflection :
    (∀ (p : ℕ) [Fact p.Prime], (∀ k : ℕ, k ≤ p →
        (starRingEnd ℂ) (corner p ^ k) = corner p ^ (p - k)) ∧
      ∀ t : ℤ, legendreSym p (-t) = legendreSym p (-1) * legendreSym p t) ∧
    legendreSym 5 (-1) = 1 ∧ legendreSym 7 (-1) = -1 ∧
    g (corner 5) (1 : ZMod 5) ^ 2 = (legendreSym 5 (-1) : ℂ) * 5 ∧
    g (corner 7) (1 : ZMod 7) ^ 2 = (legendreSym 7 (-1) : ℂ) * 7 := by
  have five : legendreSym 5 (-1) = 1 := by rw [minus (by norm_num)]; norm_num
  have seven : legendreSym 7 (-1) = -1 := by rw [minus (by norm_num)]; norm_num
  refine ⟨fun p P => ⟨fun k h => ?_, fun t => ?_⟩, five, seven, ?_, ?_⟩
  · have r := reflected p k (p - k) P.out.pos (by omega)
    rw [corner_pow, corner_pow, r.1, r.2, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  · rw [← legendreSym.mul, neg_one_mul]
  · rw [pentagon.2.2.2.1, five]; norm_num
  · rw [heptagon.2.2.2.2.1, seven]; norm_num

/-- nt.mutual.eg-pentagon: the pentagon, the heptagon and what one sees. -/
theorem polygons :
    type_of% pentagon ∧ type_of% heptagon ∧ type_of% reflection :=
  ⟨pentagon, heptagon, reflection⟩

end Arche.Lessons.Next.N5Mutual.Polygons
