import Arche.Lessons.Next.N5Mutual.Polygons

/-! `x.nt.mutual.root-thirteen.solution`: the square root of `13` as a signed sum of cosines. -/

namespace Arche.Lessons.Next.N5Mutual.RootThirteen

open Finset Complex Reciprocity.GaussSums Polygons

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The cosine `C_k = cos (2πk/13)`. -/
noncomputable def C (k : ℕ) : ℝ := Real.cos (2 * Real.pi * k / 13)

/-- The squares of `1, …, 6` are `1, 4, 9, 3, 12, 10`. -/
lemma six_squares : (1 : ZMod 13) ^ 2 = 1 ∧ (2 : ZMod 13) ^ 2 = 4 ∧ (3 : ZMod 13) ^ 2 = 9 ∧
    (4 : ZMod 13) ^ 2 = 3 ∧ (5 : ZMod 13) ^ 2 = 12 ∧ (6 : ZMod 13) ^ 2 = 10 := by decide

/-- The nonzero squares are the classes of `±1`, `±3` and `±4`. -/
lemma squares : ({t : ZMod 13 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 13)) =
    {1, -1, 3, -3, 4, -4} := by decide

/-- The classes `t` and `-t` have the same sign. -/
lemma even (t : ZMod 13) : quadraticChar (ZMod 13) (-t) = quadraticChar (ZMod 13) t := by
  rw [sign_at squares, sign_at squares]
  revert t
  decide

/-- The signs at the places `0, …, 12`. -/
def sign (k : ℕ) : ℤ := if k = 0 then 0 else if k ∈ [1, 3, 4, 9, 10, 12] then 1 else -1

lemma sum_thirteen (z : ℂ) : g z (1 : ZMod 13) =
    z - z ^ 2 + z ^ 3 + z ^ 4 - z ^ 5 - z ^ 6 - z ^ 7 - z ^ 8 + z ^ 9 + z ^ 10 - z ^ 11
      + z ^ 12 := by
  unfold g
  simp_rw [sign_at squares, one_mul]
  have signs : ∀ t : ZMod 13, (if t = 0 then (0 : ℤ) else
      if t ∈ ({1, -1, 3, -3, 4, -4} : Finset (ZMod 13)) then 1 else -1) = sign t.val := by decide
  simp_rw [signs]
  have places : ∑ t : ZMod 13, (sign t.val : ℂ) * z ^ t.val =
      ∑ k ∈ range 13, (sign k : ℂ) * z ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => (sign k : ℂ) * z ^ k) 13
  rw [places]
  simp [sum_range_succ, sign]
  ring

/-- `ζ^k + ζ^(13-k) = 2 C_k`. -/
lemma pair (k l : ℕ) (e : k + l = 13) : corner 13 ^ k + corner 13 ^ l = 2 * C k := by
  have r := reflected 13 k l (by norm_num) e
  rw [corner_pow, corner_pow, r.1, r.2, C]
  push_cast
  ring

/-- Step 1. -/
lemma value : g (corner 13) (1 : ZMod 13) =
    ((2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6) : ℝ) : ℂ) := by
  rw [sum_thirteen]
  push_cast
  linear_combination pair 1 12 rfl - pair 2 11 rfl + pair 3 10 rfl + pair 4 9 rfl
    - pair 5 8 rfl - pair 6 7 rfl

/-- Step 2: `-1` is a square, so the square of the sum is `13`. -/
lemma square : legendreSym 13 (-1) = 1 ∧ g (corner 13) (1 : ZMod 13) ^ 2 = 13 := by
  have minusOne : legendreSym 13 (-1) = 1 :=
    (legendreSym.eq_one_iff 13 (by decide)).mpr ⟨5, by decide⟩
  have root := corner_root 13 (by norm_num)
  have law := (gaussSquare (p := 13) (by norm_num) root.1 root.2).2
  have sign : ((-1 : ℂ) ^ ((13 - 1) / 2)) = (legendreSym 13 (-1) : ℂ) := by
    rw [minus (p := 13) (by norm_num)]
    push_cast
    norm_num
  rw [sign, minusOne] at law
  exact ⟨minusOne, by simpa using law⟩

/-- The cosine decreases on `[0, π]`, so `C_k` decreases for `k ≤ 6`. -/
lemma decreasing (k l : ℕ) (h : k < l) (b : l ≤ 6) : C l < C k := by
  have pi := Real.pi_pos
  have h' : (k : ℝ) < l := by exact_mod_cast h
  have b' : (l : ℝ) ≤ 6 := by exact_mod_cast b
  refine Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)

/-- Step 3. -/
lemma positive : 0 < C 1 - C 2 ∧ 0 < C 4 - C 5 ∧ 0 < C 3 ∧ C 6 < 0 ∧
    0 < 2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6) := by
  have pi := Real.pi_pos
  have a := decreasing 1 2 (by norm_num) (by norm_num)
  have b := decreasing 4 5 (by norm_num) (by norm_num)
  have c : 0 < C 3 := by
    apply Real.cos_pos_of_mem_Ioo
    push_cast
    constructor <;> linarith
  have d : C 6 < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> push_cast <;> linarith
  exact ⟨by linarith, by linarith, c, d, by linarith⟩

/-- x.nt.mutual.root-thirteen.solution: the signs are plus at `1`, `3` and `4`. -/
theorem rootThirteen :
    ({t : ZMod 13 | t ≠ 0 ∧ ∃ r, r * r = t} : Finset (ZMod 13)) = {1, -1, 3, -3, 4, -4} ∧
    g (corner 13) (1 : ZMod 13) = ((2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6) : ℝ) : ℂ) ∧
    g (corner 13) (1 : ZMod 13) ^ 2 = 13 ∧
    0 < 2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6) ∧
    √13 = 2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6) := by
  have pos := positive.2.2.2.2
  refine ⟨squares, value, square.2, pos, ?_⟩
  have real : (2 * (C 1 - C 2 + C 3 + C 4 - C 5 - C 6)) ^ 2 = 13 := by
    have s := square.2
    rw [value] at s
    exact_mod_cast s
  rw [← real, Real.sqrt_sq pos.le]

end Arche.Lessons.Next.N5Mutual.RootThirteen
