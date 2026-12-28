import Arche.Lessons.Convex.Helly

/-! Certificate for `x.geo.helly.best-line.solution`: the line with the smallest greatest error. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.BestLine
open Finset

variable {ι : Type*} {x y : ι → ℝ}

/-- `e` is the error of the line `y = a x + b` for the points with the indices in `s`: the greatest
of the numbers `|y i - a x i - b|`. -/
def IsError (x y : ι → ℝ) (s : Set ι) (a b e : ℝ) : Prop :=
  IsGreatest ((fun i => |y i - a * x i - b|) '' s) e

/-- `e` is the smallest error of a line for the points with the indices in `s`. -/
def IsSmallest (x y : ι → ℝ) (s : Set ι) (e : ℝ) : Prop :=
  IsLeast {e | ∃ a b, IsError x y s a b e} e

/-- A line with an error of at most `e` exists, and no line has a smaller one. -/
lemma smallest_iff {s : Finset ι} (ne : s.Nonempty) {e : ℝ} : IsSmallest x y s e ↔
    (∃ a b, ∀ i ∈ s, |y i - a * x i - b| ≤ e) ∧ ∀ a b, ∃ i ∈ s, e ≤ |y i - a * x i - b| := by
  have ex (a b : ℝ) : ∃ i ∈ s, IsError x y s a b |y i - a * x i - b| := by
    obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => |y i - a * x i - b|) ne
    exact ⟨i, hi, ⟨i, hi, rfl⟩, by rintro _ ⟨j, hj, rfl⟩; exact h j hj⟩
  constructor
  · rintro ⟨⟨a, b, h⟩, low⟩
    refine ⟨⟨a, b, fun i hi => h.2 ⟨i, hi, rfl⟩⟩, fun a b => ?_⟩
    obtain ⟨i, hi, h⟩ := ex a b
    exact ⟨i, hi, low ⟨a, b, h⟩⟩
  · rintro ⟨⟨a, b, h⟩, low⟩
    have low' : ∀ e' ∈ {e | ∃ a b, IsError x y s a b e}, e ≤ e' := by
      rintro e' ⟨a, b, h'⟩
      obtain ⟨i, hi, hl⟩ := low a b
      exact hl.trans (h'.2 ⟨i, hi, rfl⟩)
    obtain ⟨i, hi, h'⟩ := ex a b
    have := le_antisymm (low' _ ⟨a, b, h'⟩) (h i hi)
    exact ⟨⟨a, b, this ▸ h'⟩, low'⟩

/-- Step 1. For three points let `h` be the signed vertical distance of the second from the line
through the others. Then `h = d₂ - l d₁ - (1 - l) d₃` for the deviations `d` from any line. -/
lemma lower {x₁ x₂ x₃ y₁ y₂ y₃ l : ℝ} (h0 : 0 < l) (h1 : l < 1) (hx : x₂ = l * x₁ + (1 - l) * x₃)
    (a b e : ℝ) (e₁ : |y₁ - a * x₁ - b| ≤ e) (e₂ : |y₂ - a * x₂ - b| ≤ e)
    (e₃ : |y₃ - a * x₃ - b| ≤ e) : |y₂ - l * y₁ - (1 - l) * y₃| ≤ 2 * e := by
  have h : y₂ - l * y₁ - (1 - l) * y₃ =
      (y₂ - a * x₂ - b) - l * (y₁ - a * x₁ - b) - (1 - l) * (y₃ - a * x₃ - b) := by
    rw [hx]; ring
  rw [abs_le] at e₁ e₂ e₃
  rw [h, abs_le]
  constructor <;> nlinarith

/-- The remark: the first step as a proof by a sum. If `2 e < h`, the functions `e + d₁`, `e - d₂` and
`e + d₃` of `a` and `b` have a weighted sum that is a negative constant. So no line has an error of at
most `e`. -/
lemma by_sum {x₁ x₂ x₃ y₁ y₂ y₃ l e : ℝ} (h0 : 0 < l) (h1 : l < 1)
    (hx : x₂ = l * x₁ + (1 - l) * x₃) (he : e < (y₂ - l * y₁ - (1 - l) * y₃) / 2) :
    (∀ a b, l * (e + (y₁ - a * x₁ - b)) + (1 - l) * (e + (y₃ - a * x₃ - b)) +
      (e - (y₂ - a * x₂ - b)) = 2 * e - (y₂ - l * y₁ - (1 - l) * y₃)) ∧
    2 * e - (y₂ - l * y₁ - (1 - l) * y₃) < 0 ∧
    ¬ ∃ a b, |y₁ - a * x₁ - b| ≤ e ∧ |y₂ - a * x₂ - b| ≤ e ∧ |y₃ - a * x₃ - b| ≤ e := by
  have sum (a b : ℝ) : l * (e + (y₁ - a * x₁ - b)) + (1 - l) * (e + (y₃ - a * x₃ - b)) +
      (e - (y₂ - a * x₂ - b)) = 2 * e - (y₂ - l * y₁ - (1 - l) * y₃) := by rw [hx]; ring
  have neg : 2 * e - (y₂ - l * y₁ - (1 - l) * y₃) < 0 := by linarith
  refine ⟨sum, neg, fun ⟨a, b, e₁, e₂, e₃⟩ => ?_⟩
  have p₁ := mul_nonneg h0.le (show 0 ≤ e + (y₁ - a * x₁ - b) by linarith [(abs_le.1 e₁).1])
  have p₃ := mul_nonneg (sub_pos.2 h1).le
    (show 0 ≤ e + (y₃ - a * x₃ - b) by linarith [(abs_le.1 e₃).1])
  linarith [sum a b, (abs_le.1 e₂).2]

/-- Part (a). -/
lemma part_a [DecidableEq ι] {i j k : ι} (hij : x i < x j) (hjk : x j < x k) {a b : ℝ}
    (hi : y i = a * x i + b) (hk : y k = a * x k + b) :
    IsSmallest x y ({i, j, k} : Finset ι) (|y j - (a * x j + b)| / 2) := by
  -- `x j` is between the others
  obtain ⟨l, h0, h1, hx⟩ : ∃ l, 0 < l ∧ l < 1 ∧ x j = l * x i + (1 - l) * x k := by
    have : 0 < x k - x i := by linarith
    refine ⟨(x k - x j) / (x k - x i), div_pos (by linarith) this, (div_lt_one this).2 (by linarith),
      ?_⟩
    field_simp; ring
  have hh : y j - (a * x j + b) = y j - l * y i - (1 - l) * y k := by rw [hi, hk, hx]; ring
  refine (smallest_iff ⟨i, by simp⟩).2 ⟨⟨a, b + (y j - (a * x j + b)) / 2, ?_⟩, fun a' b' => ?_⟩
  · -- the line through `P i` and `P k`, raised by `h / 2`
    have d : |(y j - (a * x j + b)) / 2| = |y j - (a * x j + b)| / 2 := by rw [abs_div, abs_two]
    simp only [mem_insert, mem_singleton]
    rintro m (rfl | rfl | rfl)
    · rw [← d, ← abs_neg]; exact le_of_eq (congrArg _ (by linarith))
    · rw [← d]; exact le_of_eq (congrArg _ (by linarith))
    · rw [← d, ← abs_neg]; exact le_of_eq (congrArg _ (by linarith))
  · obtain ⟨m, hm, h⟩ := exists_max_image {i, j, k} (fun m => |y m - a' * x m - b'|) ⟨i, by simp⟩
    refine ⟨m, hm, ?_⟩
    rw [hh]
    linarith [lower h0 h1 hx a' b' _ (h i (by simp)) (h j (by simp)) (h k (by simp))]

lemma exists_line {x₁ x₃ : ℝ} (h : x₁ < x₃) (y₁ y₃ : ℝ) :
    ∃ a b, y₁ = a * x₁ + b ∧ y₃ = a * x₃ + b := by
  have : x₃ - x₁ ≠ 0 := by linarith
  exact ⟨(y₃ - y₁) / (x₃ - x₁), y₁ - (y₃ - y₁) / (x₃ - x₁) * x₁, by ring, by field_simp; ring⟩

/-- Part (b). The segments with the half length `e` around the points are met by one line, since any
three of them are. -/
lemma part_b {k : ℕ} (hk : 3 ≤ k) {x : Fin k → ℝ} (hx : StrictMono x) (y : Fin k → ℝ) :
    ∃ e, IsSmallest x y Set.univ e ∧
      IsGreatest {e | ∃ i j l, i < j ∧ j < l ∧ IsSmallest x y {i, j, l} e} e := by
  classical
  -- three points have a smallest error, by part (a)
  have three (i j l : Fin k) (hij : i < j) (hjl : j < l) :
      ∃ e, IsSmallest x y ({i, j, l} : Finset (Fin k)) e := by
    obtain ⟨a, b, h, h'⟩ := exists_line (hx (hij.trans hjl)) (y i) (y l)
    exact ⟨_, part_a (hx hij) (hx hjl) h h'⟩
  let T : Finset (Fin k × Fin k × Fin k) := univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2
  have T_ne : T.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [T]⟩
  have small (t : Fin k × Fin k × Fin k) (ht : t ∈ T) :
      ∃ e, IsSmallest x y ({t.1, t.2.1, t.2.2} : Finset (Fin k)) e :=
    three _ _ _ (mem_filter.1 ht).2.1 (mem_filter.1 ht).2.2
  choose! m hm using small
  -- `e` is the greatest of these errors
  obtain ⟨t, ht, max⟩ := T.exists_max_image m T_ne
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨t.1, mem_univ _⟩
  refine ⟨m t, ?_, ⟨t.1, t.2.1, t.2.2, (mem_filter.1 ht).2.1, (mem_filter.1 ht).2.2, ?_⟩, ?_⟩
  · rw [← coe_univ, smallest_iff ne]
    constructor
    · -- any three of the segments are met by a line
      have key : ∀ s ⊆ (univ : Finset (Fin k)), #s = 3 →
          (∃ v, ∀ i ∈ s, x i = v ∧ y i - m t ≤ y i + m t) ∨
          ∃ a b : ℝ, ∀ i ∈ s, y i - m t ≤ a * x i + b ∧ a * x i + b ≤ y i + m t := by
        intro s _ hs
        right
        let o := s.orderEmbOfFin hs
        have ho : (o 0, o 1, o 2) ∈ T := by
          simp only [T, mem_filter, mem_univ, true_and]
          exact ⟨o.strictMono (by decide), o.strictMono (by decide)⟩
        obtain ⟨⟨a, b, h⟩, -⟩ := (smallest_iff ⟨o 0, by simp⟩).1 (hm _ ho)
        refine ⟨a, b, fun i hi => ?_⟩
        have mem : i ∈ ({o 0, o 1, o 2} : Finset (Fin k)) := by
          have : i ∈ Set.range o := by rw [range_orderEmbOfFin]; exact hi
          obtain ⟨r, rfl⟩ := this
          fin_cases r <;> simp
        have := abs_le.1 ((h i mem).trans (max _ ho))
        constructor <;> linarith [this.1, this.2]
      obtain ⟨a, b, h⟩ := Convex.Helly.transversal univ (by simpa using hk) x
        (fun i => y i - m t) (fun i => y i + m t) hx.injective.injOn key
      refine ⟨a, b, fun i hi => abs_le.2 ?_⟩
      constructor <;> linarith [(h i hi).1, (h i hi).2]
    · -- no line has a smaller error, already for the three points of `t`
      intro a b
      obtain ⟨i, -, h⟩ := ((smallest_iff ⟨t.1, by simp⟩).1 (hm t ht)).2 a b
      exact ⟨i, mem_univ _, h⟩
  · simpa using hm t ht
  · rintro e ⟨i, j, l, hij, hjl, he⟩
    have hT : (i, j, l) ∈ T := mem_filter.2 ⟨mem_univ _, hij, hjl⟩
    have h' : IsSmallest x y {i, j, l} (m (i, j, l)) := by
      have := hm _ hT
      push_cast at this
      exact this
    have : e = m (i, j, l) := he.unique h'
    exact this ▸ max _ hT

/-- The four points of part (c). -/
def px : Fin 4 → ℝ := ![0, 1, 2, 3]
def py : Fin 4 → ℝ := ![0, 2, 1, 3]

/-- Part (c). -/
lemma part_c : IsError px py Set.univ (1 / 2) (3 / 4) (3 / 4) ∧
    IsSmallest px py Set.univ (3 / 4) ∧
    ∀ a b, IsError px py Set.univ a b (3 / 4) → a = 1 / 2 ∧ b = 3 / 4 := by
  have dev (i : Fin 4) : |py i - 1 / 2 * px i - 3 / 4| = 3 / 4 := by
    fin_cases i <;> simp [px, py] <;> norm_num [abs_of_pos, abs_of_neg]
  have low (a b e : ℝ) (h : ∀ i, |py i - a * px i - b| ≤ e) : 3 / 4 ≤ e := by
    have := lower (x₁ := 0) (x₂ := 1) (x₃ := 2) (y₁ := 0) (y₂ := 2) (y₃ := 1) (l := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) a b e (h 0) (h 1) (h 2)
    norm_num [abs_of_pos] at this
    linarith
  have err : IsError px py Set.univ (1 / 2) (3 / 4) (3 / 4) :=
    ⟨⟨0, trivial, dev 0⟩, by rintro _ ⟨i, -, rfl⟩; exact (dev i).le⟩
  refine ⟨err, ⟨⟨_, _, err⟩, ?_⟩, fun a b h => ?_⟩
  · rintro e ⟨a, b, h⟩
    exact low a b e fun i => h.2 ⟨i, trivial, rfl⟩
  · have k (i : Fin 4) := abs_le.1 (h.2 ⟨i, trivial, rfl⟩)
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    simp only [px, py, Matrix.cons_val] at k0 k1 k2
    constructor <;> linarith

/-- `x.geo.helly.best-line.solution`. Let `x 1 < … < x k` with `k ≥ 3`. (a) For three points the
smallest error of a line is half of the vertical distance of the second from the line `y = a x + b`
through the first and the third. (b) For `k` points a smallest error exists, and it is the greatest
of the smallest errors of three of the points. (c) For the four given points the line
`y = x / 2 + 3 / 4` has the smallest error, `3 / 4`, and it is the only one with this error. The last
part is the remark: for three points with `x₂ = l x₁ + (1 - l) x₃`, `h = y₂ - l y₁ - (1 - l) y₃` and
`e < h / 2` the weighted sum of the three functions of `a` and `b` is `2 e - h < 0`, so no line has an
error of at most `e`. -/
theorem best_line :
    (∀ x y : Fin 3 → ℝ, StrictMono x →
      (∃ a b, y 0 = a * x 0 + b ∧ y 2 = a * x 2 + b) ∧
      ∀ a b, y 0 = a * x 0 + b → y 2 = a * x 2 + b →
        IsSmallest x y Set.univ (|y 1 - (a * x 1 + b)| / 2)) ∧
    (∀ k : ℕ, 3 ≤ k → ∀ x y : Fin k → ℝ, StrictMono x →
      ∃ e, IsSmallest x y Set.univ e ∧
        IsGreatest {e | ∃ i j l, i < j ∧ j < l ∧ IsSmallest x y {i, j, l} e} e) ∧
    (IsError px py Set.univ (1 / 2) (3 / 4) (3 / 4) ∧ IsSmallest px py Set.univ (3 / 4) ∧
      ∀ a b, IsError px py Set.univ a b (3 / 4) → a = 1 / 2 ∧ b = 3 / 4) ∧
    (∀ x₁ x₂ x₃ y₁ y₂ y₃ l e : ℝ, 0 < l → l < 1 → x₂ = l * x₁ + (1 - l) * x₃ →
      e < (y₂ - l * y₁ - (1 - l) * y₃) / 2 →
      (∀ a b, l * (e + (y₁ - a * x₁ - b)) + (1 - l) * (e + (y₃ - a * x₃ - b)) +
        (e - (y₂ - a * x₂ - b)) = 2 * e - (y₂ - l * y₁ - (1 - l) * y₃)) ∧
      2 * e - (y₂ - l * y₁ - (1 - l) * y₃) < 0 ∧
      ¬ ∃ a b, |y₁ - a * x₁ - b| ≤ e ∧ |y₂ - a * x₂ - b| ≤ e ∧ |y₃ - a * x₃ - b| ≤ e) := by
  refine ⟨fun x y hx => ⟨exists_line (hx (by decide)) _ _, fun a b h0 h2 => ?_⟩,
    fun k hk x y hx => part_b hk hx y, part_c,
    fun _ _ _ _ _ _ _ _ h0 h1 hx he => by_sum h0 h1 hx he⟩
  have := part_a (y := y) (hx (show (0 : Fin 3) < 1 by decide)) (hx (show (1 : Fin 3) < 2 by decide))
    h0 h2
  rwa [show ({0, 1, 2} : Finset (Fin 3)) = univ by decide, coe_univ] at this

end Arche.Lessons.Next.N10Helly.BestLine
