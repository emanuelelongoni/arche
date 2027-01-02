import Arche.Lessons.Next.N3Reach.QuarticTest
import Arche.Lessons.Next.N3Reach.SharedB
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Real.Sqrt

/-!
# Two ladders in an alley

Certifies `fld.reach.eg-ladders`.
-/

namespace Arche.Lessons.Next.N3Reach.Ladders

open Polynomial Arche.Straightedge

noncomputable section

/-- The alley has the width `w`; its walls stand on the points `0` and `w` of the ground. A ladder of
length 3 goes from `(0, 0)` to `(w, A)`, a ladder of length 2 goes from `(w, 0)` to `(0, B)`, and they
have a common point at the height 1. -/
structure Alley (w A B : ℝ) : Prop where
  width : 0 < w
  left : 0 < A
  right : 0 < B
  long : √(w ^ 2 + A ^ 2) = 3
  short : √(w ^ 2 + B ^ 2) = 2
  cross : ∃ x : ℝ, (x, (1 : ℝ)) ∈ segment ℝ (0, 0) (w, A) ∧ (x, (1 : ℝ)) ∈ segment ℝ (w, 0) (0, B)

variable {w A B : ℝ}

theorem Alley.pythagoras (h : Alley w A B) : A ^ 2 + w ^ 2 = 9 ∧ B ^ 2 + w ^ 2 = 4 := by
  have h1 := Real.sq_sqrt (show 0 ≤ w ^ 2 + A ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ w ^ 2 + B ^ 2 by positivity)
  rw [h.long] at h1
  rw [h.short] at h2
  constructor <;> linarith

/-- The crossing has the distance `tw` from the left wall, and `1 = tA = (1 - t)B`. -/
theorem Alley.crossing (h : Alley w A B) : ∃ t : ℝ, 1 = t * A ∧ 1 = (1 - t) * B := by
  obtain ⟨x, ⟨p, t, -, -, -, h1⟩, ⟨r, s, -, -, hrs, h2⟩⟩ := h.cross
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, add_zero,
    Prod.mk.injEq] at h1 h2
  have hr : r = t := mul_right_cancel₀ h.width.ne' (h2.1.trans h1.1.symm)
  exact ⟨t, h1.2.symm, by rw [← h2.2]; congr 1; linarith⟩

theorem Alley.reciprocals (h : Alley w A B) : 1 / A + 1 / B = 1 := by
  obtain ⟨t, h1, h2⟩ := h.crossing
  rw [← (eq_div_iff h.left.ne').mpr h1.symm, ← (eq_div_iff h.right.ne').mpr h2.symm]
  ring

theorem Alley.one_lt (h : Alley w A B) : 1 < A ∧ B = A / (A - 1) := by
  have e := h.reciprocals
  have hA := h.left
  have hB := h.right
  have h1 : 1 < A := by
    have : 1 / A < 1 := by have := one_div_pos.mpr hB; linarith
    exact (div_lt_one hA).mp this
  refine ⟨h1, ?_⟩
  rw [eq_div_iff (by linarith)]
  field_simp at e
  linarith

/-- Insert `B = A/(A-1)` into `A² - B² = 5` and multiply by `(A-1)²`. -/
theorem quartic_iff (h1 : 1 < A) : A ^ 2 - (A / (A - 1)) ^ 2 = 5 ↔
    A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 = 0 := by
  have ne : A - 1 ≠ 0 := by linarith
  have e : (A - 1) ^ 2 * (A ^ 2 - (A / (A - 1)) ^ 2 - 5) =
      A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 := by field_simp; ring
  rw [← e, mul_eq_zero, or_iff_right (pow_ne_zero 2 ne), sub_eq_zero]

/-- For `A > 1` the number `A² - (A/(A-1))²` increases with `A`. -/
theorem increasing : StrictMonoOn (fun A : ℝ => A ^ 2 - (A / (A - 1)) ^ 2) (Set.Ioi 1) := by
  intro x (hx : 1 < x) y (hy : 1 < y) hxy
  have ex : x / (x - 1) = 1 + 1 / (x - 1) := by field_simp [show x - 1 ≠ 0 by linarith]; ring
  have ey : y / (y - 1) = 1 + 1 / (y - 1) := by field_simp [show y - 1 ≠ 0 by linarith]; ring
  have h1 : 1 / (y - 1) < 1 / (x - 1) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 0 < 1 / (y - 1) := one_div_pos.mpr (by linarith)
  have h3 : x ^ 2 < y ^ 2 := by gcongr
  have h4 : (y / (y - 1)) ^ 2 < (x / (x - 1)) ^ 2 := by rw [ex, ey]; gcongr
  change x ^ 2 - _ < y ^ 2 - _
  linarith

theorem Alley.quartic (h : Alley w A B) : A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 = 0 := by
  obtain ⟨h1, hB⟩ := h.one_lt
  obtain ⟨p, q⟩ := h.pythagoras
  rw [← quartic_iff h1, ← hB]
  linarith

/-- There is a solution, with `A = 2.7357…`. -/
theorem exists_alley : ∃ w A B, Alley w A B ∧ 2.73572 < A ∧ A < 2.73573 := by
  let f : ℝ → ℝ := fun A => A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5
  obtain ⟨A, ⟨h1, h2⟩, h⟩ := intermediate_value_Ioo (show (2.73572 : ℝ) ≤ 2.73573 by norm_num)
    (show Continuous f by unfold f; fun_prop).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f 2.73572) (f 2.73573) by constructor <;> norm_num [f])
  have hA : 1 < A := by linarith
  have h5 := (quartic_iff hA).mpr h
  have h9 : 0 < 9 - A ^ 2 := by nlinarith
  have hs := Real.sq_sqrt h9.le
  have hm : 0 < A - 1 := by linarith
  have hB : 0 < A / (A - 1) := by positivity
  refine ⟨√(9 - A ^ 2), A, A / (A - 1), ⟨Real.sqrt_pos.mpr h9, by linarith, hB, ?_, ?_, ?_⟩, h1, h2⟩
  · rw [hs, show 9 - A ^ 2 + A ^ 2 = 3 ^ 2 by ring]
    exact Real.sqrt_sq (by norm_num)
  · rw [hs, show 9 - A ^ 2 + (A / (A - 1)) ^ 2 = 2 ^ 2 by linarith]
    exact Real.sqrt_sq (by norm_num)
  · have i1 : 0 < 1 / A := by positivity
    have i2 : 1 / A < 1 := (div_lt_one (by linarith)).mpr hA
    refine ⟨1 / A * √(9 - A ^ 2), ⟨1 - 1 / A, 1 / A, by linarith, i1.le, by ring, ?_⟩,
      ⟨1 / A, 1 - 1 / A, i1.le, by linarith, by ring, ?_⟩⟩ <;>
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, add_zero,
      Prod.mk.injEq, true_and]
    · field_simp
    · field_simp

/-- There is only one solution. -/
theorem unique {w' A' B' : ℝ} (h : Alley w A B) (h' : Alley w' A' B') :
    w = w' ∧ A = A' ∧ B = B' := by
  obtain ⟨h1, hB⟩ := h.one_lt
  obtain ⟨h1', hB'⟩ := h'.one_lt
  have e : A = A' := increasing.injOn h1 h1'
    (((quartic_iff h1).mpr h.quartic).trans ((quartic_iff h1').mpr h'.quartic).symm)
  refine ⟨?_, e, by rw [hB, hB', e]⟩
  have p := h.pythagoras.1
  rw [e] at p
  exact (pow_left_inj₀ h.width.le h'.width.le two_ne_zero).mp (by linarith [h'.pythagoras.1])

/-- The cubic `g` of `fld.reach.quartic-test` for `a = -2`, `b = -5`, `c = 10`, `d = -5`. -/
theorem cubic : (X ^ 3 - C (-5) * X ^ 2 + C ((-2) * 10 - 4 * (-5)) * X -
    C ((-2) ^ 2 * (-5) - 4 * (-5) * (-5) + 10 ^ 2) : ℚ[X]) = X ^ 3 + 5 * X ^ 2 + 20 := by
  norm_num
  rfl

/-- `g` has no rational root: it would be a negative integer that divides 20. -/
theorem no_root (y : ℚ) : y ^ 3 + 5 * y ^ 2 + 20 ≠ 0 := by
  intro h
  obtain ⟨n, -, hd, hn⟩ := SharedB.cubic_root (a := 5) (b := 0) (c := 20) (y := y)
    (by push_cast; linarith)
  have neg : n < 0 := by
    by_contra! h0
    have : 0 ≤ n ^ 3 + 5 * n ^ 2 := by positivity
    linarith
  have low : -20 ≤ n := by
    have := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
    linarith
  have cases : n = -1 ∨ n = -2 ∨ n = -4 ∨ n = -5 ∨ n = -10 ∨ n = -20 := by
    clear hn
    interval_cases n <;> revert hd <;> decide
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hn

/-- `A` is irrational: a rational root would be one of `±1`, `±5`. -/
theorem irrational (h : A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 = 0) : Irrational A := by
  rintro ⟨y, rfl⟩
  have h : y ^ 4 - 2 * y ^ 3 - 5 * y ^ 2 + 10 * y - 5 = 0 := by exact_mod_cast h
  obtain ⟨n, -, hd, hn⟩ := SharedB.quartic_root (a := -2) (b := -5) (c := 10) (d := -5) (y := y)
    (by push_cast; linarith)
  have cases : n = -1 ∨ n = 1 ∨ n = -5 ∨ n = 5 := by
    have h1 := Int.le_of_dvd (by norm_num) ((dvd_neg).mp hd)
    have h2 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr ((dvd_neg).mp hd))
    have h3 : -5 ≤ n := by linarith
    clear hn h2
    interval_cases n <;> revert hd <;> decide
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at hn

theorem not_constructible (h : A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 = 0) :
    ¬ Marked (.point A 0) := by
  refine (QuarticTest.quartic_test (-2) (-5) 10 (-5)).2 ?_ A ?_ (irrational h)
  · rw [cubic]
    rintro ⟨y, hy⟩
    exact no_root y (by simpa using hy)
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num
    linarith

/-- `fld.reach.eg-ladders`. The equations of the prose hold for every solution; the difference increases
for `A > 1`; there is exactly one solution, with `A = 2.7357…` and `w = √(9 - A²) = 1.2311…`; the cubic
of the quartic test is `Y³ + 5Y² + 20`, with the listed values and without a rational root; `A` is
irrational; neither `A` nor the width `w` can be constructed. -/
theorem ladders :
    (∀ w A B, Alley w A B → A ^ 2 + w ^ 2 = 9 ∧ B ^ 2 + w ^ 2 = 4 ∧ A ^ 2 - B ^ 2 = 5 ∧
      1 / A + 1 / B = 1 ∧ 1 < A ∧ B = A / (A - 1) ∧
      A ^ 4 - 2 * A ^ 3 - 5 * A ^ 2 + 10 * A - 5 = 0) ∧
    StrictMonoOn (fun A : ℝ => A ^ 2 - (A / (A - 1)) ^ 2) (Set.Ioi 1) ∧
    (∃ w A B, Alley w A B ∧ (∀ w' A' B', Alley w' A' B' → w' = w ∧ A' = A ∧ B' = B) ∧
      2.7357 < A ∧ A < 2.7358 ∧ w = √(9 - A ^ 2) ∧ 1.2311 < w ∧ w < 1.2312) ∧
    (let g : ℚ[X] := X ^ 3 - C (-5) * X ^ 2 + C ((-2) * 10 - 4 * (-5)) * X -
        C ((-2) ^ 2 * (-5) - 4 * (-5) * (-5) + 10 ^ 2);
      g = X ^ 3 + 5 * X ^ 2 + 20 ∧ g.eval (-1) = 24 ∧ g.eval (-2) = 32 ∧ g.eval (-4) = 36 ∧
      g.eval (-5) = 20 ∧ g.eval (-10) = -480 ∧ g.eval (-20) = -5980 ∧ ∀ y : ℚ, g.eval y ≠ 0) ∧
    ∀ w A B, Alley w A B → Irrational A ∧ ¬ Marked (.point A 0) ∧ ¬ Marked (.point w 0) := by
  refine ⟨fun w A B h => ?_, increasing, ?_, ?_, fun w A B h => ?_⟩
  · obtain ⟨p, q⟩ := h.pythagoras
    exact ⟨p, q, by linarith, h.reciprocals, h.one_lt.1, h.one_lt.2, h.quartic⟩
  · obtain ⟨w, A, B, h, h1, h2⟩ := exists_alley
    have p := h.pythagoras.1
    have hw := h.width
    refine ⟨w, A, B, h, fun _ _ _ h' => unique h' h, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [show 9 - A ^ 2 = w ^ 2 by linarith, Real.sqrt_sq hw.le]
    · by_contra! hc
      nlinarith
    · by_contra! hc
      nlinarith
  · rw [cubic]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => no_root y (by simpa using hy)⟩ <;>
      simp <;> norm_num
  · have hA := not_constructible h.quartic
    refine ⟨irrational h.quartic, hA, fun hw => hA ?_⟩
    -- `A = √(9 - w²)`
    refine squareMark A (?_ : A ^ 2 ∈ drawn)
    rw [show A ^ 2 = 9 - w ^ 2 by linarith [h.pythagoras.1]]
    exact drawn.sub_mem (by norm_num) (drawn.pow_mem hw 2)

end

end Arche.Lessons.Next.N3Reach.Ladders
