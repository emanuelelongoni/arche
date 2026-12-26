import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! A quartic that is a square too rarely (`nt.equations.quartic-squeeze`), and the quartic that is
a square at seven places (`x.nt.equations.seven-places`). -/

namespace Arche.Lessons.Next.N5Equations.QuarticSqueeze
open Polynomial

/-- `f = X⁴ + aX³ + bX² + cX + d`. -/
noncomputable def f (a b c d : ℤ) : ℤ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

/-- `g = 8X² + 4aX + (4b - a²)`. -/
noncomputable def g (a b : ℤ) : ℤ[X] := C 8 * X ^ 2 + C (4 * a) * X + C (4 * b - a ^ 2)

/-- `α = 64c - 8a(4b - a²)`. -/
def al (a b c : ℤ) : ℤ := 64 * c - 8 * a * (4 * b - a ^ 2)

/-- `β = 64d - (4b - a²)²`. -/
def be (a b d : ℤ) : ℤ := 64 * d - (4 * b - a ^ 2) ^ 2

lemma f_eval (a b c d x : ℤ) :
    (f a b c d).eval x = x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d := by simp [f]

lemma g_eval (a b x : ℤ) : (g a b).eval x = 8 * x ^ 2 + 4 * a * x + (4 * b - a ^ 2) := by
  simp [g]

/-- Step 1: `64f - g² = αX + β`. -/
lemma difference (a b c d : ℤ) :
    64 * f a b c d - g a b ^ 2 = C (al a b c) * X + C (be a b d) := by
  simp only [f, g, al, be, map_mul, map_sub, map_pow, map_ofNat]
  ring

/-- Step 1: if `α = β = 0`, then `f = (g/8)²`. -/
lemma not_both (a b c d : ℤ)
    (hf : ¬ ∃ p : ℚ[X], (f a b c d).map (Int.castRingHom ℚ) = p ^ 2) :
    al a b c ≠ 0 ∨ be a b d ≠ 0 := by
  by_contra! h
  have e := difference a b c d
  rw [h.1, h.2] at e
  have e' := congrArg (Polynomial.map (Int.castRingHom ℚ)) e
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_zero, zero_mul, add_zero, Polynomial.map_zero] at e'
  have hC : C (1 / 8 : ℚ) * 8 = 1 := by
    rw [← map_ofNat C 8, ← C_mul]; norm_num
  refine hf ⟨C (1 / 8) * (g a b).map (Int.castRingHom ℚ), ?_⟩
  linear_combination (C (1 / 8 : ℚ)) ^ 2 * e' -
    (C (1 / 8 : ℚ) * 8 + 1) * (f a b c d).map (Int.castRingHom ℚ) * hC

/-- Step 2: two different squares of integers `≥ 0` cannot be close. -/
lemma apart {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 - v ^ 2 ≠ 0) :
    2 * v - 1 ≤ |u ^ 2 - v ^ 2| := by
  rcases lt_trichotomy u v with l | rfl | l
  · have : u ^ 2 ≤ (v - 1) ^ 2 := pow_le_pow_left₀ hu (by omega) 2
    have := neg_le_abs (u ^ 2 - v ^ 2)
    linarith
  · simp at h
  · have : (v + 1) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    have := le_abs_self (u ^ 2 - v ^ 2)
    linarith

/-- Step 2 for a solution, with `u = 8|y|` and `v = |g(x)|`. -/
lemma squeeze {a b c d x y : ℤ} (h : y ^ 2 = (f a b c d).eval x)
    (h0 : al a b c * x + be a b d ≠ 0) :
    2 * |(g a b).eval x| - 1 ≤ |al a b c * x + be a b d| := by
  have e := congrArg (eval x) (difference a b c d)
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_ofNat, ← h] at e
  have key : (8 * |y|) ^ 2 - |(g a b).eval x| ^ 2 = al a b c * x + be a b d := by
    rw [mul_pow, sq_abs, sq_abs, ← e]; ring
  rw [← key] at h0 ⊢
  exact apart (by positivity) (abs_nonneg _) h0

/-- Step 3: at most one `x` satisfies `αx + β = 0`. -/
lemma one_root {α β x x' : ℤ} (h : α ≠ 0 ∨ β ≠ 0) (hx : α * x + β = 0) (hx' : α * x' + β = 0) :
    x = x' := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at h hx
    exact h hx
  exact mul_left_cancel₀ hα (by linarith)

/-- A bound that ends the search. -/
def bound (a b c d : ℤ) : ℤ :=
  |al a b c| + |be a b d| + 8 * |a| + 2 * |4 * b - a ^ 2| + 1

/-- Step 3: the left side grows like `16x²`, the right side at most like `|α||x|`. -/
lemma small {a b c d x : ℤ}
    (h : 2 * |(g a b).eval x| - 1 ≤ |al a b c * x + be a b d|) : |x| ≤ bound a b c d := by
  by_contra! hx
  unfold bound at hx
  rw [g_eval] at h
  have r : |al a b c * x + be a b d| ≤ |al a b c| * |x| + |be a b d| :=
    (abs_add_le _ _).trans (by rw [abs_mul])
  have l : 8 * |x| ^ 2 ≤ |8 * x ^ 2 + 4 * a * x + (4 * b - a ^ 2)| + 4 * |a| * |x|
      + |4 * b - a ^ 2| := by
    have h1 := le_abs_self (8 * x ^ 2 + 4 * a * x + (4 * b - a ^ 2))
    have h2 := neg_abs_le (a * x)
    have h3 := neg_abs_le (4 * b - a ^ 2)
    rw [abs_mul] at h2
    rw [sq_abs]
    linarith
  have n1 := abs_nonneg (al a b c)
  have n2 := abs_nonneg (be a b d)
  have n3 := abs_nonneg a
  have n4 := abs_nonneg (4 * b - a ^ 2)
  have x1 : 1 ≤ |x| := by linarith
  have m := mul_lt_mul_of_pos_right hx (show 0 < |x| by linarith)
  have m2 := le_mul_of_one_le_right n2 x1
  have m4 := le_mul_of_one_le_right n4 x1
  nlinarith

/-- Step 3 for the zero of `αX + β`. -/
lemma small_root {a b c d x : ℤ} (h : al a b c ≠ 0 ∨ be a b d ≠ 0)
    (h0 : al a b c * x + be a b d = 0) : |x| ≤ bound a b c d := by
  have hα : al a b c ≠ 0 := by
    intro z
    simp [z] at h h0
    exact h h0
  have e : |al a b c| * |x| = |be a b d| := by
    rw [← abs_mul, show al a b c * x = - be a b d by linarith, abs_neg]
  have := le_mul_of_one_le_left (abs_nonneg x) (Int.one_le_abs hα)
  unfold bound
  have n1 := abs_nonneg (al a b c)
  have n3 := abs_nonneg a
  have n4 := abs_nonneg (4 * b - a ^ 2)
  linarith

/-- The two parts of the statement for one quartic: the shape of `64f - g²`, the inequality for a
solution, and the finiteness with a bound. -/
theorem quartic (a b c d : ℤ)
    (hf : ¬ ∃ p : ℚ[X], (f a b c d).map (Int.castRingHom ℚ) = p ^ 2) :
    64 * f a b c d - g a b ^ 2 = C (al a b c) * X + C (be a b d) ∧
    (al a b c ≠ 0 ∨ be a b d ≠ 0) ∧
    (∀ x y : ℤ, y ^ 2 = (f a b c d).eval x →
      al a b c * x + be a b d = 0 ∨
        2 * |(g a b).eval x| - 1 ≤ |al a b c * x + be a b d|) ∧
    (∀ x y : ℤ, y ^ 2 = (f a b c d).eval x → |x| ≤ bound a b c d) ∧
    {x : ℤ | ∃ y : ℤ, y ^ 2 = (f a b c d).eval x}.Finite := by
  have nb := not_both a b c d hf
  have ineq : ∀ x y : ℤ, y ^ 2 = (f a b c d).eval x → al a b c * x + be a b d = 0 ∨
      2 * |(g a b).eval x| - 1 ≤ |al a b c * x + be a b d| := fun x y h =>
    or_iff_not_imp_left.mpr (squeeze h)
  have bd : ∀ x y : ℤ, y ^ 2 = (f a b c d).eval x → |x| ≤ bound a b c d := fun x y h =>
    (ineq x y h).elim (small_root nb) small
  refine ⟨difference a b c d, nb, ineq, bd, ?_⟩
  refine (Set.finite_Icc (-bound a b c d) (bound a b c d)).subset ?_
  rintro x ⟨y, h⟩
  exact abs_le.mp (bd x y h)

/-- A quartic with a value that is no square is not the square of a polynomial. -/
lemma no_square (a b c d x : ℤ) (h : ¬ IsSquare (((f a b c d).eval x : ℤ) : ℚ)) :
    ¬ ∃ p : ℚ[X], (f a b c d).map (Int.castRingHom ℚ) = p ^ 2 := by
  rintro ⟨p, hp⟩
  refine h ⟨p.eval (x : ℚ), ?_⟩
  have := congrArg (eval (x : ℚ)) hp
  rw [eval_pow, eval_intCast_map] at this
  simpa [sq] using this

/-- An integer strictly between two neighbouring squares is no square. -/
lemma between {u n : ℤ} (hn : 0 ≤ n) (h1 : n ^ 2 < u ^ 2) (h2 : u ^ 2 < (n + 1) ^ 2) : False := by
  have a1 := sq_lt_sq.mp h1
  have a2 := sq_lt_sq.mp h2
  rw [abs_of_nonneg hn] at a1
  rw [abs_of_nonneg (by omega : 0 ≤ n + 1)] at a2
  omega

/-- The remark: for `X⁴ + X³ + X² + X + 1` the inequality leaves `-1 ≤ x ≤ 3`, and the squares are
the values `1, 1, 121` at `-1, 0, 3`. -/
theorem remark :
    g 1 1 = C 8 * X ^ 2 + C 4 * X + C 3 ∧ al 1 1 1 = 40 ∧ be 1 1 1 = 55 ∧
    (∀ x : ℤ, 40 * x + 55 ≠ 0) ∧
    (∀ x : ℤ, 2 * |(g 1 1).eval x| - 1 ≤ |40 * x + 55| ↔ -1 ≤ x ∧ x ≤ 3) ∧
    (∀ x y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ↔
      (x = -1 ∧ y ^ 2 = 1) ∨ (x = 0 ∧ y ^ 2 = 1) ∨ (x = 3 ∧ y ^ 2 = 121)) := by
  have root : ∀ x : ℤ, 40 * x + 55 ≠ 0 := by intro x; omega
  have list : ∀ x : ℤ, 2 * |(g 1 1).eval x| - 1 ≤ |40 * x + 55| ↔ -1 ≤ x ∧ x ≤ 3 := by
    intro x
    rw [g_eval, abs_of_pos (by nlinarith [sq_nonneg (2 * x + 1)] :
      0 < 8 * x ^ 2 + 4 * 1 * x + (4 * 1 - 1 ^ 2))]
    constructor
    · intro h
      rcases abs_cases (40 * x + 55) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
        constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      interval_cases x <;> norm_num
  refine ⟨by norm_num [g], by norm_num [al], by norm_num [be], root, list, fun x y => ?_⟩
  constructor
  · intro h
    have ns := no_square 1 1 1 1 1 (by rw [f_eval]; norm_num)
    have q := (quartic 1 1 1 1 ns).2.2.1 x y (by rw [f_eval, h]; ring)
    rw [show al 1 1 1 = 40 by norm_num [al], show be 1 1 1 = 55 by norm_num [be]] at q
    obtain ⟨h1, h2⟩ := (list x).mp (q.resolve_left (root x))
    interval_cases x
    · simpa using h
    · simpa using h
    · exact (between (u := y) (n := 2) (by norm_num) (by rw [h]; norm_num)
        (by rw [h]; norm_num)).elim
    · exact (between (u := y) (n := 5) (by norm_num) (by rw [h]; norm_num)
        (by rw [h]; norm_num)).elim
    · simpa using h
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> rw [h] <;> norm_num

/-- `nt.equations.quartic-squeeze.proof`. The statement for every quartic, and the example of the
remark. -/
theorem quarticSqueeze :
    (∀ a b c d : ℤ, (¬ ∃ p : ℚ[X], (f a b c d).map (Int.castRingHom ℚ) = p ^ 2) →
      64 * f a b c d - g a b ^ 2 = C (al a b c) * X + C (be a b d) ∧
      (al a b c ≠ 0 ∨ be a b d ≠ 0) ∧
      (∀ x y : ℤ, y ^ 2 = (f a b c d).eval x →
        al a b c * x + be a b d = 0 ∨
          2 * |(g a b).eval x| - 1 ≤ |al a b c * x + be a b d|) ∧
      (∀ x y : ℤ, y ^ 2 = (f a b c d).eval x → |x| ≤ bound a b c d) ∧
      {x : ℤ | ∃ y : ℤ, y ^ 2 = (f a b c d).eval x}.Finite) ∧
    (g 1 1 = C 8 * X ^ 2 + C 4 * X + C 3 ∧ al 1 1 1 = 40 ∧ be 1 1 1 = 55 ∧
      (∀ x : ℤ, 40 * x + 55 ≠ 0) ∧
      (∀ x : ℤ, 2 * |(g 1 1).eval x| - 1 ≤ |40 * x + 55| ↔ -1 ≤ x ∧ x ≤ 3) ∧
      (∀ x y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ↔
        (x = -1 ∧ y ^ 2 = 1) ∨ (x = 0 ∧ y ^ 2 = 1) ∨ (x = 3 ∧ y ^ 2 = 121))) :=
  ⟨quartic, remark⟩

/-! ### Seven places -/

/-- Step 1: what the theorem leaves for `X⁴ + X³ - 3X² - 6X + 1`. -/
lemma seven_list (x : ℤ) :
    2 * |(g 1 (-3)).eval x| - 1 ≤ |-280 * x - 105| ↔ -17 ≤ x ∧ x ≤ 17 := by
  rw [g_eval]
  constructor
  · intro h
    have h1 := le_abs_self (8 * x ^ 2 + 4 * 1 * x + (4 * -3 - 1 ^ 2))
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_neg (by linarith : -280 * x - 105 < 0)] at h
      constructor <;> nlinarith
    · rw [abs_of_pos (by omega : 0 < -280 * x - 105)] at h
      constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    interval_cases x <;> norm_num

lemma seven_first {x y : ℤ} (h : y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) :
    -17 ≤ x ∧ x ≤ 17 := by
  have ns := no_square 1 (-3) (-6) 1 1 (by
    rw [f_eval]
    rintro ⟨r, hr⟩
    norm_num at hr
    nlinarith [mul_self_nonneg r])
  have q := (quarticSqueeze.1 1 (-3) (-6) 1 ns).2.2.1 x y (by rw [f_eval, h]; ring)
  rw [show al 1 (-3) (-6) = -280 by norm_num [al], show be 1 (-3) 1 = -105 by norm_num [be],
    ← sub_eq_add_neg] at q
  exact (seven_list x).mp (q.resolve_left (by omega))

/-- Step 2, with `h = 2x² + x`. -/
lemma three_neighbours (x : ℤ) :
    4 * (x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) - (2 * x ^ 2 + x - 4) ^ 2
      = 3 * x ^ 2 - 16 * x - 12 ∧
    4 * (x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) - (2 * x ^ 2 + x - 3) ^ 2
      = -(x ^ 2 + 18 * x + 5) ∧
    4 * (x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) - (2 * x ^ 2 + x - 2) ^ 2
      = -5 * x * (x + 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Step 3, without the bound of step 1. -/
lemma seven_range {x y : ℤ} (h : y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) :
    -4 ≤ x ∧ x ≤ 6 := by
  obtain ⟨e1, e2, e3⟩ := three_neighbours x
  have e : (2 * y) ^ 2 = 4 * (x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) := by rw [← h]; ring
  rw [← e] at e1 e2 e3
  -- `4f(x)` lies between the squares of `h - 4` and `h - 3`
  have far (p1 : 0 < 3 * x ^ 2 - 16 * x - 12) (p2 : 0 < x ^ 2 + 18 * x + 5)
      (p3 : 0 < 2 * x ^ 2 + x - 4) : False := by
    refine between (u := 2 * y) p3.le (by linarith) ?_
    rw [show 2 * x ^ 2 + x - 4 + 1 = 2 * x ^ 2 + x - 3 by ring]
    linarith
  constructor
  · by_contra! hx
    rcases le_or_gt x (-18) with h18 | h18
    · exact far (by nlinarith) (by nlinarith) (by nlinarith)
    · -- `4f(x)` lies between the squares of `h - 3` and `h - 2`
      have p2 : x ^ 2 + 18 * x + 5 < 0 := by nlinarith
      have p3 : -5 * x * (x + 4) < 0 := by nlinarith
      exact between (u := 2 * y) (n := 2 * x ^ 2 + x - 3) (by nlinarith) (by linarith)
        (by rw [show 2 * x ^ 2 + x - 3 + 1 = 2 * x ^ 2 + x - 2 by ring]; linarith)
  · by_contra! hx
    exact far (by nlinarith) (by nlinarith) (by nlinarith)

/-- `x.nt.equations.seven-places.solution`. The answer with the roots, the list of `35` numbers that
the theorem leaves, and the shorter list. -/
theorem sevenPlaces :
    (∀ x y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1 ↔
      (x, |y|) ∈ ({(-4, 13), (-2, 3), (-1, 2), (0, 1), (2, 1), (3, 8), (6, 37)} : Finset (ℤ × ℤ))) ∧
    (∀ x : ℤ, (∃ y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1) ↔
      x ∈ ({-4, -2, -1, 0, 2, 3, 6} : Finset ℤ)) ∧
    (g 1 (-3) = C 8 * X ^ 2 + C 4 * X - C 13 ∧ al 1 (-3) (-6) = -280 ∧ be 1 (-3) 1 = -105 ∧
      (∀ x : ℤ, -280 * x - 105 ≠ 0) ∧
      (∀ x : ℤ, 2 * |(g 1 (-3)).eval x| - 1 ≤ |-280 * x - 105| ↔ x ∈ Finset.Icc (-17) 17) ∧
      (∀ x y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1 → x ∈ Finset.Icc (-17) 17) ∧
      (Finset.Icc (-17 : ℤ) 17).card = 35) := by
  have main : ∀ x y : ℤ, y ^ 2 = x ^ 4 + x ^ 3 - 3 * x ^ 2 - 6 * x + 1 ↔
      (x, |y|) ∈
        ({(-4, 13), (-2, 3), (-1, 2), (0, 1), (2, 1), (3, 8), (6, 37)} : Finset (ℤ × ℤ)) := by
    intro x y
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := seven_range h
      have root {n : ℤ} (hn : 0 ≤ n) (e : y ^ 2 = n ^ 2) : |y| = n := by
        rw [← abs_of_nonneg hn]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp e
      have no {n : ℤ} (hn : 0 ≤ n) (l : n ^ 2 < y ^ 2) (r : y ^ 2 < (n + 1) ^ 2) : False :=
        between hn l r
      interval_cases x
      · simp [root (n := 13) (by norm_num) (by rw [h]; norm_num)]
      · exact (no (n := 6) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)).elim
      · simp [root (n := 3) (by norm_num) (by rw [h]; norm_num)]
      · simp [root (n := 2) (by norm_num) (by rw [h]; norm_num)]
      · simp [root (n := 1) (by norm_num) (by rw [h]; norm_num)]
      · nlinarith [sq_nonneg y]
      · simp [root (n := 1) (by norm_num) (by rw [h]; norm_num)]
      · simp [root (n := 8) (by norm_num) (by rw [h]; norm_num)]
      · exact (no (n := 15) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)).elim
      · exact (no (n := 25) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num)).elim
      · simp [root (n := 37) (by norm_num) (by rw [h]; norm_num)]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
        rw [← sq_abs, h] <;> norm_num
  refine ⟨main, fun x => ⟨?_, ?_⟩, by simp [g]; ring, by norm_num [al], by norm_num [be],
    fun x => by omega, fun x => by rw [seven_list, Finset.mem_Icc],
    fun x y h => Finset.mem_Icc.mpr (seven_first h), by simp⟩
  · rintro ⟨y, h⟩
    have := (main x y).mp h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this ⊢
    tauto
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨13, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨37, by norm_num⟩

end Arche.Lessons.Next.N5Equations.QuarticSqueeze
