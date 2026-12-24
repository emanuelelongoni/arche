import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic
import Arche.Lessons.Inequalities.Majorisation
import Arche.Lessons.Inequalities.Convex

namespace Arche.Lessons.InequalitiesTwo.TriangleRoots
open Finset Real
open Arche.Lessons.Inequalities.Majorisation (Maj down DS hlp)

variable {a b c : ℝ}

/-- A decreasing list is its own decreasing rearrangement. -/
lemma down_eq {n : ℕ} {x : Fin n → ℝ} (h : Antitone x) : down x = x :=
  Tuple.unique_antitone (τ := Equiv.refl _) (Tuple.antitone_sortDesc x) h

/-- Step 1. The numbers under the roots on the left majorise the sides. -/
lemma majorises (ab : b ≤ a) (bc : c ≤ b) :
    Maj ![a, b, c] ![a + b - c, a + c - b, b + c - a] := by
  have hx : Antitone ![a, b, c] := by
    rw [Fin.antitone_iff_succ_le]
    intro i; fin_cases i <;> simp <;> linarith
  have hy : Antitone ![a + b - c, a + c - b, b + c - a] := by
    rw [Fin.antitone_iff_succ_le]
    intro i; fin_cases i <;> simp <;> linarith
  unfold Maj
  rw [down_eq hx, down_eq hy]
  have s0 : Iic (0 : Fin 3) = {0} := by decide
  have s1 : Iic (1 : Fin 3) = {0, 1} := by decide
  have s2 : Iic (2 : Fin 3) = {0, 1, 2} := by decide
  refine ⟨fun k => ?_, by simp [Fin.sum_univ_three]; ring⟩
  fin_cases k
  · simp [s0]; linarith
  · simp [s1]; linarith
  · simp [s2]; linarith

/-- Step 2. Average with a doubly stochastic matrix and use Jensen's inequality. -/
lemma sorted (ab : b ≤ a) (bc : c ≤ b) (ha : a < b + c) :
    √(a + b - c) + √(a + c - b) + √(b + c - a) ≤ √a + √b + √c := by
  let x : Fin 3 → ℝ := ![a, b, c]
  let y : Fin 3 → ℝ := ![a + b - c, a + c - b, b + c - a]
  have ypos (j) : 0 < y j := by fin_cases j <;> simp [y] <;> linarith
  obtain ⟨D, hD, e⟩ : DS x y := ((hlp x y).out 1 3).mp (majorises ab bc)
  obtain ⟨nn, row, col⟩ := mem_doublyStochastic_iff_sum.mp hD
  have convex : ConvexOn ℝ (Set.Ioi 0) fun t : ℝ => -√t :=
    (strictConcaveOn_sqrt.concaveOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).neg
  have each (i) : ∑ j, D i j * √(y j) ≤ √(x i) := by
    have J := (Inequalities.Convex.jensen convex (by norm_num) y (D i) ypos (nn i) (row i)).2
    have ei : ∑ j, D i j * y j = x i := congrFun e i
    simp only [ei, mul_neg, sum_neg_distrib, neg_le_neg_iff] at J
    exact J
  have total : ∑ j, √(y j) ≤ ∑ i, √(x i) := by
    calc
      _ = ∑ i, ∑ j, D i j * √(y j) := by
        rw [sum_comm]; simp [← sum_mul, col]
      _ ≤ _ := sum_le_sum fun i _ => each i
  simpa [Fin.sum_univ_three, x, y] using total

/-- Both sides are symmetric, so the sides may be put in order. -/
lemma inequality (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    √(a + b - c) + √(b + c - a) + √(c + a - b) ≤ √a + √b + √c := by
  have e1 : c + a - b = a + c - b := by ring
  have e2 : b + c - a = c + b - a := by ring
  have e3 : a + b - c = b + a - c := by ring
  rcases le_total b a with ab | ab <;> rcases le_total c b with bc | bc <;>
    rcases le_total c a with ac | ac
  · have := sorted ab bc ha; rw [e1]; linarith
  · have := sorted ab bc ha; rw [e1]; linarith
  · have := sorted ac bc (by linarith); rw [e1, e2]; linarith
  · have := sorted ac ab (by linarith); rw [e2]; linarith
  · have := sorted ab ac (by linarith); rw [e1, e3]; linarith
  · have := sorted bc ac (by linarith); rw [e3]; linarith
  · have := sorted bc ab (by linarith); rw [e2, e3]; linarith
  · have := sorted bc ab (by linarith); rw [e2, e3]; linarith

/-- `(√s + √t)² ≤ 2 (s + t)` in the form of step 3, with its case of equality. -/
lemma two {s t m : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 2 * m) :
    √s + √t ≤ 2 * √m ∧ (√s + √t = 2 * √m → s = t) := by
  have hm : 0 < m := by linarith
  have S := sq_sqrt hs.le
  have T := sq_sqrt ht.le
  have M := sq_sqrt hm.le
  have id : (√s + √t) ^ 2 + (√s - √t) ^ 2 = (2 * √m) ^ 2 := by
    linear_combination 2 * S + 2 * T - 4 * M + 2 * h
  refine ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (√s - √t)]) (by positivity) |>.2, ?_⟩
  intro e
  rw [e, add_eq_left, sq_eq_zero_iff, sub_eq_zero] at id
  rw [← S, id, T]

/-- x.ana.inequalities-two.triangle-roots.solution -/
theorem triangleRoots (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    √(a + b - c) + √(b + c - a) + √(c + a - b) ≤ √a + √b + √c ∧
    (√(a + b - c) + √(b + c - a) + √(c + a - b) = √a + √b + √c ↔ a = b ∧ b = c) := by
  refine ⟨inequality ha hb hc, fun e => ?_, ?_⟩
  · -- Step 3. The sum of three inequalities, each an equation.
    have A := two (s := a + b - c) (t := c + a - b) (m := a) (by linarith) (by linarith) (by ring)
    have B := two (s := a + b - c) (t := b + c - a) (m := b) (by linarith) (by linarith) (by ring)
    have C := two (s := b + c - a) (t := c + a - b) (m := c) (by linarith) (by linarith) (by ring)
    have bc := A.2 (by linarith [A.1, B.1, C.1])
    have ac := B.2 (by linarith [A.1, B.1, C.1])
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simp

end Arche.Lessons.InequalitiesTwo.TriangleRoots

