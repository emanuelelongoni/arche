import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Arche.Lessons.Inequalities.Convex
import Arche.Lessons.Derivatives.Convex

namespace Arche.Lessons.InequalitiesTwo.JensenGap
open Finset

variable {I : Set ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The gap `G(φ)` of a function. -/
def gap (w x : Fin n → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ i, w i * φ (x i) - φ (∑ i, w i * x i)

/-- The variance `V`. -/
def variance (w x : Fin n → ℝ) : ℝ := ∑ i, w i * (x i - ∑ j, w j * x j) ^ 2

/-- The gap is linear in the function. -/
lemma gap_linear (w x : Fin n → ℝ) (φ ψ : ℝ → ℝ) (s t : ℝ) :
    gap w x (fun y => s * φ y + t * ψ y) = s * gap w x φ + t * gap w x ψ := by
  have e : ∑ i, w i * (s * φ (x i) + t * ψ (x i)) =
      s * ∑ i, w i * φ (x i) + t * ∑ i, w i * ψ (x i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [gap, e]
  ring

/-- Step 1. The gap of the square is the variance. -/
lemma gap_square (w x : Fin n → ℝ) (hs : ∑ i, w i = 1) :
    gap w x (fun y => y ^ 2) = variance w x := by
  unfold gap variance
  set m := ∑ i, w i * x i with hm
  have e (r : ℝ) : ∑ i, w i * (x i - r) ^ 2 =
      ∑ i, w i * x i ^ 2 - 2 * r * ∑ i, w i * x i + r ^ 2 * ∑ i, w i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, hs, ← hm]
  ring

/-- A combination `s f + t x²` with nonnegative second derivative has a nonnegative gap. -/
lemma gap_nonneg (ho : IsOpen I) (hi : Convex ℝ I)
    (df : ∀ x ∈ I, DifferentiableAt ℝ f x) (ddf : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (s t : ℝ) (h : ∀ x ∈ I, 0 ≤ s * deriv (deriv f) x + t * 2)
    (hn : 1 ≤ n) (x w : Fin n → ℝ) (hx : ∀ i, x i ∈ I)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    0 ≤ gap w x (fun y => s * f y + t * y ^ 2) := by
  let φ := fun y => s * f y + t * y ^ 2
  have d1 (y) (hy : y ∈ I) : HasDerivAt φ (s * deriv f y + t * (2 * y)) y := by
    simpa using! ((df y hy).hasDerivAt.const_mul s).add ((hasDerivAt_pow 2 y).const_mul t)
  have e1 (y) (hy : y ∈ I) : deriv φ =ᶠ[nhds y] fun z => s * deriv f z + t * (2 * z) := by
    filter_upwards [ho.mem_nhds hy] with z hz using (d1 z hz).deriv
  have d2 (y) (hy : y ∈ I) : HasDerivAt (deriv φ) (s * deriv (deriv f) y + t * 2) y := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (e1 y hy)
    simpa using! ((ddf y hy).hasDerivAt.const_mul s).add
      (((hasDerivAt_id' y).const_mul 2).const_mul t)
  obtain ⟨c1, c2, c3⟩ := Derivatives.Convex.criteria ho hi
    (f := φ) fun y hy => (d1 y hy).differentiableAt
  have chords := c1.mpr (c2.mpr ((c3 fun y hy => (d2 y hy).differentiableAt).mpr
    fun y hy => (d2 y hy).deriv ▸ h y hy))
  have convex : ConvexOn ℝ I φ := by
    refine ⟨hi, fun y hy z hz p q hp hq pq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    exact chords y hy z hz q ⟨hq, by linarith⟩
  exact sub_nonneg.mpr (Inequalities.Convex.jensen convex hn x w hx hw hs).2

/-- ana.inequalities-two.jensen-gap.proof -/
theorem jensenGap (ho : IsOpen I) (hi : I.OrdConnected)
    (df : ∀ x ∈ I, DifferentiableAt ℝ f x) (ddf : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x)
    (m M : ℝ) (hm : ∀ x ∈ I, m ≤ deriv (deriv f) x) (hM : ∀ x ∈ I, deriv (deriv f) x ≤ M)
    (hn : 1 ≤ n) (x w : Fin n → ℝ) (hx : ∀ i, x i ∈ I)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    let xbar := ∑ i, w i * x i
    let V := ∑ i, w i * (x i - xbar) ^ 2
    xbar ∈ I ∧ m / 2 * V ≤ ∑ i, w i * f (x i) - f xbar ∧
      ∑ i, w i * f (x i) - f xbar ≤ M / 2 * V := by
  intro xbar V
  have sq : gap w x (fun y => y ^ 2) = V := gap_square w x hs
  refine ⟨(Inequalities.Convex.jensen (convexOn_id hi.convex) hn x w hx hw hs).1, ?_, ?_⟩
  · -- Step 2. Subtract the parabola from the function.
    have g := gap_nonneg ho hi.convex df ddf 1 (-(m / 2))
      (fun y hy => by linarith [hm y hy]) hn x w hx hw hs
    rw [gap_linear, sq] at g
    change m / 2 * V ≤ gap w x f
    linarith
  · -- Step 3. Subtract the function from the parabola.
    have g := gap_nonneg ho hi.convex df ddf (-1) (M / 2)
      (fun y hy => by linarith [hM y hy]) hn x w hx hw hs
    rw [gap_linear, sq] at g
    change gap w x f ≤ M / 2 * V
    linarith

end Arche.Lessons.InequalitiesTwo.JensenGap

