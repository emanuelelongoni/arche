import Arche.Lessons.Mechanics.Shared
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
A linear symplectic map cannot make a ball thin in the plane of a position and its momentum.
-/

open Matrix hiding J J_transpose

namespace Arche.Lessons.Mechanics.Squeezing

open Shared

variable {n : ℕ}

/-- Step 1. `AJAᵀ = J`. -/
lemma transposed {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) : A * J n ℝ * Aᵀ = J n ℝ := by
  have left : (-(J n ℝ * Aᵀ * J n ℝ)) * A = 1 := by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, symplectic_iff.mp h, J_mul_J, neg_neg]
  have right := mul_eq_one_comm.mp left
  calc A * J n ℝ * Aᵀ = A * -(J n ℝ * Aᵀ * J n ℝ) * J n ℝ := by
        simp only [mul_neg, neg_mul, mul_assoc, J_mul_J, mul_one, neg_neg]
    _ = J n ℝ := by rw [right, one_mul]

/-- The row `i` of the matrix as a vector of the Euclidean space. -/
noncomputable def row (A : Matrix (Ix n) (Ix n) ℝ) (i : Ix n) : EuclideanSpace ℝ (Ix n) :=
  WithLp.toLp 2 (A i)

lemma inner_row (A : Matrix (Ix n) (Ix n) ℝ) (i : Ix n) (x : EuclideanSpace ℝ (Ix n)) :
    (A *ᵥ x.ofLp) i = inner ℝ (row A i) x := by
  simp [row, mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- `J` preserves the length. -/
lemma norm_J (c : EuclideanSpace ℝ (Ix n)) :
    ‖(WithLp.toLp 2 (J n ℝ *ᵥ c.ofLp) : EuclideanSpace ℝ (Ix n))‖ = ‖c‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [J, fromBlocks_mulVec, neg_mulVec, Fintype.sum_sum_type, add_comm]

/-- If the row `i` has length at least one, the coordinate `i` takes a value of size at
least `r` on the image of the ball. -/
lemma long_row {A : Matrix (Ix n) (Ix n) ℝ} {b : Ix n → ℝ} {i : Ix n} {r : ℝ} (hr : 0 < r)
    (long : 1 ≤ ‖row A i‖) :
    ∃ x : EuclideanSpace ℝ (Ix n), ‖x‖ ≤ r ∧ r ≤ |(A *ᵥ x.ofLp + b) i| := by
  have pos : 0 < ‖row A i‖ := zero_lt_one.trans_le long
  let x := (r / ‖row A i‖) • row A i
  have nx : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ pos.ne']
  have value : inner ℝ (row A i) x = r * ‖row A i‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have big : r ≤ r * ‖row A i‖ := le_mul_of_one_le_right hr.le long
  rcases le_total 0 (b i) with hb | hb
  · refine ⟨x, nx.le, ?_⟩
    rw [Pi.add_apply, inner_row, value]
    exact (by linarith : r ≤ r * ‖row A i‖ + b i).trans (le_abs_self _)
  · refine ⟨-x, (norm_neg x).trans_le nx.le, ?_⟩
    rw [Pi.add_apply, inner_row, inner_neg_right, value]
    exact (by linarith : r ≤ -(-(r * ‖row A i‖) + b i)).trans (neg_le_abs _)

/-- geo.mechanics.squeezing.proof. The plane is the one of `q_j` and `p_j`, for any `j`. -/
theorem squeezing {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) (b : Ix n → ℝ) (j : Fin n)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (tube : ∀ x : EuclideanSpace ℝ (Ix n), ‖x‖ ≤ r →
      (A *ᵥ x.ofLp + b) (.inl j) ^ 2 + (A *ᵥ x.ofLp + b) (.inr j) ^ 2 ≤ R ^ 2) :
    r ≤ R := by
  -- `aᵀJc = 1` for the rows `a` and `c`
  have one : inner ℝ (row A (.inl j)) (WithLp.toLp 2 (J n ℝ *ᵥ (row A (.inr j)).ofLp)) = 1 := by
    have e := congrFun (congrFun (transposed h) (.inl j)) (.inr j)
    rw [mul_assoc] at e
    rw [← inner_row]
    exact e.trans (by simp [J])
  have prod : 1 ≤ ‖row A (.inl j)‖ * ‖row A (.inr j)‖ := by
    rw [← norm_J (row A (.inr j)), ← one]
    exact real_inner_le_norm _ _
  have some_long : 1 ≤ ‖row A (.inl j)‖ ∨ 1 ≤ ‖row A (.inr j)‖ := by
    by_contra! hc
    nlinarith [norm_nonneg (row A (.inl j)), norm_nonneg (row A (.inr j))]
  rcases some_long with long | long
  · obtain ⟨x, hx, big⟩ := long_row (b := b) hr long
    have := tube x hx
    exact big.trans (abs_le_of_sq_le_sq (by nlinarith) hR.le)
  · obtain ⟨x, hx, big⟩ := long_row (b := b) hr long
    have := tube x hx
    exact big.trans (abs_le_of_sq_le_sq (by nlinarith) hR.le)

end Arche.Lessons.Mechanics.Squeezing
