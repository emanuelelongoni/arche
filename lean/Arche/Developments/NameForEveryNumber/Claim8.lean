import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.approx.convergents.name-for-every-number`, the proof that
the reader writes from memory. The numbers `p', q'` of the page are `p2, q2`.
-/

/-- The mathematics of `m8`. That `q α - p` and `q2 α - p2` have opposite signs, neither `0`, is said
by their product being negative. Beyond the claim: equality holds only for `(x, y) = (q, p)`. -/
theorem strong (α : ℝ) (q p q2 p2 : ℤ) (hq : 1 ≤ q)
    (hdet : p * q2 - p2 * q = 1 ∨ p * q2 - p2 * q = -1)
    (hsign : (q * α - p) * (q2 * α - p2) < 0) (x y : ℤ) (hx : 1 ≤ x) (hx2 : x < q2) :
    |q * α - p| ≤ |x * α - y| ∧
      (|x * α - y| = |q * α - p| → x = q ∧ y = p) := by
  obtain ⟨d, hd, dd⟩ : ∃ d : ℤ, p * q2 - p2 * q = d ∧ d * d = 1 := by
    rcases hdet with h | h
    · exact ⟨1, h, by norm_num⟩
    · exact ⟨-1, h, by norm_num⟩
  -- the point (x, y) as a combination of the two arrows
  obtain ⟨u, hu⟩ : ∃ u, u = d * (y * q2 - p2 * x) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = d * (p * x - q * y) := ⟨_, rfl⟩
  have ex : x = u * q + v * q2 := by
    rw [hu, hv]; linear_combination (-d * x) * hd - x * dd
  have ey : y = u * p + v * p2 := by
    rw [hu, hv]; linear_combination (-d * y) * hd - y * dd
  have q2pos : 1 ≤ q2 := by omega
  have form : (x : ℝ) * α - y = u * (q * α - p) + v * (q2 * α - p2) := by
    rw [ex, ey]; push_cast; ring
  generalize (q : ℝ) * α - p = δ at hsign form ⊢
  generalize (q2 : ℝ) * α - p2 = ε at hsign form
  have δ0 : 0 < |δ| := abs_pos.mpr fun h => by simp [h] at hsign
  have ε0 : 0 < |ε| := abs_pos.mpr fun h => by simp [h] at hsign
  -- the signs of u and v
  have u0 : u ≠ 0 := by
    rintro rfl
    rcases le_or_gt v 0 with h | h
    · nlinarith
    · nlinarith
  have uv : u * v ≤ 0 := by
    by_contra c
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.mp c) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith
    · nlinarith
  -- the distances add up
  have sum : |(x : ℝ) * α - y| = |(u : ℝ)| * |δ| + |(v : ℝ)| * |ε| := by
    rw [form, ← abs_mul, ← abs_mul]
    have s : 0 ≤ (u * δ) * (v * ε) := by
      have : (u : ℝ) * v ≤ 0 := by exact_mod_cast uv
      nlinarith [mul_nonneg_of_nonpos_of_nonpos this hsign.le]
    rcases mul_nonneg_iff.mp s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)]; ring
  have u1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs u0
  have v1 : 0 ≤ |(v : ℝ)| * |ε| := by positivity
  rw [sum]
  refine ⟨by nlinarith, fun e => ?_⟩
  have v0 : v = 0 := by
    have : |(v : ℝ)| * |ε| = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact_mod_cast abs_eq_zero.mp h
    · exact absurd h ε0.ne'
  subst v0
  have u2 : |(u : ℝ)| = 1 := by
    have : (|(u : ℝ)| - 1) * |δ| = 0 := by
      push_cast at e; rw [abs_zero, zero_mul, add_zero] at e; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h δ0.ne'
  have u3 : |u| = 1 := by exact_mod_cast u2
  rcases (abs_eq (by norm_num)).mp u3 with h | h
  · subst h; constructor <;> omega
  · subst h; omega

/-- The claim `m8`. That `q α - p` and `q2 α - p2` have opposite signs, neither being `0`, is
written out as the two cases. -/
theorem certificate (α : ℝ) (q p q2 p2 : ℤ) (hq : 1 ≤ q) (_hqq : q ≤ q2)
    (hdet : p * q2 - p2 * q = 1 ∨ p * q2 - p2 * q = -1)
    (hsign : (0 < q * α - p ∧ q2 * α - p2 < 0) ∨ (q * α - p < 0 ∧ 0 < q2 * α - p2)) :
    ∀ x y : ℤ, 1 ≤ x → x < q2 → |q * α - p| ≤ |x * α - y| := by
  intro x y h1 h2
  refine (strong α q p q2 p2 hq hdet ?_ x y h1 h2).1
  rcases hsign with ⟨a, b⟩ | ⟨a, b⟩
  · exact mul_neg_of_pos_of_neg a b
  · exact mul_neg_of_neg_of_pos a b

end Arche.Developments.NameForEveryNumber.Claim8
