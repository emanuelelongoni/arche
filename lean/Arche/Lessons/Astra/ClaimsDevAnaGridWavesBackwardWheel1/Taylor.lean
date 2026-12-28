import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Taylor

open Complex

def sinCoeff (i : ℕ) : ℚ :=
  (if i % 2 = 1 then (-1 : ℚ) ^ (i / 2) else 0) / (i.factorial : ℚ)

def cosCoeff (i : ℕ) : ℚ :=
  (if i % 2 = 0 then (-1 : ℚ) ^ (i / 2) else 0) / (i.factorial : ℚ)

def expCoeff (i : ℕ) : ℚ := 1 / (i.factorial : ℚ)

noncomputable def poly (coeff : ℕ → ℚ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, (coeff i : ℝ) * x ^ i

private theorem trigPoly (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((x : ℂ) * I) ^ i / i.factorial) =
      (poly cosCoeff n x : ℂ) + (poly sinCoeff n x : ℂ) * I := by
  unfold poly
  rw [ofReal_sum, ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have p : I ^ i = I ^ (i % 2) * (-1 : ℂ) ^ (i / 2) := by
    conv => lhs; rw [← Nat.mod_add_div i 2, pow_add, pow_mul, I_sq]
  rw [mul_pow, p]
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;>
    simp [cosCoeff, sinCoeff, h] <;> ring

private theorem trigBound {x : ℝ} (h : |x| ≤ 7) :
    ‖exp ((x : ℂ) * I) - ((poly cosCoeff 64 x : ℂ) + (poly sinCoeff 64 x : ℂ) * I)‖
      ≤ 1 / 10 ^ 28 := by
  rw [← trigPoly]
  have hx : ‖(x : ℂ) * I‖ ≤ 7 := by simpa using h
  refine (Complex.exp_bound' (by norm_num; linarith)).trans ?_
  grw [hx]
  norm_num [Nat.factorial]

theorem sin_bound {x : ℝ} (h : |x| ≤ 7) : |Real.sin x - poly sinCoeff 64 x| ≤ 1 / 10 ^ 28 := by
  simpa using (Complex.abs_im_le_norm _).trans (trigBound h)

theorem cos_bound {x : ℝ} (h : |x| ≤ 7) : |Real.cos x - poly cosCoeff 64 x| ≤ 1 / 10 ^ 28 := by
  simpa using (Complex.abs_re_le_norm _).trans (trigBound h)

theorem exp_bound {x : ℝ} (h : |x| ≤ 2) : |Real.exp x - poly expCoeff 40 x| ≤ 1 / 10 ^ 28 := by
  have hx : ‖(x : ℂ)‖ ≤ 2 := by simpa using h
  have p : (∑ i ∈ Finset.range 40, (x : ℂ) ^ i / i.factorial) = (poly expCoeff 40 x : ℂ) := by
    unfold poly
    rw [ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [expCoeff]
    ring
  have b := Complex.exp_bound' (x := x) (n := 40) (by norm_num; linarith)
  rw [p] at b
  have b' := (Complex.abs_re_le_norm _).trans b
  grw [hx] at b'
  norm_num [Nat.factorial] at b'
  exact b'.trans (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Taylor
