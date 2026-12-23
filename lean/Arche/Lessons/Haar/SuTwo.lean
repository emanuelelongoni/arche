import Mathlib
noncomputable section
namespace Arche.Lessons.Haar.SuTwo
open Complex Finset
def wave (t a : ℝ) := Complex.exp ((a*t : ℝ) * I)
def χ (n : ℕ) (t : ℝ) := ∑ k ∈ range (n+1), wave t (n-2*(k : ℝ))

lemma product (t a b : ℝ) : wave t a * wave t b = wave t (a+b) := by
  simp [wave, add_mul, Complex.exp_add]

lemma diff (t a : ℝ) :
    wave t a - wave t (-a) = 2 * I * (Real.sin (a*t) : ℂ) := by
  rw [ofReal_sin, Complex.sin]
  simp only [wave, neg_mul, ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- top.haar.su-two.proof, step 2. Diagonal weights on monomials. -/
theorem weight (n k : ℕ) (hk : k ≤ n) (u v : ℂ) (t : ℝ) :
    (u * wave t 1)^(n-k) * (v * wave t (-1))^k =
    wave t (n-2*(k : ℝ)) * (u^(n-k) * v^k) := by
  have pow (a : ℝ) (j : ℕ) : wave t a ^ j = wave t (j*a) := by
    simp [wave, mul_assoc, Complex.exp_natCast_mul]
  rw [mul_pow, mul_pow, pow, pow]
  have e : (n : ℝ)-2*k = ↑(n-k : ℕ)* (1 : ℝ) + k*(-1) := by
    rw [Nat.cast_sub hk]; ring
  rw [e, ← product]
  ring

/-- top.haar.su-two.proof, character formula without division at the endpoints. -/
theorem sine (n : ℕ) (t : ℝ) :
    χ n t * (Real.sin t : ℂ) = Real.sin ((n+1 : ℝ)*t) := by
  let f := fun k : ℕ => wave t (n+1-2*(k : ℝ))
  have tel (k : ℕ) : wave t (n-2*(k : ℝ)) * (wave t 1 - wave t (-1)) =
      f k - f (k+1) := by
    rw [mul_sub, product, product]
    dsimp [f]
    push_cast
    congr 2 <;> ring
  have e : χ n t * (wave t 1 - wave t (-1)) =
      wave t (n+1) - wave t (-(n+1 : ℝ)) := by
    rw [χ, sum_mul]
    simp_rw [tel]
    rw [sum_range_sub']
    dsimp [f]
    push_cast
    congr 2 <;> ring
  rw [diff, diff, one_mul] at e
  apply mul_left_cancel₀ (show (2 : ℂ)*I ≠ 0 from mul_ne_zero (by norm_num) I_ne_zero)
  rw [← e]
  ring

/-- top.haar.su-two.proof, step 2. Norm calculation for the Weyl density. -/
theorem normIntegral (n : ℕ) :
    2 / Real.pi * (∫ t in (0 : ℝ)..Real.pi, ‖χ n t‖^2 * Real.sin t ^ 2) = 1 := by
  have eq (t : ℝ) : ‖χ n t‖^2 * Real.sin t ^ 2 = Real.sin ((n+1 : ℝ)*t)^2 := by
    have e := congrArg (fun z : ℂ => ‖z‖^2) (sine n t)
    simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using e
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2)
    (by positivity : (n+1 : ℝ) ≠ 0), integral_sin_sq, mul_zero, smul_eq_mul]
  have h : Real.sin ((n+1 : ℝ)*Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi (n+1)
  simp only [h, Real.sin_zero, zero_mul, sub_zero, zero_add]
  have hp := Real.pi_pos
  field_simp

end Arche.Lessons.Haar.SuTwo
