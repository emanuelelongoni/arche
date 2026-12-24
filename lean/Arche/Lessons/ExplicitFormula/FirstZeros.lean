import Mathlib
import Arche.Lessons.ExplicitFormula.FormulaSum

/-! Parts of the example nt.explicit.eg-first-zeros: the wave of a pair of zeros and the two exact
values. The numerical zeros of zeta and the table are not proved here. -/

open Complex
open scoped Real Chebyshev ComplexConjugate ArithmeticFunction.vonMangoldt
noncomputable section
namespace Arche.Lessons.ExplicitFormula.FirstZeros
open FormulaSum

/-- One wave: the points `ρ = 1/2 + iγ` and its conjugate together contribute
`-(2√x/|ρ|) cos(γ ln x - φ)`, `φ = arg ρ`. -/
theorem wave {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    let ρ : ℂ := 1/2 + γ * I;
    -((x : ℂ) ^ ρ / ρ + (x : ℂ) ^ (conj ρ) / conj ρ) = ((-2 * ((x : ℂ) ^ ρ / ρ).re : ℝ) : ℂ) ∧
    -2 * ((x : ℂ) ^ ρ / ρ).re = -(2 * √x / ‖ρ‖) * Real.cos (γ * Real.log x - arg ρ) := by
  intro ρ
  have r0 : ρ ≠ 0 := fun h => by simpa [ρ] using congrArg re h
  have n0 : (‖ρ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr r0
  constructor
  · have : (x : ℂ) ^ (conj ρ) / conj ρ = conj ((x : ℂ) ^ ρ / ρ) := by
      rw [map_div₀, cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
        conj_ofReal]
    rw [this, add_conj]; push_cast; ring
  · have e : (x : ℂ) ^ ρ / ρ =
        ((√x / ‖ρ‖ : ℝ) : ℂ) * exp ((γ * Real.log x - arg ρ : ℝ) * I) := by
      have p : (x : ℂ) ^ ρ = (√x : ℂ) * exp ((γ * Real.log x : ℝ) * I) := by
        rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le,
          show (Real.log x : ℂ) * ρ = ((Real.log x * (1/2) : ℝ) : ℂ) + (γ * Real.log x : ℝ) * I by
            simp only [ρ]; push_cast; ring, exp_add, ← ofReal_exp, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hx]
      have q := norm_mul_exp_arg_mul_I ρ
      rw [p, div_eq_iff r0]
      refine Eq.trans ?_ (congrArg (((√x / ‖ρ‖ : ℝ) : ℂ) *
        exp ((γ * Real.log x - arg ρ : ℝ) * I) * ·) q)
      rw [ofReal_sub, sub_mul, exp_sub, ofReal_div]
      field_simp
    rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]; ring

lemma psiLcm (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, Λ k = Real.log (Nat.lcmUpto n) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi, Nat.floor_natCast]
  exact Finset.sum_congr (by ext; simp [Nat.succ_le_iff]) fun _ _ => rfl

/-- `ψ₀(20.5) = ln 232792560`, and the number is the least common multiple of `1, …, 20`. -/
theorem valueTwenty : psi0 20.5 = Real.log 232792560 ∧ (Finset.Icc 1 20).lcm id = 232792560 := by
  have l : (Finset.Icc 1 20).lcm id = 232792560 := by decide +kernel
  have f : ⌊(20.5 : ℝ)⌋₊ = 20 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  refine ⟨?_, l⟩
  rw [psi0, f, psiLcm, Nat.lcmUpto, l, ite_eq_right (by norm_num)]
  norm_num

theorem valueHundred : psi0 100 = ψ 100 ∧
    ψ 100 = Real.log 69720375229712477164533808935312303556800 := by
  have l : (Finset.Icc 1 100).lcm id = 69720375229712477164533808935312303556800 := by
    decide +kernel
  have f : ⌊(100 : ℝ)⌋₊ = 100 := by exact_mod_cast Nat.floor_natCast (R := ℝ) 100
  have p : ψ 100 = Real.log 69720375229712477164533808935312303556800 := by
    have := Chebyshev.psi_eq_log_lcmUpto 100
    rw [Nat.lcmUpto, l] at this
    exact_mod_cast this
  have v : Λ 100 = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun h => by
    obtain ⟨q, k, hq, -, e⟩ := (isPrimePow_nat_iff _).mp h
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow (by rw [e]; norm_num))
    have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp
      (Nat.prime_five.dvd_of_dvd_pow (by rw [e]; norm_num))
    omega
  refine ⟨?_, p⟩
  rw [psi0, f, psiLcm, Nat.lcmUpto, l, v, p]; norm_num

lemma logBetween {N k m : ℕ} (hk : 0 < k) (h1 : 2 ^ m ≤ N ^ k) (h2 : N ^ k ≤ 2 ^ (m + 1)) :
    m / k * Real.log 2 ≤ Real.log N ∧ Real.log N ≤ (m + 1) / k * Real.log 2 := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have N0 : (0 : ℝ) < (N : ℝ) ^ k := by exact_mod_cast (pow_pos two_pos m).trans_le h1
  have a := Real.log_le_log (by positivity) (show (2 : ℝ) ^ m ≤ (N : ℝ) ^ k by exact_mod_cast h1)
  have b := Real.log_le_log N0 (show (N : ℝ) ^ k ≤ (2 : ℝ) ^ (m + 1) by exact_mod_cast h2)
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at b
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ k0]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ k0]; linarith

/-- The decimals of the two exact values. -/
theorem decimals : |psi0 20.5 - 19.266| ≤ 0.0005 ∧ |psi0 100 - 94.045| ≤ 0.0005 := by
  have a := logBetween (N := 232792560) (k := 6000) (m := 166766) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b := logBetween (N := 69720375229712477164533808935312303556800) (k := 6000) (m := 814072)
    (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at a b
  rw [valueHundred.1, valueHundred.2, valueTwenty.1, abs_le, abs_le]
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a.1, a.2, b.1, b.2]

end Arche.Lessons.ExplicitFormula.FirstZeros
