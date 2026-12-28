import Mathlib

namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Growth

lemma convert_bound (m k : ℕ)
    (h : 2^((2*m^2+m)*m) < 2 * k * 2^((2*m)*(2*m)+m*m)) :
    (2:ℝ)^((2:ℝ)/27*(3*(m:ℝ))^3 - 4/9*(3*(m:ℝ))^2 - 1) < k := by
  let a := (2*m^2+m)*m
  let b := (2*m)*(2*m)+m*m
  have hh : (2:ℝ)^a < 2 * (k:ℝ) * 2^b := by exact_mod_cast h
  have he : (2:ℝ)/27*(3*(m:ℝ))^3 - 4/9*(3*(m:ℝ))^2 - 1 =
      (a:ℝ) - (b:ℝ) - 1 := by
    unfold a b
    push_cast
    ring
  rw [he, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast,
    Real.rpow_natCast, Real.rpow_one, div_lt_iff₀ (by norm_num : (0:ℝ) < 2),
    div_lt_iff₀ (by positivity : (0:ℝ) < 2^b), mul_comm (k:ℝ) 2]
  exact hh

lemma thirty (k : ℕ)
    (h : 2^((2*10^2+10)*10) < 2 * k * 2^((2*10)*(2*10)+10*10)) : 2^1599 < k := by
  have hh := convert_bound 10 k h
  rw [show (2:ℝ)/27*(3*((10:ℕ):ℝ))^3 - 4/9*(3*((10:ℕ):ℝ))^2 - 1 =
    ((1599:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hh
  have conv (n : ℕ) (hn : (2:ℝ)^n < (k:ℝ)) : 2^n < k := by exact_mod_cast hn
  exact conv 1599 hh

end Arche.Lessons.Astra.ClaimsSmallGroups1.Growth
