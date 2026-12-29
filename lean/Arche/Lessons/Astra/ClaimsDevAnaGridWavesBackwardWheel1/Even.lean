import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slope

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Even
open Finset Real
noncomputable section

/-- The even periodic extension of the corner. -/
def f (x : ℝ) := π - arccos (cos x)

lemma f_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2*π)) : f x = |x-π| := by
  unfold f
  rcases le_total x π with h | h
  · rw [arccos_cos hx.1 h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [← cos_two_pi_sub, arccos_cos (sub_nonneg.mpr hx.2) (by linarith),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

def c (N j : ℕ) : ℝ :=
  (∑ l ∈ range N, |2*π*l/N-π| * cos (2*π*↑((j*l)%N)/N))/N

def series (n : ℕ) (x : ℝ) : ℝ :=
  c (2*n+1) 0 + 2 * ∑ k ∈ range n, c (2*n+1) (k+1) * cos (↑(k+1 : ℕ) * x)

def slope (n : ℕ) (y : ℝ) : ℝ :=
  1 - 2 * ∑ k ∈ range n, c (2*n+1) (k+1) * ↑(k+1 : ℕ) * sin (↑(k+1 : ℕ)*y)

def remBound (n : ℕ) : ℝ :=
  ∑ k ∈ range n, |c (2*n+1) (k+1)| * (↑(k+1 : ℕ) : ℝ)^2

private lemma taylor_cos (x y : ℝ) : |cos x - cos y + sin y * (x-y)| ≤ (x-y)^2/2 := by
  by_cases h : y = x
  · simp [h]
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (f := cos) h (by fun_prop)
  have hd := (hasDerivAt_cos y).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_uIcc h) y Set.left_mem_uIcc)
  rw [show 1 = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval] at hz
  simp only [Nat.zero_add, iteratedDerivWithin_one, hd, smul_eq_mul] at hz
  norm_num [Nat.factorial] at hz
  have he : cos x - cos y + sin y * (x-y) = (-cos z) * (x-y)^2 / 2 := by
    linear_combination hz
  rw [he, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (x-y)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one z)

private lemma sumError (n : ℕ) (x y d : ℝ) (a u : ℕ → ℝ) :
    |(d + 2 * ∑ i ∈ range n, a i * cos (u i*x) - (π-x)) -
      (d + 2 * ∑ i ∈ range n, a i * cos (u i*y) - (π-y)) -
      (1 - 2 * ∑ i ∈ range n, a i * u i * sin (u i*y)) * (x-y)| ≤
    (∑ i ∈ range n, |a i| * (u i)^2) * (x-y)^2 := by
  rw [sub_mul, one_mul, mul_assoc 2 _ (x-y), sum_mul, mul_sum, mul_sum, mul_sum]
  rw [show ∀ a b c d : ℝ, (a+b-(π-x))-(a+c-(π-y))-(x-y-d) = b-c+d by intros; ring,
    ← sum_sub_distrib, ← sum_add_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h := mul_le_mul_of_nonneg_left (taylor_cos (u k * x) (u k * y))
    (by positivity : 0 ≤ 2 * |a k|)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, ← abs_mul] at h
  convert h using 1
  · congr 1; ring
  · norm_num; ring

lemma taylor (n : ℕ) (x y : ℝ) :
    |(series n x - (π-x)) - (series n y - (π-y)) - slope n y * (x-y)| ≤ remBound n * (x-y)^2 :=
  sumError n x y (c (2*n+1) 0) (fun k => c (2*n+1) (k+1)) (fun k => ↑(k+1 : ℕ))

private def pt (N l : ℕ) : ℝ := 2*π*l/N

private lemma sin_zero (N j : ℕ) (hN : 0 < N) :
    ∑ l ∈ range N, |pt N l-π| * sin (j*pt N l) = 0 := by
  let g (l : ℕ) := |pt N l-π| * sin (j*pt N l)
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have odd (l : ℕ) (hl : l ≤ N) : g (N-l) = -g l := by
    have he : pt N (N-l) = 2*π - pt N l := by
      unfold pt
      rw [Nat.cast_sub hl]
      field_simp
    unfold g
    rw [he, mul_sub, sin_nat_mul_two_pi_sub, show 2*π - pt N l - π = -(pt N l - π) by ring,
      abs_neg, mul_neg]
  have eq : (∑ l ∈ range (N-1), g (l+1)) = -∑ l ∈ range (N-1), g (l+1) := by
    conv_lhs => rw [← sum_range_reflect (fun i => g (i+1))]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro l hl
    rw [mem_range] at hl
    rw [show N-1-1-l+1 = N-(l+1) by omega, odd _ (by omega)]
  change ∑ l ∈ range N, g l = 0
  rw [show range N = range (N-1+1) by rw [Nat.sub_add_cancel hN], sum_range_succ']
  have hz : g 0 = 0 := by simp [g, pt]
  linarith

private lemma cos_mod (N j l : ℕ) (hN : 0 < N) :
    cos ((j : ℝ)*pt N l) = cos (pt N (j*l % N)) := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have eq : (j : ℝ)*pt N l = pt N (j*l % N) + ↑(j*l/N) * (2*π) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (j*l) N)
    push_cast at he
    unfold pt
    field_simp
    linear_combination -1 * he
  rw [eq, cos_add_nat_mul_two_pi]

private lemma projected (N j : ℕ) (hN : 0 < N) (x : ℝ) :
    (∑ l ∈ range N, |pt N l-π| * cos (j*(x-pt N l))) / N = c N j * cos (j*x) := by
  have term (l : ℕ) :
      |pt N l-π| * cos (j*(x-pt N l)) =
        |pt N l-π| * cos (pt N (j*l % N)) * cos (j*x) +
        |pt N l-π| * sin (j*pt N l) * sin (j*x) := by
    rw [mul_sub, cos_sub, cos_mod _ _ _ hN]
    ring
  simp_rw [term]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sin_zero N j hN, zero_mul, add_zero,
    c, div_mul_eq_mul_div]
  rfl

lemma series_congr {x y : ℝ} (h : cos x = cos y) (n : ℕ) : series n x = series n y := by
  have he (j : ℕ) : cos (↑j * x) = cos (↑j * y) := by
    have hx := Polynomial.Chebyshev.T_real_cos x j
    have hy := Polynomial.Chebyshev.T_real_cos y j
    rw [h] at hx
    simpa using hx.symm.trans hy
  simp_rw [series, he]

lemma bridge (n : ℕ) (x : ℝ) : Slope.wave n f x = series n x := by
  let N := 2*n+1
  have hN : 0 < N := by unfold N; omega
  let g (j l : ℕ) := |pt N l-π| * cos (j*(x-pt N l))
  have term (l : ℕ) (hl : l ∈ range N) :
      f (l*Slope.h n) * (Slope.kernel n (x-l*Slope.h n) / N) =
      g 0 l / N + 2 * (∑ k ∈ range n, g (k+1) l) / N := by
    have eq : (l : ℝ) * Slope.h n = pt N l := by
      unfold Slope.h pt
      change (l : ℝ) * (2*π/N) = _
      ring
    have hpt : pt N l ∈ Set.Icc (0 : ℝ) (2*π) := by
      unfold pt
      refine ⟨by positivity, (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr ?_⟩
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp hl).le) (by positivity)
    rw [eq, f_eq hpt, Slope.kernel]
    simp only [g, Nat.cast_zero, zero_mul, cos_zero, mul_one, Nat.cast_add, Nat.cast_one, ← mul_sum]
    ring
  change (∑ l ∈ range N, f (l*Slope.h n) * (Slope.kernel n (x-l*Slope.h n) / N)) = _
  rw [sum_congr rfl term, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, sum_comm, series]
  have p (j : ℕ) : (∑ l ∈ range N, g j l) / N = c N j * cos (j*x) :=
    projected N j hN x
  rw [p 0, Nat.cast_zero, zero_mul, cos_zero, mul_one, mul_div_assoc, sum_div]
  simp_rw [p]
  rfl

lemma error_eq (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) π) :
    Slope.wave n f x - f x = series n x - (π-x) := by
  rw [bridge, f, arccos_cos hx.1 hx.2]

lemma reduce (n : ℕ) (x : ℝ) : ∃ y ∈ Set.Icc (0 : ℝ) π,
    Slope.wave n f x - f x = series n y - (π-y) := by
  refine ⟨arccos (cos x), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
  rw [bridge, series_congr (cos_arccos (neg_one_le_cos x) (cos_le_one x)).symm n, f]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Even
