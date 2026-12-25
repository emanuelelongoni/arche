import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim7

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m7` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "From the slope back to the way" (the wild slope).
-/

/-- The function `x² sin(1/x²)`, with the value 0 at 0. -/
noncomputable def F (x : ℝ) : ℝ := if x = 0 then 0 else x ^ 2 * Real.sin (1 / x ^ 2)

/-- Its slope: `2x sin(1/x²) - (2/x) cos(1/x²)`, and 0 at 0. -/
noncomputable def slope (x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * Real.sin (1 / x ^ 2) - 2 / x * Real.cos (1 / x ^ 2)

/-- `|F(x)| ≤ x²`, the reason of the text for the slope at 0. -/
theorem F_le (x : ℝ) : |F x| ≤ x ^ 2 := by
  unfold F
  split_ifs with h
  · simp [h]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

theorem hasDerivAt_F (x : ℝ) : HasDerivAt F (slope x) x := by
  by_cases h : x = 0
  · subst h
    have s : slope 0 = 0 := ite_eq_left rfl
    have z : F 0 = 0 := ite_eq_left rfl
    rw [s, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [z, smul_zero, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    apply (F_le y).trans
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
  · have i : HasDerivAt (fun y : ℝ => 1 / y ^ 2) (-2 / x ^ 3) x := by
      have := (hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 h)
      simp only [one_div]
      convert this using 1
      push_cast
      field_simp
    have g := (hasDerivAt_pow 2 x).fun_mul i.sin
    have e : F =ᶠ[nhds x] fun y => y ^ 2 * Real.sin (1 / y ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact ite_eq_right hy
    refine (g.congr_of_eventuallyEq e).congr_deriv ?_
    rw [slope, ite_eq_right h]
    push_cast
    field_simp
    ring

/-- At `x = 1/√(mπ)` the sine is 0, the cosine is `(-1)^m`, and the slope is `-2√(mπ)(-1)^m`. -/
theorem slope_at (m : ℕ) (hm : 0 < m) :
    slope (1 / √(m * Real.pi)) = -(2 * √(m * Real.pi)) * (-1) ^ m := by
  have p : 0 < (m : ℝ) * Real.pi := mul_pos (by exact_mod_cast hm) Real.pi_pos
  have q := Real.sqrt_pos.2 p
  have e : 1 / (1 / √(m * Real.pi)) ^ 2 = m * Real.pi := by
    rw [div_pow, one_pow, one_div_one_div, Real.sq_sqrt p.le]
  rw [slope, ite_eq_right (one_div_pos.2 q).ne', e, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp
  ring

/-- For every bound there are such points as near to 0 as one likes, for even and for odd `m`. -/
theorem far (δ C : ℝ) (hδ : 0 < δ) (r : ℕ) :
    ∃ n : ℕ, 0 < 2 * n + 1 + r ∧ 1 / √((2 * n + 1 + r : ℕ) * Real.pi) ∈ Ioc 0 δ ∧
      C < 2 * √((2 * n + 1 + r : ℕ) * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) |C| ^ 2)
  have M : 0 < max (1 / δ) |C| := lt_max_of_lt_left (one_div_pos.2 hδ)
  have g : max (1 / δ) |C| < √((2 * n + 1 + r : ℕ) * Real.pi) := by
    apply Real.lt_sqrt_of_sq_lt
    have h3 := Real.pi_gt_three
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have q := M.trans g
  refine ⟨n, by omega, ⟨one_div_pos.2 q, ?_⟩, ?_⟩
  · rw [one_div_le q hδ]
    exact (le_max_left _ _).trans g.le
  · linarith [le_abs_self C, le_max_right (1 / δ) |C|]

/-- The claim `m7`. -/
theorem certificate :
    -- the function has a slope at every point
    (∀ x : ℝ, HasDerivAt F (slope x) x) ∧
    -- with these values
    (∀ x : ℝ, x ≠ 0 →
      slope x = 2 * x * Real.sin (1 / x ^ 2) - 2 / x * Real.cos (1 / x ^ 2)) ∧
    slope 0 = 0 ∧ (∀ x : ℝ, |F x| ≤ x ^ 2) ∧
    -- on `(0, 1]` the slope is bounded neither from above nor from below
    (¬ BddAbove (slope '' Ioc 0 1) ∧ ¬ BddBelow (slope '' Ioc 0 1)) ∧
    -- and it passes every bound as near to 0 as one likes
    (∀ δ : ℝ, 0 < δ → ∀ C : ℝ,
      (∃ x ∈ Ioc 0 δ, C < slope x) ∧ ∃ x ∈ Ioc 0 δ, slope x < C) ∧
    -- so it is not integrable from 0 to 1
    ¬ Integrable slope 0 1 := by
  have W : ∀ δ : ℝ, 0 < δ → ∀ C : ℝ,
      (∃ x ∈ Ioc 0 δ, C < slope x) ∧ ∃ x ∈ Ioc 0 δ, slope x < C := by
    intro δ hδ C
    constructor
    · obtain ⟨n, p, hx, hC⟩ := far δ C hδ 0
      refine ⟨_, hx, ?_⟩
      rw [slope_at _ p, Odd.neg_one_pow ⟨n, by omega⟩]
      linarith
    · obtain ⟨n, p, hx, hC⟩ := far δ (-C) hδ 1
      refine ⟨_, hx, ?_⟩
      rw [slope_at _ p, Even.neg_one_pow ⟨n + 1, by omega⟩]
      linarith
  have U : ¬ BddAbove (slope '' Ioc 0 1) := by
    rintro ⟨C, hC⟩
    obtain ⟨x, hx, h⟩ := (W 1 one_pos C).1
    exact h.not_ge (hC (mem_image_of_mem _ hx))
  refine ⟨hasDerivAt_F, fun x h => ite_eq_right h, ite_eq_left rfl, F_le, ⟨U, ?_⟩, W, ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨x, hx, h⟩ := (W 1 one_pos C).2
    exact h.not_ge (hC (mem_image_of_mem _ hx))
  · rintro ⟨⟨M, hM⟩, -⟩
    refine U ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (hM x (Ioc_subset_Icc_self hx))

end Arche.Developments.BrokenMilometer.Claim7
