import Arche.Lessons.Next.N5GoodFractions.Simultaneous

/-! Three cosines near one (`x.nt.good-fractions.three-cosines.solution`). -/

namespace Arche.Lessons.Next.N5GoodFractions.ThreeCosines

open Real

/-- An argument that differs from `2πp` by less than `2π/N` has a cosine near one. -/
lemma near {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} {n : ℕ} {p : ℤ} (hx : x = 2*π*(n*y))
    (h : |n*y - p| < 1/N) : 1 - (2*π/N)^2/2 < cos x := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  -- the distance from `2πp`
  have d : |x - p*(2*π)| < 2*π/N := by
    rw [hx, show 2*π*(n*y) - p*(2*π) = 2*π*(n*y - p) by ring, abs_mul, abs_of_pos two_pi_pos]
    calc _ < 2*π*(1/N) := mul_lt_mul_of_pos_left h two_pi_pos
      _ = _ := by ring
  have c := one_sub_sq_div_two_le_cos (x := x - p*(2*π))
  rw [cos_sub_int_mul_two_pi] at c
  have s : (x - p*(2*π))^2 < (2*π/N)^2 := sq_lt_sq' (by linarith [(abs_lt.mp d).1]) (abs_lt.mp d).2
  linarith

/-- Both steps, for any number `N` of boxes on each side. -/
lemma boxes {N : ℕ} (hN : 1 ≤ N) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N^3 ∧
    3 - 3/2*(2*π/N)^2 < cos n + cos (n*√2) + cos (n*√3) := by
  -- step 1
  obtain ⟨n, p, n1, n2, h⟩ := (Simultaneous.simultaneous (m := 3) (by norm_num)
    ![1/(2*π), √2/(2*π), √3/(2*π)]).1 N hN
  refine ⟨n, n1, n2, ?_⟩
  -- step 2
  have P := pi_pos.ne'
  have c1 := near hN (x := n) (by simp; field_simp) (h 0)
  have c2 := near hN (x := n*√2) (by simp; field_simp) (h 1)
  have c3 := near hN (x := n*√3) (by simp; field_simp) (h 2)
  linarith

/-- `x.nt.good-fractions.three-cosines.solution`. -/
theorem three_cosines : (77:ℕ)^3 = 456533 ∧ ∃ n : ℕ, 1 ≤ n ∧ n ≤ 77^3 ∧
    cos n + cos (n*√2) + cos (n*√3) > 2.99 := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨n, n1, n2, h⟩ := boxes (N := 77) (by norm_num)
  refine ⟨n, n1, n2, ?_⟩
  have e : (3:ℝ) - 3/2*(2*π/(77:ℕ))^2 = 3 - 6*π^2/5929 := by push_cast; ring
  have b : 6*π^2 < 59.29 := by nlinarith [pi_lt_d4, pi_pos]
  rw [e] at h
  linarith

/-- The remark: the sum is `3` for `n = 0`, and every bound below `3` is exceeded by some `n ≥ 1`. -/
theorem remark : cos (0:ℕ) + cos ((0:ℕ)*√2) + cos ((0:ℕ)*√3) = 3 ∧
    ∀ c : ℝ, c < 3 → ∃ n : ℕ, 1 ≤ n ∧ cos n + cos (n*√2) + cos (n*√3) > c := by
  refine ⟨by norm_num, fun c hc => ?_⟩
  have z : Filter.Tendsto (fun N : ℕ => 3 - 3/2*(2*π/(N:ℝ))^2) Filter.atTop (nhds 3) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2*π)).pow 2).const_mul (3/2)).const_sub 3
  obtain ⟨N, hN, N1⟩ := ((z.eventually_const_lt hc).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨n, n1, -, h⟩ := boxes N1
  exact ⟨n, n1, hN.trans h⟩

end Arche.Lessons.Next.N5GoodFractions.ThreeCosines
