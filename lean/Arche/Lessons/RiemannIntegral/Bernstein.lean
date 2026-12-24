import Mathlib

open Set Polynomial Finset
namespace Arche.Lessons.RiemannIntegral.Bernstein

private def w (n k : ℕ) (x : ℝ) := x^k * (1-x)^(n-k) * n.choose k

private lemma mass (n : ℕ) (x : ℝ) : ∑ k ∈ range (n+1), w n k x = 1 := by
  unfold w
  rw [← add_pow, show x + (1-x) = 1 by ring, one_pow]

private lemma shift (n : ℕ) (x : ℝ) (g : ℝ → ℝ) :
    ∑ k ∈ range (n+1+1), (k:ℝ) * g (k-1) * w (n+1) k x =
    ((n:ℝ)+1)*x * ∑ k ∈ range (n+1), g k * w n k x := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro k _
  have h : ((n:ℝ)+1) * n.choose k = ((n+1).choose (k+1):ℝ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold w
  rw [Nat.cast_add_one, add_sub_cancel_right, Nat.add_sub_add_right, pow_succ]
  linear_combination -(g k * x^k * x * (1-x)^(n-k)) * h

private lemma first (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n+1), (k:ℝ) * w n k x = n*x := by
  cases n with
  | zero => simp
  | succ n => simpa [mass] using shift n x (fun _ => 1)

private lemma second (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n+1), (k:ℝ)^2 * w n k x = n*(n-1:ℝ)*x^2 + n*x := by
  have fac : ∑ k ∈ range (n+1), (k:ℝ)*(k-1) * w n k x = n*(n-1:ℝ)*x^2 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [shift n x (fun y => y), first]
      push_cast
      ring
  rw [← fac, ← first, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

private lemma variance (n : ℕ) (hn : 0 < (n:ℝ)) (x : ℝ) :
    ∑ k ∈ range (n+1), ((k:ℝ)/n-x)^2 * w n k x = x*(1-x)/n := by
  calc
    _ = ∑ k ∈ range (n+1), ((1/(n:ℝ)^2) * (k^2 * w n k x) -
        (2*x/n) * (k * w n k x) + x^2 * w n k x) := by
      exact sum_congr rfl fun k _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        second, first, mass]
      field_simp
      ring

/-- ana.integral.weierstrass.proof-by-coin-tosses on the unit interval. -/
theorem unitApprox (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (ε : ℝ) (he : 0 < ε) : ∃ p : ℝ[X], ∀ x ∈ Icc (0:ℝ) 1, |f x - p.eval x| ≤ ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  simp only [Real.norm_eq_abs] at hM
  have hM0 := (abs_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (M / (ε*d^2))
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let A := 2*M/d^2
  have hA : 0 ≤ A := by unfold A; positivity
  have small : A * (1/(4*n:ℝ)) ≤ ε/2 := by
    unfold A
    rw [div_lt_iff₀ (by positivity)] at hn
    field_simp
    linarith
  refine ⟨∑ k ∈ range (n+1), C (f (k/n:ℝ)) *
    (X^k * (1-X)^(n-k) * C (n.choose k : ℝ)), fun x hx => ?_⟩
  have hv : ∑ k ∈ range (n+1), ((k:ℝ)/n-x)^2 * w n k x ≤ 1/(4*n:ℝ) := by
    rw [variance n hn0]
    field_simp
    nlinarith [sq_nonneg (x-1/2)]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  change |f x - ∑ k ∈ range (n+1), f (k/n:ℝ) * w n k x| ≤ ε
  have eq : f x = ∑ k ∈ range (n+1), f x * w n k x := by rw [← mul_sum, mass, mul_one]
  conv_lhs => arg 1; lhs; rw [eq]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range (n+1), (ε/2 * w n k x + A * (((k:ℝ)/n-x)^2 * w n k x)) := by
      apply sum_le_sum
      intro k hk
      have hw : 0 ≤ w n k x := by
        have := hx.1
        have : 0 ≤ 1-x := sub_nonneg.mpr hx.2
        unfold w
        positivity
      have hy : (k/n:ℝ) ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))⟩
      rw [← sub_mul, abs_mul, abs_of_nonneg hw, ← mul_assoc A, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ hw
      by_cases h : |(k/n:ℝ)-x| < d
      · have near := hu _ hy _ hx (by rwa [Real.dist_eq])
        rw [Real.dist_eq, abs_sub_comm] at near
        exact near.le.trans (le_add_of_nonneg_right (by positivity))
      · have far : d^2 ≤ ((k/n:ℝ)-x)^2 := by
          simpa using pow_le_pow_left₀ hd.le (le_of_not_gt h) 2
        have big : 2*M ≤ A * ((k/n:ℝ)-x)^2 := by
          unfold A
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left far (by positivity)
        linarith [abs_sub (f x) (f (k/n:ℝ)), hM x hx, hM _ hy]
    _ ≤ ε := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass]
      linarith [mul_le_mul_of_nonneg_left hv hA]

/-- ana.integral.weierstrass.proof-by-coin-tosses, transported to any closed interval. -/
theorem approximate (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (ε : ℝ) (he : 0 < ε) : ∃ p : ℝ[X], ∀ x ∈ Icc a b, |f x - p.eval x| ≤ ε := by
  by_cases hab : a < b
  · have hd := sub_pos.mpr hab
    let T := fun t : ℝ => a + (b-a)*t
    have maps : MapsTo T (Icc 0 1) (Icc a b) := by
      intro t ht
      unfold T
      constructor <;> nlinarith [ht.1,ht.2]
    obtain ⟨p,hp⟩ := unitApprox (f ∘ T) (hf.comp (by unfold T; fun_prop) maps) ε he
    refine ⟨p.comp ((X - C a) * C (b-a)⁻¹), fun x hx => ?_⟩
    have ht : (x-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_one hd).mpr (by linarith [hx.2])⟩
    have eq : T ((x-a)/(b-a)) = x := by unfold T; field_simp; ring
    have h := hp _ ht
    rw [Function.comp_apply, eq] at h
    simpa only [eval_comp, eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv] using h
  · refine ⟨C (f a), fun x hx => ?_⟩
    have : x = a := by linarith [hx.1,hx.2]
    simpa [this] using he.le

end Arche.Lessons.RiemannIntegral.Bernstein
