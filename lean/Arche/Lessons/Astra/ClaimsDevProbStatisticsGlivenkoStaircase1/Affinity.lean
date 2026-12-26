import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Affinity

open Real Finset

noncomputable def coin (p q : ℝ) :=
  √(p*q) + √((1-p)*(1-q))

theorem m2 :
    (∀ {ι : Type*} [Fintype ι] (p q : ι → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      (∑ i, p i) = 1 → (∑ i, q i) = 1 → p ≠ q → (∑ i, √(p i * q i)) < 1) ∧
    coin (1/2) (4/5) ^ 2 = 9/10 ∧ (0.9 : ℝ)^50 < 0.0052 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro ι inst p q hp hq sp sq ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have nd : √(p j) ≠ √(q j) := by
      intro e
      apply hj
      rw [← Real.sq_sqrt (hp j), ← Real.sq_sqrt (hq j), e]
    have pos := sum_pos' (s := univ) (f := fun i => (√(p i) - √(q i))^2)
      (fun i _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr nd)⟩
    have eq (i) : (√(p i) - √(q i))^2 = p i + q i - 2*√(p i * q i) := by
      rw [sub_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i), Real.sqrt_mul (hp i)]
      ring
    simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, sp,sq] at pos
    linarith
  · unfold coin
    rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      mul_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num
    have h : √((1/2 : ℝ) * (4/5) * ((1-1/2)*(1-4/5))) = 1/5 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    norm_num at h
    linarith

theorem m5 (s t : ℝ) (hs : s ∈ Set.Icc 0 (π/2)) (ht : t ∈ Set.Icc 0 (π/2)) :
    coin (cos s ^ 2) (cos t ^ 2) = cos (s - t) := by
  have pair (x : ℝ) (hx : x ∈ Set.Icc 0 (π/2)) :
      √(cos x ^ 2) = cos x ∧ √(1 - cos x ^ 2) = sin x := by
    have := Real.pi_pos
    constructor
    · exact Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [hx.1,hx.2]))
    · rw [← Real.sin_sq_add_cos_sq x, add_sub_cancel_right]
      exact Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc (by constructor <;> linarith [hx.1,hx.2]))
  rw [coin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (by nlinarith [Real.sin_sq_add_cos_sq s,
    sq_nonneg (sin s)]), (pair s hs).1,(pair s hs).2,(pair t ht).1,(pair t ht).2, cos_sub]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Affinity
