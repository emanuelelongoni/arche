import Mathlib

open Real Set

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Computations

theorem three_strengths (l m n : ℝ) :
    (∀ x y : ℝ, 10*x^2 + 8*x*y + 16*y^2 = l*x^2 + m*(x+2*y)^2 + n*(x-2*y)^2) ↔
      l = 6 ∧ m = 3 ∧ n = 1 := by
  constructor
  · intro h
    have ha := h 1 0
    have hb := h 0 1
    have hc := h 1 1
    norm_num at ha hb hc
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ x y
    ring

def displacement (p : ℝ × ℝ) (N : ℕ) (z : ℤ × ℤ) : ℝ :=
  N * (p.1*z.1 + p.2*z.2)

def closes (p : ℝ × ℝ) (N : ℕ) : Prop :=
  ∀ z : ℤ × ℤ, ∃ d : ℤ, (d : ℝ) = displacement p N z

theorem that_does_not_fit :
    closes (3, -1) 1 ∧ closes (0, 1) 1 ∧
    (∀ N : ℕ, 1 ≤ N → ¬ closes (1, sqrt 2) N) ∧
    (∀ k : ℕ, 0 < k → closes (1/2, 1/3) (6*k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨3*z.1-z.2, by push_cast; simp [displacement]; ring⟩
  · intro z
    exact ⟨z.2, by simp [displacement]⟩
  · intro N hN h
    obtain ⟨d, hd⟩ := h (0, 1)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    apply irrational_sqrt_two
    refine ⟨(d : ℚ)/N, ?_⟩
    push_cast
    apply (div_eq_iff (ne_of_gt hN')).mpr
    simpa [displacement, mul_comm] using hd
  · intro k _ z
    refine ⟨(k : ℤ)*(3*z.1+2*z.2), ?_⟩
    unfold displacement
    push_cast
    ring

theorem a_quarter_is_left (c : ℝ) (hc : 0 < c) :
    (∀ k : ℕ, sqrt (c*(1/4)^k) = sqrt c * (1/2)^k ∧
      sqrt (c*(1/4)^(k+1)) / sqrt (c*(1/4)^k) = 1/2) ∧
    Summable (fun k : ℕ => sqrt (c*(1/4)^k)) := by
  have he (k : ℕ) : sqrt (c*(1/4)^k) = sqrt c * (1/2)^k := by
    rw [sqrt_mul hc.le]
    congr 1
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  refine ⟨fun k => ⟨he k, ?_⟩, ?_⟩
  · rw [he, he, pow_succ]
    have hp : (0 : ℝ) < sqrt c * (1/2)^k := by positivity
    apply (div_eq_iff (ne_of_gt hp)).mpr
    ring
  · simp_rw [he]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).mul_left (sqrt c)

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Computations
