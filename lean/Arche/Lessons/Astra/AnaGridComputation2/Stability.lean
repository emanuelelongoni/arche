import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation2.Stability
open Real

lemma test (norm : ℝ → ℕ → ℝ) (mag : ℝ → ℤ → ℝ) (hmag : ∀ k j, 0 ≤ mag k j)
    (h : ∀ k n, IsLUB (Set.range fun j => mag k j ^ n) (norm k n))
    (T : ℝ) (hT : 0 < T) :
    (∃ K k₁ : ℝ, 0 < k₁ ∧ ∀ k : ℝ, 0 < k → k ≤ T → k ≤ k₁ →
      ∀ n : ℕ, n*k ≤ T → norm k n ≤ K) ↔
    ∃ C k₁ : ℝ, 0 ≤ C ∧ 0 < k₁ ∧ ∀ k : ℝ, 0 < k → k ≤ T → k ≤ k₁ →
      ∀ j, mag k j ≤ 1+C*k := by
  constructor
  · rintro ⟨B,k₁,h₁,stable⟩
    let K := max 1 B
    have hK : 1 ≤ K := le_max_left _ _
    have hpos : 0 < K := by linarith
    refine ⟨(K^2-1)/T,k₁,div_nonneg (by nlinarith) hT.le,h₁,?_⟩
    intro k hk kt small j
    let n := ⌊T/k⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by push_cast; exact (le_div_iff₀ hk).mpr (by simpa using kt))
    have nk : (n:ℝ)*k ≤ T := (le_div_iff₀ hk).mp (Nat.floor_le (by positivity))
    have next : T < ((n:ℝ)+1)*k := (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one (T/k))
    have twice : 1 ≤ n * (k/T*2) := by
      have m : (1:ℝ) ≤ n := by exact_mod_cast hn
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right m hk.le]
    have bound : mag k j ^ n ≤ K :=
      ((h k n).1 (Set.mem_range_self j)).trans
        ((stable k hk kt small n nk).trans (le_max_right _ _))
    have first : mag k j ≤ exp (k/T * (2 * log K)) := by
      by_contra! bad
      have upper : K ≤ exp (k/T * (2 * log K)) ^ n := by
        rw [← Real.exp_natCast_mul]
        calc
          K = exp (log K) := (exp_log hpos).symm
          _ ≤ _ := exp_le_exp.mpr (by
            nlinarith [mul_le_mul_of_nonneg_right twice (Real.log_nonneg hK)])
      exact (not_lt_of_ge bound) (upper.trans_lt (pow_lt_pow_left₀ bad (exp_pos _).le (by omega)))
    have r : k/T ≤ 1 := (div_le_iff₀ hT).mpr (by simpa using kt)
    have chord := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2*log K))
      (sub_nonneg.mpr r) (show 0 ≤ k/T by positivity) (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at chord
    rw [show exp (2*log K) = K^2 by rw [two_mul,exp_add,exp_log hpos,sq]] at chord
    exact first.trans (chord.trans_eq (by ring))
  · rintro ⟨C,k₁,hC,h₁,linear⟩
    refine ⟨exp (C*T),k₁,h₁,?_⟩
    intro k hk kt small n nk
    apply (h k n).2
    rintro _ ⟨j,rfl⟩
    calc
      mag k j ^ n ≤ exp (C*k) ^ n := pow_le_pow_left₀ (hmag k j)
        ((linear k hk kt small j).trans (by simpa [add_comm] using add_one_le_exp (C*k))) _
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul,exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left nk hC]

end Arche.Lessons.Astra.AnaGridComputation2.Stability
