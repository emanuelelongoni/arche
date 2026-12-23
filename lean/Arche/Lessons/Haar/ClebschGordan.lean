import Arche.Lessons.Haar.SuTwo
noncomputable section
namespace Arche.Lessons.Haar.ClebschGordan
open Arche.Lessons.Haar.SuTwo Finset Complex

private lemma interior (m n : ℕ) (h : n ≤ m) (t : ℝ) (ht : Real.sin t ≠ 0) :
    χ m t * χ n t = ∑ k ∈ range (n+1), χ (m+n-2*k) t := by
  let a := (m+1 : ℝ)
  let b := fun k : ℕ => (n : ℝ)-2*k
  have reflect : (∑ k ∈ range (n+1), wave t (-a) * wave t (b k)) =
      ∑ k ∈ range (n+1), wave t (-(a+b k)) := by
    rw [← sum_range_reflect (fun k => wave t (-a) * wave t (b k))]
    apply sum_congr rfl
    intro k hk
    have l := mem_range.mp hk
    rw [product]
    congr 1
    dsimp [b]
    rw [Nat.cast_sub (by omega)]
    ring
  have e : (wave t a - wave t (-a)) * χ n t =
      ∑ k ∈ range (n+1), (wave t (a+b k) - wave t (-(a+b k))) := by
    change _ * (∑ k ∈ range (n+1), wave t (b k)) = _
    rw [sub_mul, mul_sum, mul_sum, reflect, sum_sub_distrib]
    simp_rw [product]
  have term (j : ℕ) : wave t (j+1) - wave t (-(j+1 : ℝ)) =
      χ j t * (2*I*(Real.sin t : ℂ)) := by
    rw [diff, ← sine]; ring
  apply mul_right_cancel₀ (show 2*I*(Real.sin t : ℂ) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht))
  rw [sum_mul, mul_right_comm, ← term, e]
  apply sum_congr rfl
  intro k hk
  have l := mem_range.mp hk
  rw [← term]
  have ix : a+b k = ↑(m+n-2*k : ℕ) + (1 : ℝ) := by
    dsimp [a,b]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [ix]

/-- x.top.haar.clebsch-gordan.solution, step 1 on all conjugacy angles. -/
theorem characters (m n : ℕ) (h : n ≤ m) :
    Set.EqOn (fun t => χ m t * χ n t)
      (fun t => ∑ k ∈ range (n+1), χ (m+n-2*k) t) (Set.Icc 0 Real.pi) := by
  rw [← closure_Ioo Real.pi_pos.ne]
  apply Set.EqOn.closure
  · intro t ht
    exact interior m n h t (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  all_goals unfold χ wave; fun_prop

def poly (n : ℕ) (c : ℕ → ℂ) (u v : ℂ) :=
  ∑ k ∈ range (n+1), c k * u^(n-k) * v^k

/-- x.top.haar.clebsch-gordan.solution, step 2. Kernel test at minus identity. -/
theorem central (n : ℕ) :
    (∀ c u v, poly n c (-u) (-v) = poly n c u v) ↔ Even n := by
  have act (c : ℕ → ℂ) (u v : ℂ) : poly n c (-u) (-v) = (-1)^n * poly n c u v := by
    rw [poly, poly, mul_sum]
    apply sum_congr rfl
    intro k hk
    have l := mem_range.mp hk
    rw [neg_pow, neg_pow, show (-1 : ℂ)^n = (-1 : ℂ)^(n-k)*(-1)^k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    ring
  constructor
  · intro h
    specialize h (fun _ => 1) 1 1
    rw [act] at h
    have e : (-1 : ℂ)^n = 1 := mul_right_cancel₀
      (show poly n (fun _ => 1) 1 1 ≠ 0 by simpa [poly] using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n+1 : ℕ) : ℂ) ≠ 0)) (h.trans (one_mul _).symm)
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp e
  · intro h c u v
    rw [act, h.neg_one_pow, one_mul]

end Arche.Lessons.Haar.ClebschGordan
