import Arche.Lessons.FourierSeries.Unique
import Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Family

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.All
open Arche.Lessons.FourierSeries Bessel Fejer Filter Topology
noncomputable section

def s (g : F) (N : ℕ) := (poly (band N) (a g) 0).re
def b (g : F) (N : ℕ) := (sigma g N 0).re

lemma coeff (u : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    a (poly u c) n = if n ∈ u then c n else 0 := by
  rw [← coord]
  simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right, orth]
  simp

lemma weighted (g : F) (N : ℕ) (n : ℤ) :
    (N:ℂ) * a (sigma g N) n = ↑(N-n.natAbs) * a g n := by
  rw [sigma,coeff]
  by_cases h : n.natAbs < N
  · have hn : n ∈ band N := by simp only [band,Finset.mem_Icc]; omega
    rw [ite_eq_left hn,w]
    have ne : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  · simp [w,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

lemma step (g : F) (N : ℕ) :
    ((N:ℝ)+1)*b g (N+1) = N*b g N + s g N := by
  have h : ((N+1:ℕ):ℂ) • sigma g (N+1) =
      (N:ℂ) • sigma g N + poly (band N) (a g) := by
    apply Unique.averages
    funext n
    rw [← coord,← coord]
    simp only [map_smul,map_add,inner_add_right,inner_smul_right,coord,weighted,coeff]
    split
    · next hn =>
      simp only [band,Finset.mem_Icc] at hn
      rw [show N+1-n.natAbs = N-n.natAbs + 1 by omega]
      push_cast; ring
    · next hn =>
      simp only [band,Finset.mem_Icc] at hn
      rw [show N+1-n.natAbs = 0 by omega,show N-n.natAbs = 0 by omega]
      simp
  simpa [b,s,smul_apply,Complex.mul_re] using congrArg (fun f : F => (f 0).re) h

lemma impossible (g : F) : ¬ ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Real.log n / 4 - M ≤ s g n := by
  rintro ⟨M,h⟩
  obtain ⟨C,hC⟩ := (fejer g).norm.bddAbove_range
  have bd (n : ℕ) : |b g n| ≤ C :=
    (Complex.abs_re_le_norm _).trans (((sigma g n).norm_coe_le_norm 0).trans (hC ⟨n,rfl⟩))
  obtain ⟨n,hn,hlog⟩ := ((eventually_ge_atTop 1).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop (4*(3*C+M))))).exists
  change 4*(3*C+M) < Real.log n at hlog
  have lower (k : ℕ) : (n:ℝ)*b g n + k*(Real.log n / 4 - M) ≤ ((n+k:ℕ):ℝ)*b g (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have logle := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hn)
        (show (n:ℝ) ≤ ((n+k:ℕ):ℝ) by norm_cast; omega)
      rw [← Nat.add_assoc, Nat.cast_add (n+k) 1,Nat.cast_one,step]
      have hk := h (n+k) (by omega)
      push_cast at *
      linarith
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp (bd n)).1 pos.le
  have up := mul_le_mul_of_nonneg_left (abs_le.mp (bd (n+n))).2 pos.le
  have res := lower n
  push_cast at res
  nlinarith [mul_lt_mul_of_pos_left hlog pos]

theorem one_for_all :
    ∃ f : ℕ → F, (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1 ∧ (∀ x, (f n x).im = 0) ∧
      (poly (band n) (a (f n)) 0).im = 0 ∧ Real.log n / 4 ≤ s (f n) n) ∧
      ∃ g : F, HasSum (fun n : ℕ => (1 / ((n:ℝ)+1)^2) • f (n+1)) g ∧
        ¬ ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → Real.log n / 4 - M ≤ s g n := by
  obtain ⟨f,hf⟩ := Family.real_family
  refine ⟨f,hf,∑' n : ℕ, (1 / ((n:ℝ)+1)^2) • f (n+1),?_,impossible _⟩
  apply Summable.hasSum
  apply Summable.of_norm_bounded (g := fun n : ℕ => 1 / (↑(n+1:ℕ) : ℝ)^2)
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (hf (n+1) (by omega)).1

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.All
