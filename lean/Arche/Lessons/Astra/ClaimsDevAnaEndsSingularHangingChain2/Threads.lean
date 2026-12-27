import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Threads
open Real
-- The rounded numbers are data. Even the weaker bound 1/μ₄ < 0.03
-- suffices for the exact comparison with 1/0.0948.
theorem certificate :
    (∀ μ : ℕ → ℝ, StrictMono μ → (∀ n, 0 < μ n) →
      HasSum (fun n => 1 / μ n) 1 →
      |1 / μ 0 - 0.6917| ≤ 0.00005 → |1 / μ 1 - 0.1313| ≤ 0.00005 →
      |1 / μ 2 - 0.0534| ≤ 0.00005 → |1 / μ 3 - 0.0288| ≤ 0.00005 →
      let R := 1 - (1/μ 0 + 1/μ 1 + 1/μ 2 + 1/μ 3)
      |R - 0.0948| ≤ 0.0002 ∧ 1 / μ 4 < R ∧
      1/0.0948 < μ 4 ∧ 10.5 < μ 4) ∧
    (∀ R M : ℝ, 0 < R → 0 < M → ∃ w : ℕ → ℝ, HasSum w R ∧ StrictAnti w ∧
      (∀ n, 0 < w n) ∧ M < 1 / w 0) := by
  constructor
  · intro μ mono hp sum a b c d R
    have lo := (one_div_lt_one_div (hp 4) (hp 3)).mpr (mono (by decide : 3 < 4))
    have small : 1/μ 4 < 0.0948 := by linarith [(abs_le.mp d).2]
    have big := (one_div_lt (hp 4) (show (0:ℝ) < 0.0948 by norm_num)).mp small
    refine ⟨?_,?_,big,by linarith⟩
    · unfold R
      rw [abs_le] at *
      constructor <;> linarith
    · have s := sum.summable.sum_le_tsum (Finset.range 6) (fun n _ => one_div_nonneg.mpr (hp n).le)
      rw [sum.tsum_eq] at s
      norm_num [Finset.sum_range_succ] at s
      unfold R
      simp only [one_div]
      linarith [inv_pos.mpr (hp 5)]
  intro R M hR hM
  let q := R*M/(1+R*M)
  have hq : 0 < q := by unfold q; positivity
  have q1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h : 0 < R*(1-q) := mul_pos hR (sub_pos.mpr q1)
  refine ⟨fun n => R*(1-q)*q^n,?_,?_,fun n => by positivity,?_⟩
  · convert (hasSum_geometric_of_lt_one hq.le q1).mul_left (R*(1-q)) using 1
    field_simp
  · apply strictAnti_nat_of_succ_lt
    intro i
    exact mul_lt_mul_of_pos_left (by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) q1) h
  · simp only [pow_zero,mul_one]
    rw [lt_div_iff₀ h]
    unfold q
    field_simp
    linarith
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Threads
