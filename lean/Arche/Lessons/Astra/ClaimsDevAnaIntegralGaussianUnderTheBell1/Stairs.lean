import Arche.Lessons.Astra.ClaimsDevAnaIntegralGaussianUnderTheBell1.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegralGaussianUnderTheBell1.Stairs
open Set

noncomputable def S (p : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ p
noncomputable def A (p : ℝ) (n : ℕ) := ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-p)

lemma upper {p : ℝ} (h : 1 < p) {n : ℕ} (hn : 1 ≤ n) : A p n < 1 / (p - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nz : (0 : ℝ) ∉ uIcc (1 : ℝ) n := by rw [uIcc_of_le hn']; simp
  unfold A
  rw [integral_rpow (Or.inr ⟨by linarith, nz⟩), Real.one_rpow,
    show -p + 1 = -(p - 1) by ring, div_neg, ← neg_div, neg_sub]
  exact div_lt_div_of_pos_right (sub_lt_self _ (Real.rpow_pos_of_pos (by linarith) _)) (by linarith)

lemma lower {p : ℝ} (h : p ≤ 1) (M : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ M < A p n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  have hn' : 0 < (n : ℝ) := (Real.exp_pos M).trans hn
  have hn1 : 1 ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn')
  have le : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have nz : (0 : ℝ) ∉ uIcc (1 : ℝ) n := by rw [uIcc_of_le le]; simp
  refine ⟨n, hn1, ((Real.lt_log_iff_exp_lt hn').mpr hn).trans_le ?_⟩
  have log : (∫ x in (1 : ℝ)..(n : ℝ), x⁻¹) = Real.log n := by
    rw [integral_inv nz, div_one]
  rw [← log]
  apply intervalIntegral.integral_mono_on le
  · exact (continuousOn_id.inv₀ (fun _ hx => ne_of_mem_of_not_mem hx nz)).intervalIntegrable
  · exact (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_mem_of_not_mem hx nz))).intervalIntegrable
  intro x hx
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx.1 (by linarith)

theorem certificate (p : ℝ) (hp : 0 < p) :
    (∀ n : ℕ, 1 ≤ n → 0 < S p n - A p n ∧ S p n - A p n ≤ 1) ∧
    (1 < p → ∀ n : ℕ, 1 ≤ n → A p n < 1 / (p - 1) ∧ S p n < 1 + 1 / (p - 1)) ∧
    (p ≤ 1 → ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < A p n ∧ M < S p n) := by
  have diff : ∀ n : ℕ, 1 ≤ n → 0 < S p n - A p n ∧ S p n - A p n ≤ 1 := Bounds.diff p hp
  refine ⟨diff, fun h n hn => ⟨upper h hn, ?_⟩, ?_⟩
  · linarith [(diff n hn).2, upper h hn]
  · intro h M
    obtain ⟨n, hn, gt⟩ := lower h M
    exact ⟨n, hn, gt, gt.trans (sub_pos.mp (diff n hn).1)⟩

end Arche.Lessons.Astra.ClaimsDevAnaIntegralGaussianUnderTheBell1.Stairs
