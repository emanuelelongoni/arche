import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesBlocksOverTheEdge1.Blocks
open Finset Filter Topology
noncomputable section

def term (s : ℝ) (n : ℕ) := 1 / (n:ℝ)^s
def q (s : ℝ) := (2:ℝ)^(1-s)
def block (s : ℝ) (k : ℕ) := ∑ n ∈ Ico (2^k) (2^(k+1)), term s n

lemma endpoints (s : ℝ) (k : ℕ) :
    (2:ℝ)^k * term s (2^k) = q s ^ k ∧
    (2:ℝ)^k * term s (2^(k+1)) = (2:ℝ)^(-s) * q s ^ k := by
  have aux (m : ℕ) : term s (2^m) = ((2:ℝ)^(-s))^m := by
    unfold term
    push_cast
    rw [one_div, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (m:ℝ), Real.rpow_mul_natCast (by norm_num)]
  have he : q s = 2 * (2:ℝ)^(-s) := by
    rw [q, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [aux, aux, he, mul_pow, pow_succ ((2:ℝ)^(-s))]
  exact ⟨rfl, by ring⟩

lemma bounds (s : ℝ) (hs : 0 < s) (k : ℕ) :
    (2:ℝ)^(-s) * q s ^ k ≤ block s k ∧ block s k ≤ q s ^ k := by
  have mono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : term s j ≤ term s i :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hs.le)
  have size (a : ℝ) : (∑ _n ∈ Ico (2^k) (2^(k+1) : ℕ), a) = (2:ℝ)^k * a := by
    rw [sum_const, Nat.card_Ico, pow_succ, show 2^k * 2 - 2^k = (2:ℕ)^k by omega,
      nsmul_eq_mul]
    push_cast
    rfl
  obtain ⟨a,b⟩ := endpoints s k
  rw [← b, ← a, ← size, ← size]
  constructor
  · exact sum_le_sum fun n hn => mono (lt_of_lt_of_le (by positivity)
      (mem_Ico.mp hn).1) (mem_Ico.mp hn).2.le
  · exact sum_le_sum fun n hn => mono (by positivity) (mem_Ico.mp hn).1

theorem certificate (s : ℝ) (hs : 0 < s) :
    (∀ k : ℕ, (2:ℝ)^(-s) * q s ^ k ≤ block s k ∧ block s k ≤ q s ^ k) ∧
    (1 < s → Summable (term s) ∧ ∑' n, term s n ≤ 1 / (1 - q s)) := by
  refine ⟨bounds s hs, fun h => ?_⟩
  have sm : Summable (term s) := Real.summable_one_div_nat_rpow.mpr h
  have hq : q s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have g := hasSum_geometric_of_lt_one (show 0 ≤ q s by unfold q; positivity) hq
  refine ⟨sm, ?_⟩
  rw [one_div]
  apply le_of_tendsto_of_tendsto' (sm.hasSum.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))) g.tendsto_sum_nat
  intro k
  change (∑ i ∈ range (2^k), term s i) ≤ ∑ j ∈ range k, q s ^ j
  induction k with
  | zero => simp [term, Real.zero_rpow hs.ne']
  | succ k ih =>
    have hk : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    rw [← sum_range_add_sum_Ico _ hk, sum_range_succ]
    exact add_le_add ih (bounds s hs k).2

end
end Arche.Lessons.Astra.ClaimsDevAnaSeriesBlocksOverTheEdge1.Blocks
