import Mathlib

open Filter

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Layers

noncomputable section

def size (a : ℝ) (n : ℤ) := (2 : ℝ) ^ n * a
def mass (n : ℤ) := (2 : ℝ) ^ (-n)

private theorem fast_decay : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem divergent (a : ℝ) (ha : 0 < a) :
    ¬ Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * a) := by
  intro h
  have lower (n : ℕ) : a ≤ (2 : ℝ) ^ (n + 1) * a := by
    have pow : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  exact ha.not_ge (ge_of_tendsto' h.tendsto_atTop_zero lower)

theorem without_the_mass (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℤ => min (size a n) (mass n)) ∧
    (∑' n : ℕ, mass ((n : ℤ) + 1)) = 1 ∧
    ¬ Summable (fun n : ℕ => mass (-((n : ℤ) + 1))) ∧
    ¬ Summable (fun n : ℕ => size a ((n : ℤ) + 1)) := by
  have hEq (n : ℕ) : mass (n : ℤ) = (1 / 2 : ℝ) ^ n := by
    rw [mass, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hEq' (n : ℕ) : mass ((n : ℤ) + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by norm_num
    rw [e, hEq, pow_succ']
  have hm : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  have hsum : (∑' n : ℕ, mass ((n : ℤ) + 1)) = 1 := by
    simp_rw [hEq']
    rw [(hm.mul_left (1 / 2)).tsum_eq]
    norm_num
  have right : Summable (fun n : ℕ => min (size a (n : ℤ)) (mass (n : ℤ))) := by
    apply fast_decay.of_nonneg_of_le
    · intro n
      exact le_min (by unfold size; positivity) (by unfold mass; positivity)
    · intro n
      rw [← hEq]
      exact min_le_right _ _
  have left : Summable (fun n : ℕ => min (size a (-((n : ℤ) + 1))) (mass (-((n : ℤ) + 1)))) := by
    apply (fast_decay.mul_left ((1 / 2 : ℝ) * a)).of_nonneg_of_le
    · intro n
      exact le_min (by unfold size; positivity) (by unfold mass; positivity)
    · intro n
      refine (min_le_left _ _).trans_eq ?_
      change (2 : ℝ) ^ (-((n : ℤ) + 1)) * a = 1 / 2 * a * (1 / 2) ^ n
      rw [← mass, hEq']
      ring
  refine ⟨right.of_nat_of_neg_add_one left, hsum, ?_, ?_⟩
  · intro h
    apply divergent 1 (by norm_num)
    simpa [mass, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_succ] using h
  · intro h
    apply divergent a ha
    simpa [size, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_succ] using h

def layer (n : ℤ) : ℝ := min ((2 : ℝ) ^ n / 256) ((2 : ℝ) ^ (-n))

theorem highest_layer : layer 4 = 1 / 16 ∧ ∀ n : ℤ, n ≠ 4 → layer n < layer 4 := by
  have e : layer 4 = 1 / 16 := by norm_num [layer, zpow_neg]
  refine ⟨e, fun n hn => ?_⟩
  rw [e]
  rcases lt_or_gt_of_ne hn with h | h
  · have hm := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h
    refine (min_le_left _ _).trans_lt ?_
    change (2 : ℝ) ^ n / 256 < 1 / 16
    norm_num at hm
    linarith
  · have hm := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (neg_lt_neg h)
    refine (min_le_right _ _).trans_lt ?_
    change (2 : ℝ) ^ (-n) < 1 / 16
    norm_num [zpow_neg] at hm ⊢
    exact hm

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Layers
