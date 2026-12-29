import Mathlib

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Layers

open Finset

def large (n b : ℕ) : Finset (Finset (Fin n)) := univ.filter (fun S => b ≤ S.card)

theorem mem_large {n b : ℕ} {S : Finset (Fin n)} : S ∈ large n b ↔ b ≤ S.card := by
  simp [large]

private theorem choose_increasing {n j c : ℕ} (hj : j ≤ c) (hc : c ≤ n / 2) :
    n.choose j ≤ n.choose c := by
  induction c generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ c ih =>
    by_cases h : j ≤ c
    · exact (ih h (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    · have : j = c + 1 := by omega
      subst j
      rfl

theorem large_card_bound {n b : ℕ} (hb : b ≤ n) (half : n - b ≤ n / 2) :
    (large n b).card ≤ (n + 1) * n.choose (n - b) := by
  let c := n - b
  let small : Finset (Finset (Fin n)) := univ.filter (fun S => S.card ≤ c)
  have hc : c ≤ n := by omega
  have complement : (large n b).card ≤ small.card := by
    refine card_le_card_of_injOn (fun S => Sᶜ) ?_ ?_
    · intro S h
      have hS := mem_large.mp h
      change Sᶜ ∈ small
      simp only [small, mem_filter, mem_univ, true_and, card_compl, Fintype.card_fin]
      omega
    · intro S _ T _ equal
      simpa using congrArg (fun U : Finset (Fin n) => Uᶜ) equal
  have layers : small.card = ∑ j ∈ range (c + 1), n.choose j := by
    rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (c + 1))]
    · apply sum_congr rfl
      intro j hj
      have jc : j ≤ c := by simpa using hj
      have count : (univ.powersetCard j : Finset (Finset (Fin n))).card = n.choose j := by
        simp [card_powersetCard]
      rw [← count]
      congr 1
      ext S
      simp only [small, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨And.right, fun hs => ⟨hs ▸ jc, hs⟩⟩
    · intro S hs
      simp_all [small]
  refine complement.trans ?_
  rw [layers]
  calc
    (∑ j ∈ range (c + 1), n.choose j) ≤ ∑ _j ∈ range (c + 1), n.choose c := by
      apply sum_le_sum
      intro j hj
      have jc : j ≤ c := by simpa using hj
      exact choose_increasing jc half
    _ ≤ (n + 1) * n.choose c := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hc)

private theorem choose_step {n j : ℕ} (hj : 5 * (j + 1) ≤ 2 * n) :
    (3 / 2 : ℝ) * n.choose j ≤ n.choose (j + 1) := by
  have k : j ≤ n := by omega
  have e := congrArg (fun v : ℕ => (v : ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub k] at e
  have h : (3 / 2 : ℝ) * ((j : ℝ) + 1) ≤ (n : ℝ) - j := by
    have hc : 5 * ((j : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j : ℝ) + 1)
  have m := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (n.choose j))
  nlinarith only [m, e]

theorem choose_growth {n a c : ℕ} (hca : c ≤ a) (ha : 5 * a ≤ 2 * n) :
    (n.choose c : ℝ) * (3 / 2 : ℝ) ^ (a - c) ≤ n.choose a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hca
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    have step := choose_step (n := n) (j := c + k) (by omega)
    simp only [Nat.add_sub_cancel_left] at prev ⊢
    rw [pow_succ, ← mul_assoc, mul_comm _ (3 / 2 : ℝ)]
    exact (mul_le_mul_of_nonneg_left prev (by norm_num)).trans step

theorem large_ratio {n a b : ℕ} (hb : b ≤ n) (hc : n - b ≤ a) (ha : 5 * a ≤ 2 * n) :
    ((large n b).card : ℝ) / n.choose a ≤ (n + 1 : ℝ) * (2 / 3 : ℝ) ^ (a - (n - b)) := by
  have an : a ≤ n := by omega
  have half : n - b ≤ n / 2 := by omega
  have l := large_card_bound hb half
  have growth := choose_growth hc ha
  have powPositive : 0 < (3 / 2 : ℝ) ^ (a - (n - b)) := by positivity
  have choosePositive : 0 < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos an
  have count : ((large n b).card : ℝ) ≤ (n + 1 : ℝ) * n.choose (n - b) := by exact_mod_cast l
  have inv : ((3 / 2 : ℝ) ^ (a - (n - b)))⁻¹ = (2 / 3 : ℝ) ^ (a - (n - b)) := by
    rw [← inv_pow]
    norm_num
  rw [← inv, ← div_eq_mul_inv]
  calc
    ((large n b).card : ℝ) / n.choose a ≤ (n + 1 : ℝ) * n.choose (n - b) / n.choose a :=
      div_le_div_of_nonneg_right count choosePositive.le
    _ ≤ (n + 1 : ℝ) / (3 / 2 : ℝ) ^ (a - (n - b)) := by
      have rhs : (n + 1 : ℝ) / (3 / 2 : ℝ) ^ (a - (n - b)) =
          (n + 1 : ℝ) * (1 / (3 / 2 : ℝ) ^ (a - (n - b))) := by ring
      rw [mul_div_assoc, rhs]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ choosePositive powPositive).2 (by simpa using growth)) (by positivity)

end Arche.Lessons.Astra.ProbEntropyChanceAndNets1.Layers
