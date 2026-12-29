import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Nodes
open Polynomial Polynomial.Chebyshev Set

def point (m L : ℝ) (k i : ℕ) : ℝ := (L+m-(L-m)*node k i)/2

def val (m L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (T ℝ k).eval ((L+m-2*t)/(L-m)) / (T ℝ k).eval ((L+m)/(L-m))

theorem nodes {m L : ℝ} {k : ℕ} (hm : 0 < m) (hl : m < L) (hk : 1 ≤ k) :
    val m L k 0 = 1 ∧ ∃ M : ℝ, 0 < M ∧ IsGreatest ((fun t => |val m L k t|) '' Icc m L) M ∧
    (∀ i ≤ k, point m L k i ∈ Icc m L) ∧ (∀ i < k, point m L k i < point m L k (i+1)) ∧
    (∀ i ≤ k, val m L k (point m L k i) = (-1:ℝ)^i * M) := by
  have gap := sub_pos.mpr hl
  let D := (T ℝ k).eval ((L+m)/(L-m))
  have hd : 0 < D := lt_trans zero_lt_one
    (one_lt_eval_T_real (by exact_mod_cast (show k ≠ 0 by omega))
      ((lt_div_iff₀ gap).mpr (by linarith)))
  have inside (i : ℕ) (_hi : i ≤ k) : point m L k i ∈ Icc m L := by
    have h : node k i ∈ Icc (-1) 1 := node_mem_Icc
    unfold point
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h.2 gap.le],
      by linarith [mul_le_mul_of_nonneg_left h.1 gap.le]⟩
  have alt (i : ℕ) (hi : i ≤ k) : val m L k (point m L k i) = (-1:ℝ)^i * D⁻¹ := by
    have e : (L+m-2*point m L k i)/(L-m) = node k i := by
      rw [div_eq_iff gap.ne']
      unfold point
      ring
    rw [val,e,eval_T_real_node (Finset.mem_Iic.mpr hi),div_eq_mul_inv]
  refine ⟨?_, D⁻¹, inv_pos.mpr hd, ?_, inside, ?_, alt⟩
  · rw [val,mul_zero,sub_zero,div_self hd.ne']
  · constructor
    · exact ⟨_,inside 0 (Nat.zero_le _),by
        simp only [alt 0 (Nat.zero_le _),pow_zero,one_mul,abs_of_pos (inv_pos.mpr hd)]⟩
    · rintro _ ⟨t,ht,rfl⟩
      have h : |(L+m-2*t)/(L-m)| ≤ 1 := by
        rw [abs_le,le_div_iff₀ gap,div_le_iff₀ gap]
        constructor <;> linarith [ht.1,ht.2]
      change |(T ℝ k).eval ((L+m-2*t)/(L-m)) / D| ≤ D⁻¹
      rw [abs_div,abs_of_pos hd,← one_div D]
      exact div_le_div_of_nonneg_right (abs_eval_T_real_le_one _ h) hd.le
  · intro i hi
    unfold point
    linarith [mul_lt_mul_of_pos_left (node_lt (show i+1 ≤ k from hi) (Nat.lt_succ_self i)) gap]

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Nodes
