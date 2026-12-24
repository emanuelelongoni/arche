import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.Graphs.Prufer

open SimpleGraph Finset Filter Topology
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.Leaves
open Arche.Lessons.Graphs.Prufer

variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}

/-- x.comb.graphs.leaves.solution, step 1. Omit the prescribed letter. -/
theorem count (hc : Fintype.card V = n + 2) (x : V) :
    Nat.card {T : Trees V // T.val.degree x = 1} = (n+1)^n := by
  obtain ⟨e,he⟩ := code hc
  let d : {T : Trees V // T.val.degree x = 1} ≃ (Fin n → Rest x) :=
    { toFun := fun T i => ⟨e T.val i, (leaf (he T.val) x).mp T.property i⟩
      invFun := fun w => ⟨e.symm (fun i => (w i).val), by
        rw [leaf (he _) x, Equiv.apply_symm_apply]
        exact fun i => (w i).property⟩
      left_inv := fun T => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun w => funext fun i => Subtype.ext
        (congrFun (e.apply_symm_apply (fun j => (w j).val)) i) }
  rw [Nat.card_congr d, Nat.card_eq_fintype_card, Fintype.card_fun, size, hc, Fintype.card_fin]
  rfl

/-- x.comb.graphs.leaves.solution, step 2. Average over trees and vertices. -/
theorem average (hc : Fintype.card V = n + 2) :
    (∑ T : Trees V, (∑ x : V, if T.val.degree x = 1 then (1:ℝ) else 0)) /
      (Fintype.card V * (Nat.card (Trees V) : ℝ)) = (1 - 1 / (n+2:ℝ))^n := by
  have hx (x : V) : (∑ T : Trees V, if T.val.degree x = 1 then (1:ℝ) else 0) =
      (n+1:ℝ)^n := by
    have h := count hc x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [← sum_filter, sum_const, nsmul_eq_mul,h]
    push_cast
    ring
  rw [sum_comm]
  simp_rw [hx]
  rw [sum_const,card_univ,hc,cayley hc,nsmul_eq_mul]
  push_cast
  rw [show (1 - 1 / (n+2:ℝ)) = (n+1)/(n+2) by field_simp; ring, div_pow]
  field_simp

/-- x.comb.graphs.leaves.solution. Remove the two extra factors from the exponential limit. -/
theorem limit : Tendsto (fun m : ℕ => (1 - 1 / (m:ℝ))^(m-2)) atTop
    (𝓝 (1 / Real.exp 1)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-1)
  have b : Tendsto (fun m : ℕ => 1 - 1 / (m:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have t := h.div (b.pow 2) (by norm_num)
  simp only [Real.exp_neg, one_pow, div_one, one_div, neg_div, ← sub_eq_add_neg] at t ⊢
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hn : (1:ℝ) - (m:ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hm'))
  rw [pow_sub₀ _ hn hm, div_eq_mul_inv]
  rfl

/-- x.comb.graphs.leaves.solution. The count, mean proportion and limit together. -/
theorem solution (hc : Fintype.card V = n + 2) (x : V) :
    Nat.card {T : Trees V // T.val.degree x = 1} = (n+1)^n ∧
    (∑ T : Trees V, (∑ y : V, if T.val.degree y = 1 then (1:ℝ) else 0)) /
      (Fintype.card V * (Nat.card (Trees V) : ℝ)) = (1 - 1 / (n+2:ℝ))^n ∧
    Tendsto (fun m : ℕ => (1 - 1 / (m:ℝ))^(m-2)) atTop (𝓝 (1 / Real.exp 1)) :=
  ⟨count hc x,average hc,limit⟩

end Arche.Lessons.Graphs.Leaves
