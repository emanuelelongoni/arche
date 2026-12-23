import Mathlib
import Arche.Lessons.Inequalities.Weyl

noncomputable section
namespace Arche.Lessons.Inequalities.RankOne
open Matrix Weyl
open scoped ComplexOrder
variable {n : ℕ} {A : M n}

lemma spectrum (v : Fin n → ℂ) (k : Fin n) :
    (data (posSemidef_vecMulVec_self_star v).isHermitian).l k =
      if k.val = 0 then ∑ i, ‖v i‖ ^ 2 else 0 := by
  let h := posSemidef_vecMulVec_self_star v
  have := k.isLt
  let z : Fin n := ⟨0,by omega⟩
  have zeroTail (s : Fin n) (hs : s.val ≠ 0) : (data h.isHermitian).l s = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (show 0 ≤ (data h.isHermitian).l s from
      h.eigenvalues_nonneg _) (Ne.symm hn)
    have hz := hp.trans_le ((data h.isHermitian).sorted (show z ≤ s by exact Nat.zero_le _))
    have hr := rank_vecMulVec_le v (star v)
    rw [h.isHermitian.rank_eq_card_non_zero_eigs] at hr
    have := Fintype.card_le_one_iff_subsingleton.mp hr
    have he := Subsingleton.elim
      (⟨idx n z,hz.ne'⟩ : {k // h.isHermitian.eigenvalues k ≠ 0}) ⟨idx n s,hn⟩
    have := (idx n).injective (congrArg Subtype.val he)
    exact absurd this (by intro e; have := congrArg Fin.val e; simp [z] at this; omega)
  split
  · next hk =>
    have tr := h.isHermitian.trace_eq_sum_eigenvalues
    change _ = ∑ i, (h.isHermitian.eigenvalues i : ℂ) at tr
    rw [← Equiv.sum_comp (idx n) (fun i => (h.isHermitian.eigenvalues i : ℂ))] at tr
    change _ = ∑ i, ((data h.isHermitian).l i : ℂ) at tr
    rw [Finset.sum_eq_single k] at tr
    · apply Complex.ofReal_injective
      rw [← tr,trace_vecMulVec,dotProduct,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Complex.mul_conj,Complex.sq_norm]
    · intro i _ ne
      rw [zeroTail i (by omega),Complex.ofReal_zero]
    · simp
  · next hk => exact zeroTail k hk

/-- x.lin.inequalities.rank-one.solution. Weyl (c), then (a) at the second eigenvalue. -/
theorem interlace (ha : A.IsHermitian) (v : Fin n → ℂ) :
    let h := posSemidef_vecMulVec_self_star v
    (∀ k, (data ha).l k ≤ (data (ha.add h.isHermitian)).l k) ∧
    ∀ i j : Fin n, j.val = i.val + 1 →
      (data (ha.add h.isHermitian)).l j ≤ (data ha).l i := by
  let h := posSemidef_vecMulVec_self_star v
  have w := weyl ha h.isHermitian
  refine ⟨fun k => (w.2.2 k).2.2.1 h,?_⟩
  intro i j hj
  let s : Fin n := ⟨1,by omega⟩
  have second : (data h.isHermitian).l s = 0 := by
    simpa [s] using spectrum v s
  simpa only [second,add_zero] using w.1 i s j hj
end Arche.Lessons.Inequalities.RankOne
