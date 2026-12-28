import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Count

open Polynomial Set

/-- Alternation forces one root in each of k disjoint open intervals.
The prescribed root at zero lies strictly to their left. -/
theorem too_many {k : ℕ} (F : ℝ[X]) (deg : F.natDegree ≤ k) (zero : F.eval 0 = 0)
    (x : ℕ → ℝ) (start : 0 < x 0) (inc : ∀ i < k, x i < x (i+1))
    (alt : ∀ i ≤ k, 0 < (-1:ℝ)^i * F.eval (x i)) : False := by
  classical
  have nz : F ≠ 0 := by
    intro e
    simpa [e] using alt 0 (Nat.zero_le k)
  have mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) : x i ≤ x j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (inc j hj).le
  have gap (i : Fin k) : ∃ y ∈ Ioo (x i) (x (i.val + 1)), F.eval y = 0 := by
    let f := fun t => (-1:ℝ)^i.val * F.eval t
    have hc : Continuous f := continuous_const.mul F.continuous
    have neg : f (x (i.val + 1)) < 0 := by
      have h := alt (i.val + 1) i.isLt
      rw [pow_succ, mul_neg_one, neg_mul] at h
      exact neg_pos.mp h
    obtain ⟨y, hy, he⟩ := intermediate_value_Ioo' (inc i i.isLt).le hc.continuousOn
      (show (0 : ℝ) ∈ Ioo (f (x (i.val + 1))) (f (x i)) from ⟨neg, alt i i.isLt.le⟩)
    exact ⟨y,hy,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose y hy he using gap
  have strict : StrictMono y := by
    intro i j ij
    exact (hy i).2.trans_le ((mono (show i.val + 1 ≤ j.val from ij) j.isLt.le).trans (hy j).1.le)
  let roots := Finset.univ.image y
  have outside : 0 ∉ roots := by
    intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact (start.trans_le (mono (Nat.zero_le i.val) i.isLt.le) |>.trans (hy i).1).ne e.symm
  have sub : insert 0 roots ⊆ F.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots nz, IsRoot.def]
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact zero
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact he i
  have bound := (Finset.card_le_card sub).trans
    (F.roots.toFinset_card_le.trans (F.card_roots'.trans deg))
  rw [Finset.card_insert_of_notMem outside, show roots.card = k by
    rw [show roots = Finset.univ.image y from rfl, Finset.card_image_of_injective _ strict.injective,
      Finset.card_univ, Fintype.card_fin]] at bound
  omega

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Count
