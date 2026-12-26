import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Unique

open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices Forms

theorem certificate {G : Type*} [Group G] {n : ℕ} {a b : G}
    (hn : 1 ≤ n) (h : IsDicyclic n a b) :
    (zpowers a).index = 2 ∧ (zpowers a).Normal ∧ b ∉ zpowers a ∧
    (↑(zpowers a ⊓ zpowers b : Subgroup G) : Set G) = {1,b^2} ∧
    Nat.card (zpowers a ⊓ zpowers b : Subgroup G) = 2 ∧ a^n = b^2 ∧
    Function.Bijective (words n a b) ∧
    (∀ i k : ℤ, ∀ j l : Fin 2, (a^i * b^j.val) * (a^k * b^l.val) =
      a^(i + (-1:ℤ)^j.val * k) * b^(j.val+l.val)) ∧
    (∀ i k : ℤ, a^i*b*(a^k*b) = a^(i-k+n)) ∧
    (∀ (F : Type*) [Group F] (x y : F), IsDicyclic n x y →
      ∃ e : G ≃* F, ∀ i j : ℤ, e (a^i * b^j) = x^i * y^j) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h.card]; omega)
  obtain ⟨idx,out⟩ := half hn h
  have eq : (↑(zpowers a ⊓ zpowers b : Subgroup G) : Set G) = {1,b^2} := by
    ext g
    constructor
    · rintro ⟨ha,hb⟩
      change g ∈ zpowers b at hb
      change g ∈ zpowers a at ha
      rw [mem_zpowers_iff_mem_range_orderOf,h.order_b,Finset.mem_image] at hb
      obtain ⟨i,hi,rfl⟩ := hb
      rw [Finset.mem_range] at hi
      interval_cases i
      · simp
      · exact (out (by simpa using ha)).elim
      · simp
      · rw [pow_succ] at ha
        exact (out ((mul_mem_cancel_left (sq_mem_of_index_two idx b)).mp ha)).elim
    · rintro (rfl | hg)
      · exact one_mem _
      rw [Set.mem_singleton_iff] at hg
      exact hg.symm ▸ (show b^2 ∈ zpowers a ⊓ zpowers b from
        ⟨sq_mem_of_index_two idx b,npow_mem_zpowers _ _⟩)
  refine ⟨idx,normal_of_index_eq_two idx,out,eq,?_,(h.square hn).symm,forms hn h,?_,
    product hn h,?_⟩
  · have ne : (1:G) ≠ b^2 := fun t => by
      have u := orderOf_dvd_of_pow_eq_one t.symm
      rw [h.order_b] at u
      omega
    change (↑(zpowers a ⊓ zpowers b : Subgroup G) : Set G).ncard = 2
    rw [eq, Set.ncard_pair ne]
  · intro i k j l
    fin_cases j
    · simp [zpow_add, mul_assoc]
    · have r := mul_inv_eq_iff_eq_mul.mp
        (Arche.Lessons.Next.N11Portraits.ReversedHalf.conj_power h.invert k)
      simp only [pow_one, neg_one_mul, pow_add, zpow_add]
      rw [← mul_assoc, mul_assoc (a^i), r]
      simp only [mul_assoc]
  · intro F _ x y u
    obtain ⟨e,ea,eb⟩ := matchPairs hn h u
    exact ⟨e,fun i j => by rw [map_mul,map_zpow,map_zpow,ea,eb]⟩

end Arche.Lessons.Astra.ZooDicyclicGroups1.Unique
