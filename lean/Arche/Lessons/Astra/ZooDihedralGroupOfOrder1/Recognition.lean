import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition
open Subgroup DihedralGroup Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal
variable {G : Type*} [Group G] {a b : G}

lemma split [Finite G] (hb : b ∉ zpowers a) (hs : b^2 = 1) :
    orderOf b = 2 ∧ Disjoint (zpowers a) (zpowers b) := by
  classical
  have o : orderOf b = 2 := orderOf_eq_prime hs (fun e => hb (e ▸ one_mem _))
  refine ⟨o,Subgroup.disjoint_def.mpr ?_⟩
  intro x hx hy
  rw [mem_zpowers_iff_mem_range_orderOf,o,Finset.mem_image] at hy
  obtain ⟨i,hi,rfl⟩ := hy
  rw [Finset.mem_range] at hi
  interval_cases i
  · simp
  · exact (hb (by simpa using hx)).elim

theorem certificate (hg : Nat.card G = 8) (ha : orderOf a = 4)
    (hb : b ∉ zpowers a) (hs : b^2 = 1)
    (alt : b*a*b⁻¹ = a⁻¹ ∨ ¬ ∀ x y : G, x*y = y*x) :
    ∃ e : DihedralGroup 4 ≃* G, ∀ i j : ℤ, e (r 1 ^ i * sr 0 ^ j) = a^i * b^j := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨ob,hd⟩ := split hb hs
  have hi : b*a*b⁻¹ = a⁻¹ := by
    rcases alt with h|h
    · exact h
    have ix := (zpowers a).index_mul_card
    rw [Nat.card_zpowers,ha,hg] at ix
    have norm := normal_of_index_eq_two (show (zpowers a).index = 2 by omega)
    have hx := norm.conj_mem _ (mem_zpowers a) b
    rw [mem_zpowers_iff_mem_range_orderOf,ha,Finset.mem_image] at hx
    obtain ⟨i,hi,he⟩ := hx
    rw [Finset.mem_range] at hi
    have oo : orderOf (a^i) = 4 := by
      rw [he,← MulAut.conj_apply, MulEquiv.orderOf_eq,ha]
    rw [orderOf_pow,ha] at oo
    interval_cases i
    · contradiction
    · rw [pow_one] at he
      have c : Commute b a := mul_inv_eq_iff_eq_mul.mp he.symm
      have sur := (normal_form (by decide : 0 < 4) (by decide : 0 < 2) hg ha ob hd).2
      exfalso
      apply h
      intro x y
      obtain ⟨⟨j,k⟩,rfl⟩ := sur x
      obtain ⟨⟨l,m⟩,rfl⟩ := sur y
      exact ((Commute.mul_right ((Commute.refl a).pow_pow j.val l.val)
        (c.symm.pow_pow j.val m.val)).mul_left
        ((c.pow_pow k.val l.val).mul_right ((Commute.refl b).pow_pow k.val m.val))).eq
    · contradiction
    · rw [← he,eq_inv_iff_mul_eq_one,← pow_succ,show 3+1=4 by rfl,← ha,pow_orderOf_eq_one]
  have ds : (sr 0 : DihedralGroup 4) ∉ zpowers (r 1) := by
    rintro ⟨i,h⟩
    simp only [r_one_zpow] at h
    contradiction
  exact iso (m := 4) (n := 2) (t := -1) (t' := -1) (by decide) (by decide) nat_card orderOf_r_one
    (orderOf_sr 0) (split ds (by decide)).2 (by rw [zpow_neg_one]; decide)
    hg ha ob hd (by rw [zpow_neg_one,hi]) (Int.ModEq.refl _)

theorem recognise (hg : Nat.card G = 8) (ha : orderOf a = 4)
    (hb : b ∉ zpowers a) (hs : b^2 = 1) (hinv : b*a*b⁻¹ = a⁻¹) :
    ∃ e : DihedralGroup 4 ≃* G, e (r 1) = a ∧ e (sr 0) = b := by
  obtain ⟨e,h⟩ := certificate hg ha hb hs (.inl hinv)
  exact ⟨e,by simpa using h 1 0,by simpa using h 0 1⟩

end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Recognition

