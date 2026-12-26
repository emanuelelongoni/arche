import Arche.Lessons.Catalogue.Sylow.OrderPQAffine

namespace Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Cosets
open Arche.Lessons.Catalogue.Sylow OrderPQAffine

variable {p q : ℕ} {G H : Type*} [Group G] [Group H]

/-- Every moved element of the prime-order subgroup generates it.
The coset labelling, action, and image computation are group_affine. -/
theorem model (hp : p.Prime) (hq : q.Prime) (lt : p < q) [NeZero p] [Fact q.Prime]
    (hg : Nat.card G = p*q) (A : Subgroup G) (hc : Nat.card A = q)
    (b : G) (hb : orderOf b = p) (moves : ∃ a ∈ A, b*a*b⁻¹ ≠ a) :
    Nonempty (G ≃* Aff p q) := by
  obtain ⟨a, ha, moved⟩ := moves
  have oa : orderOf a = q := by
    have d := A.orderOf_dvd_natCard ha
    rw [hc] at d
    rcases (Nat.dvd_prime hq).mp d with h | h
    · rw [orderOf_eq_one_iff] at h
      exact False.elim (moved (by simp [h]))
    exact h
  obtain ⟨⟨s, ⟨⟨lo, hi⟩, rel⟩, _⟩, laws⟩ := OrderPQ.relation hp hq lt hg oa hb
  have nonab : ¬ ∀ x y : G, x*y = y*x := by
    intro h
    exact moved (by rw [h b a, mul_inv_cancel_right])
  have os : orderOf ((s : ℤ) : ZMod q) = p := by
    rw [Int.cast_natCast]
    exact (laws s lo hi rel).2.2.2.1.mp nonab
  have nz : ((s : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have u := pow_orderOf_eq_one ((s : ℤ) : ZMod q)
    rw [os, h, zero_pow hp.ne_zero] at u
    exact zero_ne_one u
  obtain ⟨e, _, _⟩ := group_affine hp hq lt hg oa hb
    (show b*a*b⁻¹ = a^(s : ℤ) by rwa [zpow_natCast]) os nz
  exact ⟨e⟩

theorem certificate (hp : p.Prime) (hq : q.Prime) (lt : p < q) (_hd : p ∣ q-1)
    (hg : Nat.card G = p*q) (hh : Nat.card H = p*q)
    (A : Subgroup G) (_na : A.Normal) [IsCyclic A] (hc : Nat.card A = q)
    (D : Subgroup H) (_nd : D.Normal) [IsCyclic D] (hd : Nat.card D = q)
    (b : G) (hb : orderOf b = p) (moves : ∃ a ∈ A, b*a*b⁻¹ ≠ a)
    (c : H) (hco : orderOf c = p) (moves' : ∃ x ∈ D, c*x*c⁻¹ ≠ x) :
    Nonempty (G ≃* H) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨e⟩ := model hp hq lt hg A hc b hb moves
  obtain ⟨f⟩ := model hp hq lt hh D hd c hco moves'
  exact ⟨e.trans f.symm⟩

end Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Cosets
