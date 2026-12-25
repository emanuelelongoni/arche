import Arche.Lessons.CertFour.AbFinite.Shared
import Arche.Lessons.CertFour.AbFinite.MaximalOrder
import Arche.Lessons.CertFour.AbFinite.LcmOrder

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.Exponent

open Shared Monoid

universe u

/-- Two commuting elements of finite orders give one of order the least common multiple. -/
theorem lcm_order {G : Type u} [CommGroup G] (a b : G) (ha : IsOfFinOrder a)
    (hb : IsOfFinOrder b) : ∃ c : G, orderOf c = Nat.lcm (orderOf a) (orderOf b) :=
  ⟨_, (LcmOrder.element_of_lcm_order a b (Commute.all a b) ha hb).2.2.2.2⟩

/-- grp.abelian.exponent.proof-assemble-from-lcm. -/
theorem by_assembling (G : Type u) [CommGroup G] :
    (Finite G → ExponentExists G) ∧
    (ExponentExists G → ∃ m, IsLargestOrder G m ∧ (∀ g : G, orderOf g ∣ m) ∧ m = exponent G ∧
      ∃ g : G, orderOf g = exponent G) := by
  refine ⟨fun _ => MaximalOrder.statement_three.1, fun h => ?_⟩
  obtain ⟨fin, hE⟩ := (MaximalOrder.statement_one h).2
  have finite := (MaximalOrder.bounded_of_exponent h).1
  -- absorb the orders one at a time
  have step (s : Finset ℕ) (hs : ∀ d ∈ s, ∃ g : G, orderOf g = d) :
      ∃ c : G, orderOf c = s.lcm id := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert d s _ ih =>
      obtain ⟨c, hc⟩ := ih fun e he => hs e (Finset.mem_insert_of_mem he)
      obtain ⟨b, hb⟩ := hs d (Finset.mem_insert_self d s)
      obtain ⟨x, hx⟩ := lcm_order b c (finite b) (finite c)
      exact ⟨x, by rw [hx, hb, hc, Finset.lcm_insert]; rfl⟩
  obtain ⟨c, hc⟩ := step fin.toFinset fun d hd => by simpa using hd
  rw [← hE] at hc
  obtain ⟨m, hm⟩ := (MaximalOrder.statement_two (G := G)).1.out 1 3 |>.mp h
  have four := MaximalOrder.statement_four h hm
  have ex : ∃ g : G, orderOf g = exponent G := ⟨c, hc⟩
  exact ⟨m, hm, (four.out 3 2).mp ex, (four.out 3 1).mp ex, ex⟩

/-- grp.abelian.exponent.proof-larger-element. -/
theorem by_larger_element (G : Type u) [CommGroup G] :
    (Finite G → ExponentExists G) ∧
    (ExponentExists G → ∃ m, IsLargestOrder G m ∧ (∀ g : G, orderOf g ∣ m) ∧ m = exponent G ∧
      ∃ g : G, orderOf g = exponent G) := by
  refine ⟨fun _ => MaximalOrder.statement_three.1, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (MaximalOrder.statement_two (G := G)).1.out 1 3 |>.mp h
  obtain ⟨a, ha⟩ := hm.2.1
  have mpos : 0 < m := ha ▸ (hm.1 a).orderOf_pos
  have all : ∀ b : G, orderOf b ∣ m := by
    intro b
    by_contra hb
    have npos : 0 < orderOf b := (hm.1 b).orderOf_pos
    -- a prime that occurs in `|b|` to a higher power than in `m`
    obtain ⟨p, hp⟩ : ∃ p, m.factorization p < (orderOf b).factorization p := by
      by_contra none
      push Not at none
      exact hb ((Nat.factorization_le_iff_dvd npos.ne' mpos.ne').mp none)
    have prime : p.Prime := by
      by_contra np
      have := Nat.factorization_eq_zero_of_not_prime (orderOf b) np
      omega
    set j := m.factorization p with hj
    set i := (orderOf b).factorization p with hi
    obtain ⟨u, hu⟩ : p ^ j ∣ m := Nat.ordProj_dvd m p
    obtain ⟨v, hv⟩ : p ^ i ∣ orderOf b := Nat.ordProj_dvd (orderOf b) p
    have ppos : 0 < p ^ j := pow_pos prime.pos j
    have upos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; omega
    have vpos : 0 < v := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv; omega
    have pu : ¬ p ∣ u := by
      have := Nat.not_dvd_ordCompl prime mpos.ne'
      rwa [← hj, hu, Nat.mul_div_cancel_left _ ppos] at this
    -- `a ^ p^j` has order `u`, and `b ^ v` has order `p ^ i`
    have oa : orderOf (a ^ p ^ j) = u := by
      rw [orderOf_pow_of_dvd ppos.ne' (by rw [ha, hu]; exact Dvd.intro _ rfl), ha, hu,
        Nat.mul_div_cancel_left _ ppos]
    have ob : orderOf (b ^ v) = p ^ i := by
      rw [orderOf_pow_of_dvd vpos.ne' (by rw [hv]; exact Dvd.intro_left _ rfl), hv,
        Nat.mul_div_cancel _ vpos]
    have cop : Nat.Coprime u (p ^ i) :=
      (((Nat.Prime.coprime_iff_not_dvd prime).mpr pu).pow_left i).symm
    have larger : orderOf (a ^ p ^ j * b ^ v) = u * p ^ i := by
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; exact cop),
        oa, ob]
    have beat : m < u * p ^ i := by
      rw [hu, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right prime.one_lt hp) upos
    exact absurd (hm.2.2 ⟨_, larger⟩) (not_le.mpr beat)
  have four := MaximalOrder.statement_four h hm
  exact ⟨m, hm, all, (four.out 2 1).mp all, (four.out 2 3).mp all⟩

end Arche.Lessons.CertFour.AbFinite.Exponent
