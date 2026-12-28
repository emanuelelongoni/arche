import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Unique

open Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

private lemma member_of_dvd {m x a : ℕ} (hm : m = 1 ∨ m = 2)
    (hx : member m x) (had : a ∣ x) : member m a := by
  refine ⟨Nat.pos_of_dvd_of_pos had hx.1, ?_⟩
  rcases hm with rfl | rfl
  · omega
  · obtain ⟨b, rfl⟩ := had
    exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hx.2)).1

private lemma atom_prime {m x : ℕ} (hm : m = 1 ∨ m = 2) (hx : atom m x) : x.Prime := by
  by_contra hp
  obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := Nat.exists_dvd_of_not_prime2 hx.2.1 hp
  have hb : 1 < b := by
    by_contra! h
    exact hab.not_ge (mul_le_of_le_one_right (Nat.zero_le a) h)
  exact hx.2.2 ⟨a, b, member_of_dvd hm hx.1 (dvd_mul_right a b),
    member_of_dvd hm hx.1 (dvd_mul_left b a), ha, hb, rfl⟩

theorem certificate : ∀ m : ℕ, m = 1 ∨ m = 2 → ∀ x, member m x → ∃! l, productOf m x l := by
  intro m hm x hx
  refine ⟨↑x.primeFactorsList, ⟨?_, ?_⟩, ?_⟩
  · rw [Multiset.prod_coe, Nat.prod_primeFactorsList hx.1.ne']
  · intro p hp
    have h := Multiset.mem_coe.mp hp
    have hprime := Nat.prime_of_mem_primeFactorsList h
    refine ⟨member_of_dvd hm hx (Nat.dvd_of_mem_primeFactorsList h), hprime.one_lt, ?_⟩
    rintro ⟨a, b, -, -, ha, hb, e⟩
    exact Nat.not_prime_of_mul_eq e ha.ne' hb.ne' hprime
  · intro l
    induction l using Quotient.inductionOn with
    | _ L =>
      change productOf m x (↑L) → (↑L : Multiset ℕ) = ↑x.primeFactorsList
      intro h
      apply Multiset.coe_eq_coe.mpr
      exact Nat.primeFactorsList_unique (by simpa using h.1)
        fun p hp => atom_prime hm (h.2 p (Multiset.mem_coe.mpr hp))

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Unique
