import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime

open Subgroup

variable {G : Type*} [Group G]

private theorem cyclicQuotientByCentreByPowerProducts (cyclic : IsCyclic (G ⧸ center G)) :
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G) := by
  let := cyclic
  have comm := (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have whole : center G = ⊤ :=
    top_unique fun _ _ => mem_center_iff.mpr fun _ => comm _ _
  refine ⟨comm, whole, ?_⟩
  rw [whole]
  exact QuotientGroup.subsingleton_quotient_top

private theorem centreIndexNotPrimeByCyclicQuotient : ¬ Nat.Prime (center G).index := by
  intro prime
  let V := G ⧸ center G
  let : Fact (Nat.Prime (center G).index) := ⟨prime⟩
  have vCyclic : IsCyclic V := isCyclic_of_prime_card (p := (center G).index) rfl
  have trivial := (cyclicQuotientByCentreByPowerProducts vCyclic).2.2
  let : Subsingleton V := trivial
  exact prime.ne_one (Nat.card_of_subsingleton (1 : V))

private theorem noncommutativeCentreIndexAtLeastFourWhenFinite [(center G).FiniteIndex]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : 4 ≤ (center G).index := by
  have one : (center G).index ≠ 1 := by
    intro eq
    apply nonabelian
    intro a b
    exact mem_center_iff.mp ((index_eq_one.mp eq).symm ▸ mem_top b) a
  have two : (center G).index ≠ 2 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_two)
  have three : (center G).index ≠ 3 :=
    fun e => centreIndexNotPrimeByCyclicQuotient (e.symm ▸ Nat.prime_three)
  have pos := (center G).index_pos
  omega

private theorem centreIndexFourGivesKleinFour (four : (center G).index = 4) :
    IsKleinFour (G ⧸ center G) := by
  let V := G ⧸ center G
  have size : Nat.card V = 4 := four
  let : Finite V := Nat.finite_of_card_ne_zero (size.trans_ne (by decide))
  have nontrivial : ∃ q : V, q ≠ 1 := by
    by_contra! h
    let : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    have one := Nat.card_of_subsingleton (1 : V)
    omega
  have sq (x : V) (ne : x ≠ 1) : orderOf x = 2 := by
    have orderDvd : orderOf x ∣ 4 := size ▸ _root_.orderOf_dvd_natCard x
    have h := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2^2 from orderDvd)
    obtain ⟨i, hi, e⟩ := h
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact (ne (orderOf_eq_one_iff.mp (by simpa using e))).elim
    · simpa using e
    · have cyclic : IsCyclic V := isCyclic_of_orderOf_eq_card x (e.trans size.symm)
      have := (cyclicQuotientByCentreByPowerProducts cyclic).2.1
      exact (by decide : (4 : ℕ) ≠ 1) (four.symm.trans (index_eq_one.mpr this)) |>.elim
  have power : ∀ x : V, x ^ 2 = 1 := by
    intro x
    by_cases h : x = 1
    · simp [h]
    · exact orderOf_dvd_iff_pow_eq_one.mp (sq x h ▸ dvd_rfl)
  obtain ⟨x, nx⟩ := nontrivial
  have lhs := Monoid.exponent_dvd_of_forall_pow_eq_one power
  have rhs := Monoid.order_dvd_exponent x
  rw [sq x nx] at rhs
  exact ⟨size, Nat.dvd_antisymm lhs rhs⟩

private theorem primeProductCentreTrivialByDivisorCases [Finite G] {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (size : Nat.card G = p*q)
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) : center G = ⊥ := by
  let Z := center G
  let z := Nat.card Z
  let i := Z.index
  have pEq : z * i = p * q := Z.card_mul_index.trans size
  have cannotHavePrimeIndex (k : ℕ) (prime : Nat.Prime k) (eq : i = k) : False :=
    centreIndexNotPrimeByCyclicQuotient (eq.symm ▸ prime)
  have cannotHaveIndexOne (eq : i = 1) : False := by
    have full : Z = ⊤ := index_eq_one.mp eq
    exact nonabelian (fun a b => mem_center_iff.mp (show b ∈ Z from full.symm ▸ mem_top b) a)
  have pdiv : p ∣ z * i := pEq.symm ▸ dvd_mul_right p q
  rcases hp.dvd_or_dvd pdiv with ⟨a, ha⟩ | ⟨a, ha⟩
  · have eq : a * i = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [ha, Nat.mul_assoc] using pEq)
    rcases hq.eq_one_or_self_of_dvd a ⟨i, eq.symm⟩ with e | e
    · exact (cannotHavePrimeIndex q hq (by simpa [e] using eq)).elim
    · have one : i = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [e] using eq)
      exact (cannotHaveIndexOne one).elim
  · have eq : z * a = q := Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc
        p * (z * a) = z * (p * a) := by ac_rfl
        _ = p * q := ha ▸ pEq)
    rcases hq.eq_one_or_self_of_dvd z ⟨a, eq.symm⟩ with e | e
    · exact card_eq_one.mp e
    · have a1 : a = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [e] using eq)
      exact (cannotHavePrimeIndex p hp (by simpa [a1] using ha)).elim

/-- Source: grp.cosets.central-quotient-not-prime. -/
theorem centralQuotientNotPrime :
    (∀ p : ℕ, Nat.Prime p → Cardinal.mk (G ⧸ center G) ≠ p) ∧
    ((¬ ∀ a b : G, a * b = b * a) →
      Infinite (G ⧸ center G) ∨ (Finite (G ⧸ center G) ∧ 4 ≤ (center G).index)) ∧
    ((center G).index = 4 → IsKleinFour (G ⧸ center G)) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Finite G → Nat.card G = p * q →
      (¬ ∀ a b : G, a * b = b * a) → center G = ⊥) := by
  refine ⟨?_, ?_, centreIndexFourGivesKleinFour, ?_⟩
  · intro p prime eq
    exact centreIndexNotPrimeByCyclicQuotient (G := G) (by
      change Nat.Prime (Cardinal.toNat (Cardinal.mk (G ⧸ center G)))
      rw [eq, Cardinal.toNat_natCast]
      exact prime)
  · intro nonabelian
    rcases finite_or_infinite (G ⧸ center G) with h | h
    · let := h
      let := (center G).finiteIndex_of_finite_quotient
      exact Or.inr ⟨h, noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian⟩
    · exact Or.inl h
  · intro p q hp hq finite size nonabelian
    let := finite
    exact primeProductCentreTrivialByDivisorCases hp hq size nonabelian

end Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime
