import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.OrderPSquared

open Subgroup Shared

universe u

/-- The cyclic group `C_n`, written multiplicatively. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The `p`-th power of every element of `C_p × C_p` is the identity. -/
theorem square_killed (p : ℕ) (x : C p × C p) : x ^ p = 1 := by
  have h (y : C p) : y ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact Prod.ext (h x.1) (h x.2)

/-- Not both: a cyclic group of order `p²` has an element of order `p²`. -/
theorem not_both {A : Type u} [CommGroup A] {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p ^ 2) :
    ¬ (IsCyclic A ∧ Nonempty (A ≃* C p × C p)) := by
  rintro ⟨cyc, ⟨e⟩⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact (pow_pos hp.pos 2).ne')
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  have dead : a ^ p = 1 := e.injective (by rw [map_pow, square_killed, map_one])
  have := orderOf_dvd_of_pow_eq_one dead
  rw [ha, hA] at this
  have := Nat.le_of_dvd hp.pos this
  nlinarith [hp.one_lt]

/-- An element of order `p` generates a copy of `C_p`. -/
theorem cyclic_copy {A : Type u} [CommGroup A] {p : ℕ} {u : A} (h : orderOf u = p) :
    Nonempty (zpowers u ≃* C p) := by
  have e := (zmodCyclicMulEquiv (G := zpowers u) inferInstance).symm
  rw [card_zpowers_eq h] at e
  exact ⟨e⟩

/-- grp.abelian.order-p-squared.proof-two-subgroups-of-order-p. -/
theorem by_two_subgroups (A : Type u) [CommGroup A] (p : ℕ) (hp : p.Prime)
    (hA : Nat.card A = p ^ 2) :
    (IsCyclic A ∨ Nonempty (A ≃* C p × C p)) ∧ ¬ (IsCyclic A ∧ Nonempty (A ≃* C p × C p)) := by
  refine ⟨?_, not_both hp hA⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact (pow_pos hp.pos 2).ne')
  have : Fact p.Prime := ⟨hp⟩
  -- Lagrange: an element other than `1` has order `p` or `p²`
  have orders (a : A) (h1 : a ≠ 1) : orderOf a = p ∨ orderOf a = p ^ 2 := by
    obtain ⟨k, hk, ok⟩ := (Nat.dvd_prime_pow hp).mp (hA ▸ orderOf_dvd_natCard a)
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using ok)) h1
    · left; simpa using ok
    · right; exact ok
  by_cases big : ∃ a : A, orderOf a = p ^ 2
  · obtain ⟨a, ha⟩ := big
    exact Or.inl (isCyclic_of_orderOf_eq_card a (by rw [ha, hA]))
  · right
    push Not at big
    have ordp (a : A) (h1 : a ≠ 1) : orderOf a = p := (orders a h1).resolve_right (big a)
    have lt : p < p ^ 2 := by nlinarith [hp.one_lt]
    have nt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hA]; exact hp.one_lt.trans lt)
    obtain ⟨u, hu⟩ := exists_ne (1 : A)
    obtain ⟨v, hv⟩ : ∃ v : A, v ∉ zpowers u := by
      by_contra none
      push Not at none
      have top : zpowers u = ⊤ := eq_top_iff.mpr fun x _ => none x
      have := card_zpowers_eq (ordp u hu)
      rw [top, card_top, hA] at this
      exact lt.ne' this
    have v1 : v ≠ 1 := fun e => hv (e ▸ one_mem _)
    have cu := card_zpowers_eq (ordp u hu)
    have cv := card_zpowers_eq (ordp v v1)
    -- the intersection has order `1` or `p`, and not `p`
    have meet : zpowers u ⊓ zpowers v = ⊥ := by
      have d : Nat.card ↥(zpowers u ⊓ zpowers v) ∣ p := by
        rw [← cv]; exact card_dvd_of_le inf_le_right
      rcases (Nat.dvd_prime hp).mp d with one | full
      · exact card_eq_one.mp one
      · have eq : zpowers u ⊓ zpowers v = zpowers v :=
          eq_of_le_of_card_ge inf_le_right (by rw [full, cv])
        have mem : v ∈ zpowers u ⊓ zpowers v := eq.symm ▸ mem_zpowers v
        exact absurd mem.1 hv
    -- the `p²` products are distinct, so they fill `A`
    have bij := (Nat.bijective_iff_injective_and_card _).mpr
      ⟨mul_injective meet, by rw [Nat.card_prod, cu, cv, hA, sq]⟩
    have internal : InternalProduct (zpowers u) (zpowers v) := by
      refine internal_of (fun a => ?_) fun a h k => mem_bot.mp (meet ▸ mem_inf.mpr ⟨h, k⟩)
      obtain ⟨x, hx⟩ := bij.surjective a
      exact ⟨x.1, x.1.2, x.2, x.2.2, hx⟩
    obtain ⟨μ, _⟩ := internal.mulEquiv
    obtain ⟨eu⟩ := cyclic_copy (ordp u hu)
    obtain ⟨ev⟩ := cyclic_copy (ordp v v1)
    exact ⟨μ.symm.trans (eu.prodCongr ev)⟩

/-- grp.abelian.order-p-squared.proof-from-the-cyclic-decomposition. -/
theorem from_decomposition (A : Type u) [CommGroup A] (p : ℕ) (hp : p.Prime)
    (hA : Nat.card A = p ^ 2) :
    (IsCyclic A ∨ Nonempty (A ≃* C p × C p)) ∧ ¬ (IsCyclic A ∧ Nonempty (A ≃* C p × C p)) := by
  refine ⟨?_, not_both hp hA⟩
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact (pow_pos hp.pos 2).ne')
  -- the product theorem: factors `C_{n i}` with `n i > 1` and `∏ n i = p²`
  obtain ⟨ι, _, n, h1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have prod : ∏ i, n i = p ^ 2 := by
    rw [← hA, Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (Nat.card_zmod _).symm
  -- each order is a power of `p` with positive exponent, and the exponents add up to `2`
  have pw (i : ι) : ∃ k, 1 ≤ k ∧ n i = p ^ k := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (prod ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    refine ⟨k, Nat.one_le_iff_ne_zero.mpr ?_, hk⟩
    rintro rfl
    have := h1 i
    rw [hk, pow_zero] at this
    omega
  choose k k1 hk using pw
  have sum : ∑ i, k i = 2 := by
    apply Nat.pow_right_injective hp.two_le
    simp only
    rw [← Finset.prod_pow_eq_pow_sum, ← prod]
    exact Finset.prod_congr rfl fun i _ => (hk i).symm
  have card_le : Fintype.card ι ≤ 2 := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => k1 i
    simpa [sum] using this
  have card_pos : Fintype.card ι ≠ 0 := by
    intro h0
    have := Fintype.card_eq_zero_iff.mp h0
    simp at sum
  obtain c | c : Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  · -- the list `(2)`
    left
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp c
    have : Unique ι := ⟨⟨i⟩, hi⟩
    let f : A ≃* C (n default) := e.trans (MulEquiv.piUnique _)
    have : IsCyclic (C (n default)) := inferInstance
    exact f.isCyclic.mpr this
  · -- the list `(1, 1)`
    right
    let s : ι ≃ Fin 2 := Fintype.equivFinOfCardEq c
    have sum' : k (s.symm 0) + k (s.symm 1) = 2 := by
      rw [← Fin.sum_univ_two (fun j => k (s.symm j)), s.symm.sum_comp k, sum]
    have e0 : n (s.symm 0) = p := by
      have := k1 (s.symm 0); have := k1 (s.symm 1)
      rw [hk, show k (s.symm 0) = 1 by omega, pow_one]
    have e1 : n (s.symm 1) = p := by
      have := k1 (s.symm 0); have := k1 (s.symm 1)
      rw [hk, show k (s.symm 1) = 1 by omega, pow_one]
    let toPair : (∀ i, C (n i)) →* C (n (s.symm 0)) × C (n (s.symm 1)) :=
      (Pi.evalMonoidHom _ (s.symm 0)).prod (Pi.evalMonoidHom _ (s.symm 1))
    have fin (i : ι) : Finite (C (n i)) := by
      have : NeZero (n i) := ⟨by have := h1 i; omega⟩
      exact inferInstanceAs (Finite (ZMod (n i)))
    have bij : Function.Bijective toPair := by
      refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun x y h => ?_, ?_⟩
      · have h0 : x (s.symm 0) = y (s.symm 0) := congrArg Prod.fst h
        have h1' : x (s.symm 1) = y (s.symm 1) := congrArg Prod.snd h
        funext i
        obtain ⟨j, rfl⟩ := s.symm.surjective i
        fin_cases j
        · exact h0
        · exact h1'
      · rw [← Nat.card_congr e.toEquiv, hA, Nat.card_prod]
        change _ = Nat.card (ZMod _) * Nat.card (ZMod _)
        rw [Nat.card_zmod, Nat.card_zmod, e0, e1, sq]
    have g := e.trans (MulEquiv.ofBijective toPair bij)
    rw [e0, e1] at g
    exact ⟨g⟩

end Arche.Lessons.CertFour.AbFinite.OrderPSquared
