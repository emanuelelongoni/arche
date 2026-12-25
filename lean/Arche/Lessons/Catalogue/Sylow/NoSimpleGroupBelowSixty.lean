import Arche.Lessons.Catalogue.Sylow.SharedS03

/-! No non-abelian simple group has order below 60, proved in two ways: order by order, and by
families of orders. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty

open Subgroup SharedS03

universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- A simple group has no normal subgroup of an order other than `1` and `|G|`. -/
theorem absurd_of_normal [IsSimpleGroup G] (N : Subgroup G) (hN : N.Normal)
    (h1 : Nat.card N ≠ 1) (h2 : Nat.card N ≠ Nat.card G) : False := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exact h1 (by rw [h, card_bot])
  · exact h2 (by rw [h, card_top])

/-- Step (a): a simple group does not have order `p ^ a` with `a ≥ 2`. The centre is not trivial, so
the group is abelian, and Cauchy's theorem gives a normal subgroup of order `p`. -/
theorem not_prime_power [IsSimpleGroup G] {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hG : Nat.card G = p ^ a) : False := by
  have := Fact.mk hp
  have centre : Nontrivial (center G) := (IsPGroup.of_card hG).center_nontrivial
  have abelian : center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_left
      ((nontrivial_iff_ne_bot _).1 centre)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p
    (hG ▸ dvd_pow_self p (by omega))
  have card : Nat.card (zpowers x) = p := (Nat.card_zpowers x).trans hx
  refine absurd_of_normal (zpowers x) ⟨fun n hn g => ?_⟩ ?_ ?_
  · have hc : n ∈ center G := abelian ▸ mem_top n
    rw [mem_center_iff.1 hc g, mul_inv_cancel_right]
    exact hn
  · rw [card]; exact hp.one_lt.ne'
  · rw [card, hG]
    intro h
    have : p ^ 1 < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one, ← h] at this
    exact lt_irrefl _ this

/-- A simple group has no prime `p` with `n_p = 1` when `|G| = p ^ a * m`, `a ≥ 1` and `m > 1`. -/
theorem absurd_of_count [IsSimpleGroup G] {p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hm : ¬ p ∣ m)
    (m1 : 1 < m) (hG : Nat.card G = p ^ a * m) (one : Nat.card (Sylow p G) = 1) : False := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have cP : Nat.card (P : Subgroup G) = p ^ a := (sylow_data hG hm P).1
  have pos : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  refine absurd_of_normal _ (normal_of_count one P) ?_ ?_
  · rw [cP]; omega
  · rw [cP, hG]; nlinarith

/-- grp.sylow.sylow-count-factorial: if `n_p = k > 1` in a simple group, then `|G|` divides
`k!`, since the kernel of the action by conjugation on the Sylow subgroups is trivial. -/
theorem dvd_factorial_count [IsSimpleGroup G] {p : ℕ} (hp : p.Prime)
    (h1 : Nat.card (Sylow p G) ≠ 1) : Nat.card G ∣ (Nat.card (Sylow p G)).factorial := by
  have := Fact.mk hp
  let ψ := MulAction.toPermHom G (Sylow p G)
  have ker : ψ.ker = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right fun h => h1 ?_
    -- the action is transitive, so it is not trivial
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun P Q => ?_⟩, inferInstance⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    have hg : g ∈ ψ.ker := h ▸ mem_top g
    exact (congrArg (fun f : Equiv.Perm (Sylow p G) => f P) (MonoidHom.mem_ker.1 hg)).symm
  rw [← Nat.card_perm]
  exact card_dvd_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).1 ker)

/-- Order `2 ^ a * 3`: `n_2` is 1 or 3, and not 1 in a simple group. -/
theorem count_three [IsSimpleGroup G] {a : ℕ} (ha : 1 ≤ a) (hG : Nat.card G = 2 ^ a * 3) :
    Nat.card (Sylow 2 G) = 3 := by
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨-, -, d, -⟩ := sylow_data hG (by norm_num) P
  exact ((Nat.dvd_prime Nat.prime_three).1 d).resolve_left fun h =>
    absurd_of_count Nat.prime_two ha (by norm_num) (by norm_num) hG h

/-- Order 36: `n_3` is 1 or 4, and not 1 in a simple group. -/
theorem count_four [IsSimpleGroup G] (hG : Nat.card G = 3 ^ 2 * 4) :
    Nat.card (Sylow 3 G) = 4 := by
  have := Fact.mk Nat.prime_three
  obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
  obtain ⟨-, -, d, c⟩ := sylow_data hG (by norm_num) P
  have values : ∀ k ∈ Nat.divisors 4, k % 3 = 1 % 3 → k = 1 ∨ k = 4 := by decide
  exact (values _ (Nat.mem_divisors.2 ⟨d, by norm_num⟩) c).resolve_left fun h =>
    absurd_of_count Nat.prime_three (by norm_num) (by norm_num) (by norm_num) hG h

/-- Order 56, the case `k = 3` of grp.sylow.mersenne-order. -/
theorem not_fifty_six [IsSimpleGroup G] (h : Nat.card G = 56) : False := by
  rcases mersenne (G := G) (k := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
    (h.trans (by norm_num)) with e | e
  · exact absurd_of_count (a := 3) (m := 7) Nat.prime_two (by norm_num) (by norm_num)
      (by norm_num) (h.trans (by norm_num)) e
  · exact absurd_of_count (p := 7) (a := 1) (m := 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (h.trans (by norm_num)) e

omit [Finite G] in
/-- A group of prime order is cyclic, hence abelian. -/
theorem conclude (prime : (Nat.card G).Prime) :
    (Nat.card G).Prime ∧ IsCyclic G ∧ ∀ x y : G, x * y = y * x := by
  have := Fact.mk prime
  have cyclic : IsCyclic G := isCyclic_of_prime_card rfl
  exact ⟨prime, cyclic, fun x y => IsCyclic.commGroup.mul_comm x y⟩

/-- The table for Proof A: every order from 2 to 59 is prime, a higher prime power, forced at a
prime, or one of 12, 24, 48, 36, 30, 56. -/
theorem table_orders (n : ℕ) (h1 : 1 < n) (h2 : n < 60) :
    n.Prime ∨ (∃ p a, p.Prime ∧ 2 ≤ a ∧ n = p ^ a) ∨
    (∃ p a m, p.Prime ∧ 1 ≤ a ∧ ¬ p ∣ m ∧ 1 < m ∧ n = p ^ a * m ∧
      ∀ d ∈ m.divisors, d % p = 1 % p → d = 1) ∨
    (n = 12 ∨ n = 24 ∨ n = 48) ∨ n = 36 ∨ n = 30 ∨ n = 56 := by
  interval_cases n
  · exact .inl (by norm_num)
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 3, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inl (⟨3, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨5, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (by norm_num))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inl (⟨2, 4, by norm_num, by norm_num, by norm_num⟩))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨5, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨7, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨11, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (by norm_num))))
  · exact .inr (.inl (⟨5, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨13, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inl (⟨3, 3, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨7, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inr (.inl (rfl))))))
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 5, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨11, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨17, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨7, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (rfl)))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨19, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨13, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨5, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨7, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨11, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨5, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨23, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (by norm_num))))
  · exact .inr (.inl (⟨7, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨17, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨13, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨3, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨11, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (rfl))))))
  · exact .inr (.inr (.inl (⟨19, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inr (.inr (.inl (⟨29, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩)))
  · exact .inl (by norm_num)

/-- Atom: `grp.sylow.no-simple-below-60.proof-order-by-order`. -/
theorem order_by_order [IsSimpleGroup G] (small : Nat.card G < 60) :
    (Nat.card G).Prime ∧ IsCyclic G ∧ ∀ x y : G, x * y = y * x := by
  refine conclude ?_
  have n1 : 1 < Nat.card G := Finite.one_lt_card
  have two {a : ℕ} (ha : 1 ≤ a) (hG : Nat.card G = 2 ^ a * 3) (h6 : ¬ Nat.card G ∣ 6) :
      False := by
    have k := count_three ha hG
    have := dvd_factorial_count (G := G) Nat.prime_two (by rw [k]; norm_num)
    rw [k] at this
    exact h6 this
  rcases table_orders _ n1 small with h | ⟨p, a, hp, ha, hG⟩ |
    ⟨p, a, m, hp, ha, hm, m1, hG, only⟩ | h | h | h | h
  · exact h
  · -- (a) prime powers
    exact (not_prime_power hp ha hG).elim
  · -- (b) forced orders
    have := Fact.mk hp
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    obtain ⟨-, -, d, c⟩ := sylow_data hG hm P
    exact (absurd_of_count hp ha hm m1 hG
      (only _ (Nat.mem_divisors.2 ⟨d, by omega⟩) c)).elim
  · -- (c) 12, 24, 48
    rcases h with h | h | h
    · exact (two (a := 2) (by norm_num) (h.trans (by norm_num)) (by rw [h]; norm_num)).elim
    · exact (two (a := 3) (by norm_num) (h.trans (by norm_num)) (by rw [h]; norm_num)).elim
    · exact (two (a := 4) (by norm_num) (h.trans (by norm_num)) (by rw [h]; norm_num)).elim
  · -- (d) 36
    have k := count_four (G := G) (h.trans (by norm_num))
    have := dvd_factorial_count (G := G) Nat.prime_three (by rw [k]; norm_num)
    rw [k, h] at this
    exact absurd this (by decide)
  · -- (e) 30: a normal subgroup of order 15 has one Sylow 3-subgroup, which is normal in G
    have := Fact.mk Nat.prime_three
    obtain ⟨K, nK, cK⟩ := normal_complement (G := G) (M := 15) Nat.prime_two (by norm_num)
      (fun r hr _ => hr.two_le) (h.trans (by norm_num))
    have cK' : Nat.card K = 3 ^ 1 * 5 := cK.trans (by norm_num)
    obtain ⟨P⟩ : Nonempty (Sylow 3 K) := inferInstance
    obtain ⟨-, -, d, c⟩ := sylow_data cK' (by norm_num) P
    have values : ∀ k ∈ Nat.divisors 5, k % 3 = 1 % 3 → k = 1 := by decide
    obtain ⟨R, nR, cR⟩ := normal_of_normal K cK' (by norm_num)
      (values _ (Nat.mem_divisors.2 ⟨d, by norm_num⟩) c)
    exact (absurd_of_normal R nR (by rw [cR]; norm_num) (by rw [cR, h]; norm_num)).elim
  · -- (f) 56
    exact (not_fifty_six h).elim

/-- The table for Proof B: every order from 2 to 59 is prime, or in one of six families, or one of
24, 36, 40, 48, 56. -/
theorem table_families (n : ℕ) (h1 : 1 < n) (h2 : n < 60) :
    n.Prime ∨ (∃ p a, p.Prime ∧ 2 ≤ a ∧ n = p ^ a) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p ^ 2 * q) ∨
    (∃ p q r, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p * q * r) ∨
    (∃ k, 1 < k ∧ Odd k ∧ n = 2 * k) ∨
    (∃ p a m, p.Prime ∧ 1 ≤ a ∧ 1 < m ∧ m < p ∧ n = p ^ a * m) ∨
    (n = 24 ∨ n = 36 ∨ n = 40 ∨ n = 48 ∨ n = 56) := by
  interval_cases n
  · exact .inl (by norm_num)
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 3, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inl (⟨3, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inl (⟨2, 4, by norm_num, by norm_num, by norm_num⟩))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (⟨3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inr (.inr (.inl (⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by norm_num)))))))
  · exact .inr (.inl (⟨5, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inl (⟨3, 3, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inr (.inl (⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inl (⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)))))
  · exact .inl (by norm_num)
  · exact .inr (.inl (⟨2, 5, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inl (⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by norm_num)))))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inl (⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by norm_num)))))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inl (⟨2, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inl (⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inr (.inr (.inr (.inl (⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inr (.inr (.inl (⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by norm_num)))))))
  · exact .inr (.inl (⟨7, 2, by norm_num, by norm_num, by norm_num⟩))
  · exact .inr (.inr (.inr (.inl (⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inr (.inr (.inl (⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inr (.inl (⟨2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩))))
  · exact .inl (by norm_num)
  · exact .inr (.inr (.inr (.inr (.inr (.inl (⟨27, by norm_num, by decide, by norm_num⟩))))))
  · exact .inr (.inr (.inl (⟨5, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by norm_num)))))))
  · exact .inr (.inr (.inl (⟨3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inr (.inr (.inl (⟨2, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩)))
  · exact .inl (by norm_num)

/-- Atom: `grp.sylow.no-simple-below-60.proof-by-families`. -/
theorem by_families [IsSimpleGroup G] (small : Nat.card G < 60) :
    (Nat.card G).Prime ∧ IsCyclic G ∧ ∀ x y : G, x * y = y * x := by
  refine conclude ?_
  have n1 : 1 < Nat.card G := Finite.one_lt_card
  -- 24 and 48: two Sylow 2-subgroups meet in a normal subgroup of index 2 in each
  have two {a : ℕ} (ha : 3 ≤ a) (hG : Nat.card G = 2 ^ a * 3) : False := by
    have k := count_three (by omega) hG
    have only : ∀ d ∈ Nat.divisors 3, 2 + 1 ≤ d → d = 3 := by decide
    obtain ⟨D, nD, cD⟩ := normal_intersection hG (by norm_num) (by rw [k]; decide)
      (fun d hd => only d (Nat.mem_divisors.2 ⟨hd, by norm_num⟩))
    have big : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact absurd_of_normal D nD (by omega) (by omega)
  rcases table_families _ n1 small with h | ⟨p, a, hp, ha, hG⟩ | ⟨p, q, hp, hq, lt, hG⟩ |
    ⟨p, q, hp, hq, ne, hG⟩ | ⟨p, q, r, hp, hq, hr, pq, qr, hG⟩ | ⟨k, k1, odd, hG⟩ |
    ⟨p, a, m, hp, ha, m1, lt, hG⟩ | h | h | h | h | h
  · exact h
  · exact (not_prime_power hp ha hG).elim
  · -- p q
    have hG' : Nat.card G = q ^ 1 * p := by rw [hG]; ring
    exact (absurd_of_count hq le_rfl (Nat.not_dvd_of_pos_of_lt hp.pos lt) hp.one_lt hG'
      (index_below hq hp.pos lt hG')).elim
  · -- p ^ 2 q
    rcases order_p2q hp hq ne hG with e | e
    · exact (absurd_of_count hp (by norm_num)
        (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)) hq.one_lt hG e).elim
    · exact (absurd_of_count (a := 1) (m := p ^ 2) hq le_rfl
        (fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm)
        (Nat.one_lt_pow (by norm_num) hp.one_lt) (by rw [hG]; ring) e).elim
  · -- p q r
    obtain ⟨R, nR, cR⟩ := order_pqr hp hq hr pq qr hG
    refine (absurd_of_normal R nR (by rw [cR]; exact hr.one_lt.ne') ?_).elim
    rw [cR, hG]
    have big : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    have := hr.pos
    nlinarith
  · -- twice an odd number
    obtain ⟨K, nK, cK⟩ := normal_complement Nat.prime_two odd.not_two_dvd_nat
      (fun r hr _ => hr.two_le) hG
    exact (absurd_of_normal K nK (by omega) (by omega)).elim
  · -- p ^ a m with m < p
    exact (absurd_of_count hp ha (Nat.not_dvd_of_pos_of_lt (by omega) lt) m1 hG
      (index_below hp (by omega) lt hG)).elim
  · exact (two (a := 3) le_rfl (h.trans (by norm_num))).elim
  · -- 36: two Sylow 3-subgroups meet in a normal subgroup of order 3
    have := Fact.mk Nat.prime_three
    have hG : Nat.card G = 3 ^ 2 * 4 := h.trans (by norm_num)
    have k := count_four hG
    have only : ∀ d ∈ Nat.divisors 4, 3 + 1 ≤ d → d = 4 := by decide
    obtain ⟨D, nD, cD⟩ := normal_intersection hG (by norm_num) (by rw [k]; decide)
      (fun d hd => only d (Nat.mem_divisors.2 ⟨hd, by norm_num⟩))
    exact (absurd_of_normal D nD (by omega) (by omega)).elim
  · -- 40 is forced at 5
    have := Fact.mk Nat.prime_five
    have hG : Nat.card G = 5 ^ 1 * 8 := h.trans (by norm_num)
    obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
    obtain ⟨-, -, d, c⟩ := sylow_data hG (by norm_num) P
    have values : ∀ k ∈ Nat.divisors 8, k % 5 = 1 % 5 → k = 1 := by decide
    exact (absurd_of_count Nat.prime_five le_rfl (by norm_num) (by norm_num) hG
      (values _ (Nat.mem_divisors.2 ⟨d, by norm_num⟩) c)).elim
  · exact (two (a := 4) (by norm_num) (h.trans (by norm_num))).elim
  · exact (not_fifty_six h).elim

end Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty
