import Mathlib

/-!
Certificates for worked solutions of exercises on cyclic groups and on recognising them by counting.
-/

namespace Arche.Lessons.Sol.L1.B14

/-! ### Helpers -/

theorem not_cyclic_of_pow {G : Type*} [Group G] [Finite G] (h : ∀ g : G, orderOf g ≠ Nat.card G) :
    ¬ IsCyclic G := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  exact h g hg

theorem eq_one_of_coprime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Coprime (Nat.card G)) (x : G) (hx : x ^ p = 1) : x = 1 := by
  have h : x ^ p.gcd (Nat.card G) = 1 := pow_gcd_eq_one.2 ⟨hx, pow_card_eq_one'⟩
  rwa [hp, pow_one] at h

/-! ### Cyclic by counting, exercise 16 -/

/-- The quotient `ℚ/ℤ`. -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem qz_zero_iff (q : ℚ) : (q : QZ) = 0 ↔ ∃ m : ℤ, (m : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

theorem qz_count (d : ℕ) (hd : 1 ≤ d) : Nat.card {x : QZ // d • x = 0} ≤ d := by
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  let f : Fin d → QZ := fun k => QuotientAddGroup.mk (((k : ℕ) : ℚ) / (d : ℚ))
  have hsub : {x : QZ | d • x = 0} ⊆ Set.range f := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      have hx' : ((d • q : ℚ) : QZ) = 0 := hx
      obtain ⟨m, hm⟩ := (qz_zero_iff _).1 hx'
      have hr0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg _ (by omega)
      have hr1 : m % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨(m % (d : ℤ)).toNat, by omega⟩, ?_⟩
      have hc : (((m % (d : ℤ)).toNat : ℕ) : ℚ) = ((m % (d : ℤ) : ℤ) : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hr0]
      show QuotientAddGroup.mk ((((m % (d : ℤ)).toNat : ℕ) : ℚ) / (d : ℚ)) = (QuotientAddGroup.mk q : QZ)
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m / (d : ℤ), ?_⟩
      have h1 : ((m % (d : ℤ) : ℤ) : ℚ) + d * ((m / (d : ℤ) : ℤ) : ℚ) = m := by
        exact_mod_cast Int.emod_add_mul_ediv m d
      rw [nsmul_eq_mul] at hm
      rw [hc, zsmul_eq_mul, mul_one]
      field_simp
      linear_combination h1 + hm
  have h1 : Nat.card {x : QZ // d • x = 0} ≤ Nat.card (Set.range f) :=
    Nat.card_mono (Set.finite_range f) hsub
  exact h1.trans ((Finite.card_range_le f).trans_eq (Nat.card_fin d))

theorem qz_infinite : Infinite QZ := by
  refine Infinite.of_injective (fun n : ℕ => ((1 / (n + 2 : ℚ) : ℚ) : QZ)) ?_
  intro a b hab
  have h := (qz_zero_iff (1 / (a + 2 : ℚ) - 1 / (b + 2 : ℚ))).1 (by
    rw [QuotientAddGroup.mk_sub]; exact sub_eq_zero.2 hab)
  obtain ⟨m, hm⟩ := h
  have ha : (0 : ℚ) < 1 / (a + 2 : ℚ) := by positivity
  have hb : (0 : ℚ) < 1 / (b + 2 : ℚ) := by positivity
  have ha' : 1 / (a + 2 : ℚ) < 1 := by
    rw [div_lt_one (by positivity)]; have : (0 : ℚ) ≤ a := by positivity
    linarith
  have hb' : 1 / (b + 2 : ℚ) < 1 := by
    rw [div_lt_one (by positivity)]; have : (0 : ℚ) ≤ b := by positivity
    linarith
  have h1 : (m : ℚ) < 1 := by rw [hm]; linarith
  have h2 : (-1 : ℚ) < m := by rw [hm]; linarith
  have : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero, eq_comm, sub_eq_zero, one_div, one_div, inv_inj] at hm
  exact_mod_cast (add_right_cancel hm)

theorem qz_not_cyclic : ¬ IsAddCyclic QZ := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  have hfin : IsOfFinAddOrder g := by
    induction g using QuotientAddGroup.induction_on with
    | H q =>
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨q.den, q.den_pos, ?_⟩
      show ((q.den • q : ℚ) : QZ) = 0
      rw [qz_zero_iff]
      exact ⟨q.num, by rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩
  have hf : ((AddSubgroup.zmultiples g : AddSubgroup QZ) : Set QZ).Finite :=
    hfin.finite_zmultiples
  have hu : (Set.univ : Set QZ).Finite := hf.subset (fun x _ => hg x)
  have := qz_infinite
  exact Set.infinite_univ (α := QZ) hu

theorem rat_not_cyclic : ¬ IsAddCyclic ℚ := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (g / 2))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg 1)
  rw [zsmul_eq_mul] at hn hm
  have hg0 : g ≠ 0 := by rintro rfl; simp at hm
  have h2 : ((2 * n : ℤ) : ℚ) * g = ((1 : ℤ) : ℚ) * g := by push_cast; linear_combination 2 * hn
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ hg0 h2
  omega

theorem int_prod_not_cyclic : ¬ IsAddCyclic (ℤ × ℤ) := by
  intro h
  obtain ⟨⟨a, b⟩, hg⟩ := h.exists_generator
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (1, 0))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (0, 1))
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at hn hm
  have hb : b = 0 := by
    rcases mul_eq_zero.1 hn.2 with h0 | h0
    · rw [h0] at hn; simp at hn
    · exact h0
  rw [hb, mul_zero] at hm
  exact zero_ne_one hm.2

theorem q8_not_cyclic : ¬ IsCyclic (QuaternionGroup 2) := by
  apply not_cyclic_of_pow
  intro g
  have h4 : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
  have := orderOf_le_of_pow_eq_one (by norm_num) (h4 g)
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; omega

/-- `x.grp.foundations.cyclic-by-counting.16.solution`. -/
theorem countingExamples :
    -- (a)
    (¬ IsCyclic (QuaternionGroup 2) ∧
      (∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2) ∧
      (1 : QuaternionGroup 2) ≠ QuaternionGroup.a 2) ∧
    -- (b)
    (Nat.card (Multiplicative (ZMod 3) × QuaternionGroup 2) = 24 ∧
      (∀ k : ℕ, 24 ≠ 2 ^ k) ∧
      ¬ IsCyclic (Multiplicative (ZMod 3) × QuaternionGroup 2) ∧
      (Finset.univ.filter fun x : Multiplicative (ZMod 3) × QuaternionGroup 2 => x ^ 2 = 1).card = 2 ∧
      (Finset.univ.filter fun x : Multiplicative (ZMod 3) × QuaternionGroup 2 => x ^ 3 = 1).card = 3 ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p →
        ∀ x : Multiplicative (ZMod 3) × QuaternionGroup 2, x ^ p = 1 ↔ x = 1)) ∧
    -- the example of order 12
    (Nat.card (QuaternionGroup 3) = 12 ∧ ¬ IsCyclic (QuaternionGroup 3) ∧
      (Finset.univ.filter fun x : QuaternionGroup 3 => x ^ 2 = 1).card = 2 ∧
      (Finset.univ.filter fun x : QuaternionGroup 3 => x ^ 3 = 1).card = 3 ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ x : QuaternionGroup 3, x ^ p = 1 ↔ x = 1)) ∧
    -- (c)
    (Infinite ℚ ∧ ¬ IsAddCyclic ℚ ∧ (∀ d : ℕ, 1 ≤ d → ∀ x : ℚ, d • x = 0 ↔ x = 0)) ∧
    (Infinite QZ ∧ ¬ IsAddCyclic QZ ∧ (∀ d : ℕ, 1 ≤ d → Nat.card {x : QZ // d • x = 0} ≤ d)) ∧
    (Infinite (ℤ × ℤ) ∧ ¬ IsAddCyclic (ℤ × ℤ) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : ℤ × ℤ, d • x = 0 ↔ x = 0)) ∧
    -- (d)
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], Fintype.card G = 8 →
      (∀ d ∈ ({1, 2, 4, 8} : Finset ℕ), (Finset.univ.filter fun x : G => x ^ d = 1).card ≤ d) →
      IsCyclic G) ∧
    -- (e)
    (¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) ∧
      (Nat.divisors 4).filter (fun d => d <
        (Finset.univ.filter fun x : Multiplicative (ZMod 2 × ZMod 2) => x ^ d = 1).card) = {2} ∧
      ([1, 2, 4].map fun d =>
        (Finset.univ.filter fun x : Multiplicative (ZMod 2 × ZMod 2) => x ^ d = 1).card) = [1, 4, 4]) ∧
    (¬ IsCyclic (QuaternionGroup 2) ∧
      (Nat.divisors 8).filter (fun d => d <
        (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ d = 1).card) = {4} ∧
      ([1, 2, 4, 8].map fun d =>
        (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ d = 1).card) = [1, 2, 8, 8]) ∧
    (¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
      (Nat.divisors 6).filter (fun d => d <
        (Finset.univ.filter fun x : Equiv.Perm (Fin 3) => x ^ d = 1).card) = {2} ∧
      ([1, 2, 3, 6].map fun d =>
        (Finset.univ.filter fun x : Equiv.Perm (Fin 3) => x ^ d = 1).card) = [1, 4, 3, 6]) := by
  have hQ : ¬ IsCyclic (QuaternionGroup 2) := q8_not_cyclic
  have hB : Nat.card (Multiplicative (ZMod 3) × QuaternionGroup 2) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have cop : ∀ n : ℕ, (n = 24 ∨ n = 12) → ∀ p : ℕ, p.Prime → 5 ≤ p → p.Coprime n := by
    intro n hn p hp h5
    have c2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
    have c3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).2 (by omega)
    rcases hn with rfl | rfl
    · exact Nat.Coprime.mul_right (c2.pow_right 3) c3
    · exact Nat.Coprime.mul_right (c2.pow_right 2) c3
  refine ⟨⟨hQ, by decide, by decide⟩, ⟨hB, ?_, ?_, by decide, by decide, ?_⟩,
    ⟨h12, ?_, by decide, by decide, ?_⟩, ⟨inferInstance, rat_not_cyclic, ?_⟩,
    ⟨qz_infinite, qz_not_cyclic, qz_count⟩, ⟨inferInstance, int_prod_not_cyclic, ?_⟩, ?_,
    ⟨?_, by decide, by decide⟩, ⟨hQ, by decide, by decide⟩, ⟨?_, by decide, by decide⟩⟩
  · intro k h
    have h3 : 3 ∣ 2 ^ k := ⟨8, by omega⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  · apply not_cyclic_of_pow
    intro g
    have h4 : ∀ g : Multiplicative (ZMod 3) × QuaternionGroup 2, g ^ 12 = 1 := by decide
    have := orderOf_le_of_pow_eq_one (by norm_num) (h4 g)
    rw [hB]; omega
  · intro p hp h5 x
    exact ⟨eq_one_of_coprime (hB.symm ▸ cop 24 (Or.inl rfl) p hp h5) x, fun h => by rw [h, one_pow]⟩
  · apply not_cyclic_of_pow
    intro g
    have h4 : ∀ g : QuaternionGroup 3, g ^ 4 = 1 ∨ g ^ 6 = 1 := by decide
    rw [h12]
    rcases h4 g with h | h
    · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega
    · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega
  · intro p hp h5 x
    exact ⟨eq_one_of_coprime (h12.symm ▸ cop 12 (Or.inr rfl) p hp h5) x, fun h => by rw [h, one_pow]⟩
  · intro d hd x
    rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
  · intro d hd x
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      rw [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h1
      rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h2
      exact Prod.ext (h1.resolve_left (by omega)) (h2.resolve_left (by omega))
    · rintro rfl; simp
  · intro G _ _ _ h8 h
    apply isCyclic_of_card_pow_eq_one_le
    intro n hn
    have hsame : (Finset.univ.filter fun x : G => x ^ n = 1) =
        Finset.univ.filter fun x : G => x ^ (n.gcd 8) = 1 := by
      apply Finset.filter_congr
      intro x _
      rw [pow_gcd_eq_one]
      exact ⟨fun hx => ⟨hx, h8 ▸ pow_card_eq_one⟩, fun hx => hx.1⟩
    rw [hsame]
    have hmem : n.gcd 8 ∈ ({1, 2, 4, 8} : Finset ℕ) := by
      have h1 : n.gcd 8 ∈ Nat.divisors 8 := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, by norm_num⟩
      have h2 : Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) := by decide
      rwa [h2] at h1
    exact (h _ hmem).trans (Nat.gcd_le_left _ hn)
  · apply not_cyclic_of_pow
    intro g
    have h4 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1 := by decide
    have := orderOf_le_of_pow_eq_one (by norm_num) (h4 g)
    have hc : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hc]; omega
  · apply not_cyclic_of_pow
    intro g
    have h4 : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    have hc : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hc]
    rcases h4 g with h | h
    · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega
    · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega

/-! ### Exercise 19 -/

theorem roots_le_of_primes {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (h : ∀ p : ℕ, p.Prime → (Finset.univ.filter fun x : G => x ^ p = 1).card ≤ p) :
    ∀ n : ℕ, 0 < n → (Finset.univ.filter fun x : G => x ^ n = 1).card ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have : (Finset.univ.filter fun x : G => x ^ 1 = 1) = {1} := by
        ext x; simp
      rw [this]; simp
    have hp : n.minFac.Prime := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    set p := n.minFac
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmn : m < n := by
      have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
      omega
    set s := Finset.univ.filter fun x : G => x ^ n = 1 with hs
    have himg : s.image (fun x => x ^ p) ⊆ Finset.univ.filter fun x : G => x ^ m = 1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [hs, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← pow_mul, ← hm]; exact hx.2⟩
    have hfib : ∀ a ∈ s.image (fun x => x ^ p), (s.filter fun x => x ^ p = a).card ≤ p := by
      intro a ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 ha
      refine le_trans (Finset.card_le_card_of_injOn (fun x => x * y⁻¹) ?_ ?_) (h p hp)
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [mul_pow, inv_pow, hx.2, mul_inv_cancel]⟩
      · intro a _ b _ hab
        exact mul_right_cancel hab
    calc s.card ≤ p * (s.image (fun x => x ^ p)).card :=
          Finset.card_le_mul_card_image s p hfib
      _ ≤ p * m := Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans (ih m hmn hm0))
      _ = n := hm.symm

open QuaternionGroup in
/-- `x.grp.foundations.cyclic-by-counting.19.solution`. -/
theorem abelianByPrimeCounts :
    (∀ (G : Type*) [CommGroup G] [Finite G],
      (∀ p : ℕ, p.Prime → Nat.card {x : G // x ^ p = 1} ≤ p) → IsCyclic G) ∧
    ((∀ p : ℕ, p.Prime → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} ≤ p) ∧
      ¬ IsCyclic (QuaternionGroup 2)) ∧
    -- the steps before the failing one hold in `Q₈`
    (orderOf (a 2 : QuaternionGroup 2) = 2 ∧
      (∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x ∈ Subgroup.zpowers (a 2 : QuaternionGroup 2))) ∧
    -- the failing step, with `i = a 1`, `j = xa 0`
    ((a 1 * xa 0 : QuaternionGroup 2) ^ 2 = a 2 ∧
      (a 1 : QuaternionGroup 2) ^ 2 * (xa 0) ^ 2 = 1 ∧
      (a 1 * xa 0 : QuaternionGroup 2) ^ 2 ≠ (a 1) ^ 2 * (xa 0) ^ 2 ∧
      (a 1 : QuaternionGroup 2) ^ 2 = (xa 0) ^ 2 ∧
      (a 1 : QuaternionGroup 2) * (xa 0)⁻¹ = a 2 * (a 1 * xa 0) ∧
      ((a 1 : QuaternionGroup 2) * (xa 0)⁻¹) ^ 2 ≠ 1 ∧
      (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 2 = 1).card = 2 ∧
      (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 2 = a 2).card = 6 ∧
      Nat.card (QuaternionGroup 2) ≠ 2 *
        (Finset.univ.image fun x : QuaternionGroup 2 => x ^ 2).card) := by
  have hQ : ¬ IsCyclic (QuaternionGroup 2) := q8_not_cyclic
  have h8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hz : orderOf (a 2 : QuaternionGroup 2) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ⟨?_, hQ⟩, ⟨hz, ?_⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  · intro G _ _ h
    classical
    have := Fintype.ofFinite G
    apply isCyclic_of_card_pow_eq_one_le
    apply roots_le_of_primes
    intro p hp
    have := h p hp
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  · intro p hp
    by_cases h2 : p = 2
    · subst h2
      rw [Nat.card_eq_fintype_card]; decide
    have hc : p.Coprime (Nat.card (QuaternionGroup 2)) := by
      rw [h8]
      exact ((Nat.coprime_primes hp Nat.prime_two).2 h2).pow_right 3
    have : Subsingleton {x : QuaternionGroup 2 // x ^ p = 1} := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      rw [eq_one_of_coprime hc x.1 x.2, eq_one_of_coprime hc y.1 y.2]
    exact (Finite.card_le_one_iff_subsingleton.2 this).trans hp.one_lt.le
  · intro x
    rw [mem_zpowers_iff_mem_range_orderOf, hz]
    revert x
    decide
  · rw [h8]; decide

/-! ### Cyclic groups, exercise 1 -/

/-- `x.grp.foundations.cyclic-groups.01.solution`. -/
theorem symbolsArithmetic :
    let c : ℤ → Multiplicative (ZMod 8) := fun k => Multiplicative.ofAdd (k : ZMod 8)
    -- (a)
    c 5 * c 6 = c 3 ∧
    -- (b)
    (c 3)⁻¹ = c 5 ∧
    -- (c)
    (c 1) ^ (-13 : ℤ) = c 3 ∧
    -- (d)
    (c 100 = c 4 ∧ c (-37) = c 3 ∧ c 4 * c 3 = c 7 ∧ c 100 * c (-37) = c 7 ∧ c (100 - 37) = c 7) ∧
    -- (e)
    (orderOf (c 6) = 4 ∧ (c 6) ^ 2 = c 4 ∧ (c 6) ^ 3 = c 2 ∧ (c 6) ^ 4 = c 0) ∧
    -- (f)
    ((Multiplicative.ofAdd (1 : ℤ)) ^ (-3 : ℤ) * Multiplicative.ofAdd (7 : ℤ) =
      Multiplicative.ofAdd (4 : ℤ)) := by
  intro c
  have h4 : orderOf (c 6) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨h4, by decide, by decide, by decide⟩, by decide⟩

/-! ### Exercise 2 -/

theorem zpowers_top_iff {G : Type*} [Group G] [Fintype G] (u : G) :
    Subgroup.zpowers u = ⊤ ↔ ∀ v : G, ∃ k ∈ Finset.range (Fintype.card G), u ^ k = v := by
  classical
  constructor
  · intro h v
    have hv : v ∈ Subgroup.zpowers u := by rw [h]; trivial
    rw [mem_zpowers_iff_mem_range_orderOf] at hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨k, Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le orderOf_le_card_univ), rfl⟩
  · intro h
    rw [eq_top_iff]
    intro v _
    obtain ⟨k, _, rfl⟩ := h v
    exact Subgroup.npow_mem_zpowers u k

/-- `x.grp.foundations.cyclic-groups.02.solution`. -/
theorem listGenerators :
    -- (a)
    (∀ x : ZMod 12, AddSubgroup.zmultiples x = ⊤ ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11) ∧
    -- (b)
    (∀ u : (ZMod 7)ˣ, Subgroup.zpowers u = ⊤ ↔ (u : ZMod 7) = 3 ∨ (u : ZMod 7) = 5) ∧
    -- (c)
    (∀ u : (ZMod 11)ˣ, Subgroup.zpowers u = ⊤ ↔
      (u : ZMod 11) = 2 ∨ (u : ZMod 11) = 6 ∨ (u : ZMod 11) = 7 ∨ (u : ZMod 11) = 8) ∧
    -- (d)
    (let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
     ζ = Complex.cos (Real.pi / 4) + Complex.I * Complex.sin (Real.pi / 4) ∧
     (∀ z : ℂ, (z ^ 8 = 1 ∧ ∀ w : ℂ, w ^ 8 = 1 → ∃ k : ℕ, z ^ k = w) ↔
        z = ζ ∨ z = ζ ^ 3 ∨ z = ζ ^ 5 ∨ z = ζ ^ 7) ∧
     ζ ^ 3 = (-1 + Complex.I) / (Real.sqrt 2 : ℂ) ∧
     ζ ^ 5 = (-1 - Complex.I) / (Real.sqrt 2 : ℂ) ∧
     ζ ^ 7 = (1 - Complex.I) / (Real.sqrt 2 : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have key : AddSubgroup.zmultiples x = ⊤ ↔ ∃ k ∈ Finset.range 12, k • x = 1 := by
      constructor
      · intro h
        have h1 : (1 : ZMod 12) ∈ AddSubgroup.zmultiples x := by rw [h]; trivial
        rw [mem_zmultiples_iff_mem_range_addOrderOf] at h1
        obtain ⟨k, hk, hk1⟩ := Finset.mem_image.1 h1
        have : addOrderOf x ≤ 12 := (addOrderOf_le_card_univ).trans_eq (ZMod.card 12)
        exact ⟨k, Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le this), hk1⟩
      · rintro ⟨k, _, hk⟩
        rw [eq_top_iff]
        intro v _
        have hv : v = (v.val * k) • x := by
          rw [mul_nsmul', hk, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [hv]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) _
    rw [key]
    clear key
    revert x
    decide
  · intro u
    rw [zpowers_top_iff]
    revert u
    decide
  · intro u
    rw [zpowers_top_iff]
    revert u
    decide
  · intro ζ
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h; rw [h] at hs; norm_num at hs
    have h2 : ζ ^ 2 = Complex.I := by
      show ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 = Complex.I
      rw [div_pow, hs, add_sq, Complex.I_sq]
      ring
    have h4 : ζ ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, Complex.I_sq]
    have h8 : ζ ^ 8 = 1 := by
      rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, h4]; norm_num
    have hprim : IsPrimitiveRoot ζ 8 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have ho : orderOf ζ = 2 ^ (2 + 1) :=
        orderOf_eq_prime_pow (p := 2) (n := 2) (by
          show ¬ ζ ^ 4 = 1
          rw [h4]; norm_num) h8
      exact IsPrimitiveRoot.iff_orderOf.2 ho
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (1 + Complex.I) / (Real.sqrt 2 : ℂ) = _
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      rw [div_eq_iff hs0]
      push_cast
      linear_combination (-(1 + Complex.I) / 2) * hs
    · intro z
      constructor
      · rintro ⟨hz, hgen⟩
        obtain ⟨i, hi, rfl⟩ := hprim.eq_pow_of_pow_eq_one hz
        obtain ⟨k, hk⟩ := hgen ζ (hprim.pow_eq_one)
        have hmod : i * k ≡ 1 [MOD 8] := by
          apply hprim.pow_inj (Nat.mod_lt _ (by norm_num)) (by norm_num)
          rw [← pow_eq_pow_mod _ h8, pow_mul, hk, pow_one]
        have hi2 : i % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · have he : 2 ∣ i * k := (Nat.dvd_of_mod_eq_zero h).mul_right k
            have := hmod.of_dvd (show 2 ∣ 8 by norm_num)
            unfold Nat.ModEq at this
            omega
          · exact h
        have : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact Or.inl (pow_one ζ)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · intro hz
        have aux : ∀ i j : ℕ, i * j % 8 = 1 →
            (ζ ^ i) ^ 8 = 1 ∧ ∀ w : ℂ, w ^ 8 = 1 → ∃ k : ℕ, (ζ ^ i) ^ k = w := by
          intro i j hij
          refine ⟨by rw [← pow_mul, mul_comm, pow_mul, h8, one_pow], fun w hw => ?_⟩
          obtain ⟨m, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one hw
          refine ⟨j * m, ?_⟩
          have h1 : ζ ^ (i * j) = ζ := by
            rw [pow_eq_pow_mod (i * j) h8, hij, pow_one]
          rw [← pow_mul, ← mul_assoc, pow_mul, h1]
        rcases hz with h | h | h | h
        · rw [h, ← pow_one ζ]; exact aux 1 1 (by norm_num)
        · rw [h]; exact aux 3 3 (by norm_num)
        · rw [h]; exact aux 5 5 (by norm_num)
        · rw [h]; exact aux 7 7 (by norm_num)
    · have : ζ ^ 3 = Complex.I * ζ := by rw [pow_succ, h2]
      rw [this]
      show Complex.I * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) = _
      rw [mul_div_assoc', mul_add, Complex.I_mul_I, mul_one, add_comm]
    · have : ζ ^ 5 = -ζ := by rw [pow_succ, h4, neg_one_mul]
      rw [this]
      show -((1 + Complex.I) / (Real.sqrt 2 : ℂ)) = _
      rw [← neg_div, neg_add']
    · have : ζ ^ 7 = -(Complex.I * ζ) := by
        rw [show (7 : ℕ) = 4 + 2 + 1 from rfl, pow_succ, pow_add, h4, h2]; ring
      rw [this]
      show -(Complex.I * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))) = _
      rw [mul_div_assoc', ← neg_div, mul_add, Complex.I_mul_I, mul_one]
      ring

/-! ### Exercise 3 -/

/-- `x.grp.foundations.cyclic-groups.03.solution`. -/
theorem isomorphicOrNot :
    -- (a)
    ¬ Nonempty (ZMod 4 ≃+ ZMod 2 × ZMod 2) ∧
    -- (b)
    (∃ e : (ZMod 8)ˣ ≃* (ZMod 12)ˣ, ∀ u : (ZMod 8)ˣ,
      ((u : ZMod 8) = 1 → (e u : ZMod 12) = 1) ∧ ((u : ZMod 8) = 3 → (e u : ZMod 12) = 5) ∧
      ((u : ZMod 8) = 5 → (e u : ZMod 12) = 7) ∧ ((u : ZMod 8) = 7 → (e u : ZMod 12) = 11)) ∧
    -- (c)
    (∃ e : (ZMod 5)ˣ ≃* (ZMod 10)ˣ, ∀ u : (ZMod 5)ˣ,
      ((u : ZMod 5) = 1 → (e u : ZMod 10) = 1) ∧ ((u : ZMod 5) = 2 → (e u : ZMod 10) = 3) ∧
      ((u : ZMod 5) = 4 → (e u : ZMod 10) = 9) ∧ ((u : ZMod 5) = 3 → (e u : ZMod 10) = 7)) ∧
    -- (d)
    ¬ Nonempty ((ZMod 5)ˣ ≃* (ZMod 8)ˣ) ∧
    -- (e)
    (∃ e : Multiplicative (ZMod 6) ≃* (ZMod 7)ˣ, ∀ k : ℕ,
      (e (Multiplicative.ofAdd (k : ZMod 6)) : ZMod 7) = 3 ^ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have h : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
    have h1 : e (1 + 1) = e 0 := by rw [map_add, map_zero]; exact h _
    exact absurd (e.injective h1) (by decide)
  · let f : (ZMod 8)ˣ → (ZMod 12)ˣ := fun u =>
      if (u : ZMod 8) = 1 then 1 else if (u : ZMod 8) = 3 then ⟨5, 5, by decide, by decide⟩
      else if (u : ZMod 8) = 5 then ⟨7, 7, by decide, by decide⟩
      else ⟨11, 11, by decide, by decide⟩
    have hb : Function.Bijective f := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    have hm : ∀ a b, f (a * b) = f a * f b := by decide
    refine ⟨MulEquiv.mk (Equiv.ofBijective f hb) hm, ?_⟩
    show ∀ u : (ZMod 8)ˣ, ((u : ZMod 8) = 1 → (f u : ZMod 12) = 1) ∧
      ((u : ZMod 8) = 3 → (f u : ZMod 12) = 5) ∧
      ((u : ZMod 8) = 5 → (f u : ZMod 12) = 7) ∧ ((u : ZMod 8) = 7 → (f u : ZMod 12) = 11)
    decide
  · let f : (ZMod 5)ˣ → (ZMod 10)ˣ := fun u =>
      if (u : ZMod 5) = 1 then 1 else if (u : ZMod 5) = 2 then ⟨3, 7, by decide, by decide⟩
      else if (u : ZMod 5) = 4 then ⟨9, 9, by decide, by decide⟩
      else ⟨7, 3, by decide, by decide⟩
    have hb : Function.Bijective f := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    have hm : ∀ a b, f (a * b) = f a * f b := by decide
    refine ⟨MulEquiv.mk (Equiv.ofBijective f hb) hm, ?_⟩
    show ∀ u : (ZMod 5)ˣ, ((u : ZMod 5) = 1 → (f u : ZMod 10) = 1) ∧
      ((u : ZMod 5) = 2 → (f u : ZMod 10) = 3) ∧
      ((u : ZMod 5) = 4 → (f u : ZMod 10) = 9) ∧ ((u : ZMod 5) = 3 → (f u : ZMod 10) = 7)
    decide
  · rintro ⟨e⟩
    have h : ∀ y : (ZMod 8)ˣ, y * y = 1 := by decide
    let g : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    have h1 : e (g * g) = e 1 := by rw [map_mul, map_one]; exact h _
    exact absurd (e.injective h1) (by decide)
  · let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    let f : Multiplicative (ZMod 6) → (ZMod 7)ˣ := fun k => t ^ (Multiplicative.toAdd k).val
    have hb : Function.Bijective f := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    have hm : ∀ a b, f (a * b) = f a * f b := by decide
    refine ⟨MulEquiv.mk (Equiv.ofBijective f hb) hm, fun k => ?_⟩
    show ((t ^ (k : ZMod 6).val : (ZMod 7)ˣ) : ZMod 7) = 3 ^ k
    have h6 : (3 : ZMod 7) ^ 6 = 1 := by decide
    rw [Units.val_pow_eq_pow_val, ZMod.val_natCast, ← pow_eq_pow_mod k h6]

/-! ### Exercise 4 -/

/-- `x.grp.foundations.cyclic-groups.04.solution`. -/
theorem infiniteCyclicGenerators :
    (∀ (G : Type*) [Group G] [Infinite G] (a : G), Subgroup.zpowers a = ⊤ →
      a ≠ a⁻¹ ∧ ∀ b : G, Subgroup.zpowers b = ⊤ ↔ b = a ∨ b = a⁻¹) ∧
    (∀ b : ℤ, AddSubgroup.zmultiples b = ⊤ ↔ b = 1 ∨ b = -1) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ a ha
    have hinf : ¬ IsOfFinOrder a := by
      intro h
      have hf : Finite (Subgroup.zpowers a) := h.finite_zpowers
      rw [ha] at hf
      have : Finite G := Finite.of_equiv _ (Subgroup.topEquiv (G := G)).toEquiv
      exact not_finite G
    have hinj := injective_zpow_iff_not_isOfFinOrder.2 hinf
    refine ⟨?_, fun b => ⟨?_, ?_⟩⟩
    · intro h
      have : a ^ (1 : ℤ) = a ^ (-1 : ℤ) := by rwa [zpow_one, zpow_neg_one]
      exact absurd (hinj this) (by decide)
    · intro hb
      have h1 : b ∈ Subgroup.zpowers a := by rw [ha]; trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
      have h2 : a ∈ Subgroup.zpowers b := by rw [hb]; trivial
      obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 h2
      have h3 : a ^ (k * l) = a ^ (1 : ℤ) := by rw [zpow_mul, hk, hl, zpow_one]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (hinj h3) with rfl | rfl
      · exact Or.inl (by rw [← hk, zpow_one])
      · exact Or.inr (by rw [← hk, zpow_neg_one])
    · rintro (rfl | rfl)
      · exact ha
      · rw [Subgroup.zpowers_inv, ha]
  · intro b
    constructor
    · intro h
      have h1 : (1 : ℤ) ∈ AddSubgroup.zmultiples b := by rw [h]; trivial
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
      rw [smul_eq_mul, mul_comm] at hk
      exact Int.eq_one_or_neg_one_of_mul_eq_one hk
    · intro h
      rw [eq_top_iff]
      intro v _
      rw [AddSubgroup.mem_zmultiples_iff]
      rcases h with rfl | rfl
      · exact ⟨v, by simp⟩
      · exact ⟨-v, by simp⟩

/-! ### Exercise 5 -/

/-- `x.grp.foundations.cyclic-groups.05.solution`. -/
theorem transportModSeven :
    -- (a)
    (∃ f : Multiplicative (ZMod 6) ≃* (ZMod 7)ˣ,
      ([0, 1, 2, 3, 4, 5].map fun k : ZMod 6 => (f (Multiplicative.ofAdd k) : ZMod 7)) =
        [1, 3, 2, 6, 4, 5]) ∧
    -- (b)
    (∀ (t : (ZMod 7)ˣ), (t : ZMod 7) = 3 → ∀ x : ℤ,
      ((t ^ x : (ZMod 7)ˣ) : ZMod 7) = 5 ↔ x ≡ 5 [ZMOD 6]) ∧
    -- (c)
    (∀ y : ZMod 7, y ^ 2 = 2 ↔ y = 3 ∨ y = 4) ∧
    (∀ y : ZMod 7, y ^ 3 = 6 ↔ y = 3 ∨ y = 5 ∨ y = 6) ∧
    -- (d)
    (∀ y : ZMod 7, y ^ 3 ≠ 2) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · obtain ⟨e, he⟩ := isomorphicOrNot.2.2.2.2
    refine ⟨e, ?_⟩
    have h : ∀ k : ℕ, k < 6 → (e (Multiplicative.ofAdd (k : ZMod 6)) : ZMod 7) = 3 ^ k :=
      fun k _ => he k
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    have h5 := h 5 (by norm_num)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5
    simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5]
    decide
  · intro t ht x
    have h6 : orderOf t = 6 := by
      rw [← orderOf_units, ht, orderOf_eq_iff (by norm_num)]
      decide
    have h5 : ((t ^ (5 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 5 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, ht]
      decide
    rw [← h5, Units.val_inj, zpow_eq_zpow_iff_modEq, h6]
    rfl

/-! ### Exercise 18: square roots of one modulo `n` -/

/-- The number of classes `x` mod `n` with `x ^ 2 = 1`. -/
noncomputable def sq (n : ℕ) : ℕ := Nat.card {x : ZMod n // x ^ 2 = 1}

theorem sq_iff_dvd (n : ℕ) (v : ℤ) : (v : ZMod n) ^ 2 = 1 ↔ (n : ℤ) ∣ (v - 1) * (v + 1) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero]
  have : (((v - 1) * (v + 1) : ℤ) : ZMod n) = (v : ZMod n) ^ 2 - 1 := by push_cast; ring
  rw [this]

theorem sols_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x : ZMod (p ^ k)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective x
    rw [sq_iff_dvd] at h
    push_cast at h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    by_cases h1 : (p : ℤ) ∣ v - 1
    · have h2 : ¬ (p : ℤ) ∣ v + 1 := by
        intro h2
        have h3 : (p : ℤ) ∣ 2 := by
          have := dvd_sub h2 h1
          rwa [show v + 1 - (v - 1) = 2 by ring] at this
        have h4 : p ∣ 2 := by exact_mod_cast h3
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4)
      have h3 := hpz.pow_dvd_of_dvd_mul_right k h2 h
      left
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (v - 1) (p ^ k)).2 (by exact_mod_cast h3)
      rwa [Int.cast_sub, Int.cast_one, sub_eq_zero] at this
    · have h3 := hpz.pow_dvd_of_dvd_mul_left k h1 h
      right
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (v + 1) (p ^ k)).2 (by exact_mod_cast h3)
      rwa [Int.cast_add, Int.cast_one, ← sub_neg_eq_add, sub_eq_zero] at this
  · rintro (rfl | rfl) <;> simp

theorem sq_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    sq (p ^ k) = 2 := by
  have h3 : 2 < p ^ k := by
    have := hp.two_le
    have : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have : p ≠ 2 := hp2
    rw [pow_one] at *
    omega
  have : Fact (2 < p ^ k) := ⟨h3⟩
  have hset : {x : ZMod (p ^ k) | x ^ 2 = 1} = {1, -1} := by
    ext x
    exact sols_odd_prime_pow p k hp hp2 x
  show Nat.card ({x : ZMod (p ^ k) | x ^ 2 = 1} : Set (ZMod (p ^ k))) = 2
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair (Ne.symm ZMod.neg_one_ne_one)]

theorem sols_two_pow (j : ℕ) (x : ZMod (2 ^ (j + 3))) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = 2 ^ (j + 2) + 1 ∨ x = -1 ∨ x = 2 ^ (j + 2) - 1 := by
  have h0 : (2 : ZMod (2 ^ (j + 3))) ^ (j + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (j + 3))
  have hh : (2 : ZMod (2 ^ (j + 3))) ^ (j + 2) * 2 = 0 := by rw [← pow_succ]; exact h0
  have hsq : ((2 : ZMod (2 ^ (j + 3))) ^ (j + 2)) ^ 2 = 0 := by
    rw [← pow_mul, show (j + 2) * 2 = (j + 3) + (j + 1) by ring,
      pow_add (2 : ZMod (2 ^ (j + 3))), h0, zero_mul]
  constructor
  swap
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · linear_combination hsq + hh
    · simp
    · linear_combination hsq - hh
  intro h
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective x
  rw [sq_iff_dvd] at h
  push_cast at h
  -- `v` is odd
  obtain ⟨m, rfl⟩ : Odd v := by
    rcases Int.even_or_odd v with he | ho
    · exfalso
      have h2 : (2 : ℤ) ∣ (v - 1) * (v + 1) := (dvd_pow_self 2 (by omega)).trans h
      rcases Int.prime_two.dvd_or_dvd h2 with h3 | h3
      · obtain ⟨a, ha⟩ := he; omega
      · obtain ⟨a, ha⟩ := he; omega
    · exact ho
  have h4 : (2 : ℤ) ^ (j + 1) ∣ m * (m + 1) := by
    have : (2 * m + 1 - 1) * (2 * m + 1 + 1) = (2 : ℤ) ^ 2 * (m * (m + 1)) := by ring
    rw [this, show (2 : ℤ) ^ (j + 3) = 2 ^ 2 * 2 ^ (j + 1) by ring] at h
    exact (mul_dvd_mul_iff_left (by norm_num)).1 h
  have h5 : (2 : ℤ) ^ (j + 1) ∣ m ∨ (2 : ℤ) ^ (j + 1) ∣ m + 1 := by
    by_cases h2 : (2 : ℤ) ∣ m
    · have : ¬ (2 : ℤ) ∣ m + 1 := by omega
      exact Or.inl (Int.prime_two.pow_dvd_of_dvd_mul_right _ this h4)
    · exact Or.inr (Int.prime_two.pow_dvd_of_dvd_mul_left _ h2 h4)
  have key : ∀ t : ℤ, (2 : ZMod (2 ^ (j + 3))) ^ (j + 2) * (t : ZMod (2 ^ (j + 3))) = 0 ∨
      (2 : ZMod (2 ^ (j + 3))) ^ (j + 2) * (t : ZMod (2 ^ (j + 3))) = 2 ^ (j + 2) := by
    intro t
    rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · left; rw [hs]; push_cast; linear_combination (s : ZMod (2 ^ (j + 3))) * hh
    · right; rw [hs]; push_cast; linear_combination (s : ZMod (2 ^ (j + 3))) * hh
  rcases h5 with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hx : ((2 * m + 1 : ℤ) : ZMod (2 ^ (j + 3))) =
        2 ^ (j + 2) * (t : ZMod (2 ^ (j + 3))) + 1 := by
      rw [ht]; push_cast; ring
    rcases key t with hk | hk
    · exact Or.inl (by rw [hx, hk, zero_add])
    · exact Or.inr (Or.inl (by rw [hx, hk]))
  · have hm : m = 2 ^ (j + 1) * t - 1 := by omega
    have hx : ((2 * m + 1 : ℤ) : ZMod (2 ^ (j + 3))) =
        2 ^ (j + 2) * (t : ZMod (2 ^ (j + 3))) - 1 := by
      rw [hm]; push_cast; ring
    rcases key t with hk | hk
    · exact Or.inr (Or.inr (Or.inl (by rw [hx, hk, zero_sub])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hx, hk])))

theorem sq_two_pow (j : ℕ) : sq (2 ^ (j + 3)) = 4 := by
  have hn : 2 ^ (j + 3) = 2 ^ (j + 2) * 2 := pow_succ 2 (j + 2)
  have h4 : 4 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ j + 2)
  -- the four classes, as casts of natural numbers below the modulus
  have cast_ne : ∀ a b : ℕ, a < 2 ^ (j + 3) → b < 2 ^ (j + 3) → a ≠ b →
      (a : ZMod (2 ^ (j + 3))) ≠ b := by
    intro a b ha hb hab h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    exact hab this
  have e1 : (1 : ZMod (2 ^ (j + 3))) = ((1 : ℕ) : ZMod (2 ^ (j + 3))) := by simp
  have e2 : (2 ^ (j + 2) + 1 : ZMod (2 ^ (j + 3))) = ((2 ^ (j + 2) + 1 : ℕ) : ZMod (2 ^ (j + 3))) := by
    push_cast; rfl
  have e3 : (-1 : ZMod (2 ^ (j + 3))) = ((2 ^ (j + 3) - 1 : ℕ) : ZMod (2 ^ (j + 3))) := by
    rw [Nat.cast_sub Nat.one_le_two_pow, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have e4 : (2 ^ (j + 2) - 1 : ZMod (2 ^ (j + 3))) = ((2 ^ (j + 2) - 1 : ℕ) : ZMod (2 ^ (j + 3))) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  have hset : {x : ZMod (2 ^ (j + 3)) | x ^ 2 = 1} =
      ({1, 2 ^ (j + 2) + 1, -1, 2 ^ (j + 2) - 1} : Finset (ZMod (2 ^ (j + 3)))) := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sols_two_pow j x
  have hcard : ({1, 2 ^ (j + 2) + 1, -1, 2 ^ (j + 2) - 1} :
      Finset (ZMod (2 ^ (j + 3)))).card = 4 := by
    rw [e2, e4, e3, e1]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · rw [Finset.mem_singleton]
      exact cast_ne _ _ (by omega) (by omega) (by omega)
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cast_ne _ _ (by omega) (by omega) (by omega),
        cast_ne _ _ (by omega) (by omega) (by omega)⟩
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨cast_ne _ _ (by omega) (by omega) (by omega),
        cast_ne _ _ (by omega) (by omega) (by omega),
        cast_ne _ _ (by omega) (by omega) (by omega)⟩
  show Nat.card ({x : ZMod (2 ^ (j + 3)) | x ^ 2 = 1} : Set (ZMod (2 ^ (j + 3)))) = 4
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, hcard]

theorem sq_mul (m n : ℕ) (h : m.Coprime n) : sq (m * n) = sq m * sq n := by
  unfold sq
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  refine Nat.card_congr ((e.toEquiv.subtypeEquiv (q := fun y => y ^ 2 = 1) fun x => ?_).trans
    ((Equiv.subtypeEquivRight fun y => ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a ^ 2 = 1)
        (q := fun b : ZMod n => b ^ 2 = 1))))
  · show x ^ 2 = 1 ↔ (e x) ^ 2 = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff]
  · rw [Prod.ext_iff]; rfl

theorem sq_small : sq 1 = 1 ∧ sq 2 = 1 ∧ sq 4 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold sq; rw [Nat.card_eq_fintype_card]; decide)

theorem sq_odd (m : ℕ) : Odd m → sq m = 2 ^ m.primeFactors.card := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.2 ((Nat.even_pow).2 ⟨even_two, hk.ne'⟩)) hodd
    rw [sq_odd_prime_pow p k hp hp2 hk, Nat.primeFactors_prime_pow hk.ne' hp,
      Finset.card_singleton, pow_one]
  | zero => intro h; simp at h
  | one => intro _; rw [sq_small.1]; simp
  | coprime a b _ _ hab iha ihb =>
    intro hodd
    rw [Nat.odd_mul] at hodd
    rw [sq_mul a b hab, iha hodd.1, ihb hodd.2, hab.primeFactors_mul,
      Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]

theorem sq_formula (a m : ℕ) (hm : Odd m) : sq (2 ^ a * m) = 2 ^ m.primeFactors.card * sq (2 ^ a) := by
  have hc : (2 ^ a).Coprime m := Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
  rw [sq_mul _ _ hc, sq_odd m hm, mul_comm]

theorem sq_two_pow_le (a : ℕ) : 1 ≤ sq (2 ^ a) ∧ (sq (2 ^ a) ≤ 2 ↔ a ≤ 2) ∧
    (sq (2 ^ a) ≤ 1 ↔ a ≤ 1) := by
  match a with
  | 0 => rw [pow_zero, sq_small.1]; omega
  | 1 => rw [pow_one, sq_small.2.1]; omega
  | 2 => rw [show 2 ^ 2 = 4 by norm_num, sq_small.2.2]; omega
  | j + 3 => rw [sq_two_pow]; omega

theorem sq_le_two_iff (n : ℕ) (hn : 1 ≤ n) : sq n ≤ 2 ↔
    n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k) := by
  constructor
  · intro h
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    rw [sq_formula a m hm] at h
    obtain ⟨h1, h2, h3⟩ := sq_two_pow_le a
    have hr : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 := by
      by_contra hc
      have : 2 ^ 2 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul this h1
      omega
    rcases hr with hr | hr
    · have hm1 : m = 1 := by
        rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hr
        rcases hr with rfl | rfl
        · simp at hm
        · rfl
      rw [hr, pow_zero, one_mul] at h
      have ha := h2.1 h
      have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [hm1]
    · rw [hr, pow_one] at h
      have ha := h3.1 (by omega)
      obtain ⟨p, k, hp, hk, hpk⟩ := isPrimePow_iff_card_primeFactors_eq_one.2 hr
      have hp' : p.Prime := Nat.prime_iff.2 hp
      have hodd : Odd p := by
        rw [← hpk] at hm
        exact (Nat.odd_pow_iff hk.ne').1 hm
      refine Or.inr (Or.inr (Or.inr ⟨p, k, hp', hodd, hk, ?_⟩))
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · left; rw [pow_zero, one_mul, hpk]
      · right; rw [pow_one, hpk]
  · rintro (rfl | rfl | rfl | ⟨p, k, hp, hodd, hk, h | h⟩)
    · rw [sq_small.1]; omega
    · rw [sq_small.2.1]; omega
    · rw [sq_small.2.2]
    · have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.2 even_two) hodd
      rw [h, sq_odd_prime_pow p k hp hp2 hk]
    · have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.2 even_two) hodd
      rw [h, sq_mul 2 _ (Nat.coprime_two_left.2 hodd.pow), sq_small.2.1,
        sq_odd_prime_pow p k hp hp2 hk]

theorem sq_units (n : ℕ) : Nat.card {u : (ZMod n)ˣ // u ^ 2 = 1} = sq n := by
  unfold sq
  have hu : ∀ x : ZMod n, x ^ 2 = 1 → x * x = 1 := fun x h => by rwa [pow_two] at h
  refine Nat.card_congr
    { toFun := fun u => ⟨(u.1 : ZMod n), by rw [← Units.val_pow_eq_pow_val, u.2, Units.val_one]⟩
      invFun := fun x => ⟨⟨x.1, x.1, hu _ x.2, hu _ x.2⟩, Units.ext (by
        rw [Units.val_pow_eq_pow_val]; exact x.2)⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun x => rfl }

/-- `x.grp.foundations.cyclic-by-counting.18.solution`. -/
theorem squareRootsOfOne :
    -- (a)
    ((∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧ sq 8 = 4) ∧
    ((∀ x : ZMod 12, x ^ 2 = 1 ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11) ∧ sq 12 = 4) ∧
    ((∀ x : ZMod 15, x ^ 2 = 1 ↔ x = 1 ∨ x = 4 ∨ x = 11 ∨ x = 14) ∧ sq 15 = 4) ∧
    ((∀ x : ZMod 24, x ^ 2 = 1 ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 19 ∨
      x = 23) ∧ sq 24 = 8) ∧
    -- (b)
    (∀ p k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
      sq (p ^ k) = 2 ∧ ∀ x : ZMod (p ^ k), x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧
    (sq 2 = 1 ∧ sq 4 = 2 ∧ ∀ k : ℕ, 3 ≤ k → sq (2 ^ k) = 4 ∧
      ∀ x : ZMod (2 ^ k), x ^ 2 = 1 ↔
        x = 1 ∨ x = 2 ^ (k - 1) + 1 ∨ x = -1 ∨ x = 2 ^ (k - 1) - 1) ∧
    -- (c)
    (sq 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → sq (m * n) = sq m * sq n) ∧
      (∀ a m : ℕ, Odd m → sq (2 ^ a * m) = 2 ^ m.primeFactors.card * sq (2 ^ a))) ∧
    -- (d)
    ((∀ n : ℕ, 1 ≤ n → (sq n ≤ 2 ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k))) ∧
      (∀ n : ℕ, 1 ≤ n → Nat.card {u : (ZMod n)ˣ // u ^ 2 = 1} = sq n) ∧
      (∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ sq n ≤ 2))) := by
  have card : ∀ (n : ℕ) [NeZero n], sq n = (Finset.univ.filter fun x : ZMod n => x ^ 2 = 1).card := by
    intro n _
    unfold sq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨⟨by decide, by rw [card]; decide⟩, ⟨by decide, by rw [card]; decide⟩,
    ⟨by decide, by rw [card]; decide⟩, ⟨by decide, by rw [card]; decide⟩, ?_,
    ⟨sq_small.2.1, sq_small.2.2, ?_⟩, ⟨sq_small.1, sq_mul, sq_formula⟩,
    ⟨sq_le_two_iff, fun n _ => sq_units n, ?_⟩⟩
  · intro p k hp hp2 hk
    exact ⟨sq_odd_prime_pow p k hp hp2 hk, sols_odd_prime_pow p k hp hp2⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    exact ⟨sq_two_pow j, sols_two_pow j⟩
  · intro n hn
    rw [ZMod.isCyclic_units_iff, sq_le_two_iff n hn]
    constructor
    · rintro (h | h | h | h | ⟨p, m, hp, hodd, hm, h⟩)
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨p, m, hp, hodd, hm, h⟩))
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### Exercise 20: primitive roots modulo `p ^ 2` -/

theorem add_pow_of_sq_zero {R : Type*} [CommRing R] (x y : R) (hy : y ^ 2 = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n : R) + 1) * x ^ n * hy

theorem orderOf_dichotomy (p : ℕ) (hp : p.Prime) (u : ℤ) (hu : orderOf (u : ZMod p) = p - 1) :
    (orderOf (u : ZMod (p ^ 2)) = p - 1 ∨ orderOf (u : ZMod (p ^ 2)) = p * (p - 1)) ∧
    (orderOf (u : ZMod (p ^ 2)) = p - 1 ↔ (u : ZMod (p ^ 2)) ^ (p - 1) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  let f := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hf : f (u : ZMod (p ^ 2)) = (u : ZMod p) := map_intCast f u
  have h1 : p - 1 ∣ orderOf (u : ZMod (p ^ 2)) := by
    have := orderOf_map_dvd (f : ZMod (p ^ 2) →* ZMod p) (u : ZMod (p ^ 2))
    rwa [MonoidHom.coe_ofClass, hf, hu] at this
  have hunit : IsUnit (u : ZMod (p ^ 2)) := by
    have hcop : IsCoprime u ((p ^ 2 : ℕ) : ℤ) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      have hnd : ¬ (p : ℤ) ∣ u := by
        intro h
        have h0 : (u : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).2 h
        have h2 := pow_orderOf_eq_one (u : ZMod p)
        rw [hu, h0, zero_pow hp1.ne'] at h2
        exact zero_ne_one h2
      rw [Nat.cast_pow]
      exact (((hpz.coprime_iff_not_dvd).2 hnd).symm).pow_right
    obtain ⟨a, b, hab⟩ := hcop
    refine IsUnit.of_mul_eq_one (a : ZMod (p ^ 2)) ?_
    have := congrArg (fun z : ℤ => (z : ZMod (p ^ 2))) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one] at this
    rwa [mul_comm]
  have h2 : orderOf (u : ZMod (p ^ 2)) ∣ p * (p - 1) := by
    obtain ⟨w, hw⟩ := hunit
    rw [← hw, orderOf_units]
    have h3 := ZMod.pow_totient w
    rw [Nat.totient_prime_pow hp two_pos] at h3
    exact orderOf_dvd_of_pow_eq_one (by simpa using h3)
  have h3 : orderOf (u : ZMod (p ^ 2)) = p - 1 ∨ orderOf (u : ZMod (p ^ 2)) = p * (p - 1) := by
    obtain ⟨s, hs⟩ := h1
    rw [hs, mul_comm p] at h2
    have h4 : s ∣ p := Nat.dvd_of_mul_dvd_mul_left hp1 h2
    rcases (Nat.dvd_prime hp).1 h4 with rfl | rfl
    · left; rw [hs, mul_one]
    · right; rw [hs, mul_comm]
  refine ⟨h3, fun h => h ▸ pow_orderOf_eq_one _, fun h => ?_⟩
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h) h1

theorem unique_lift (p : ℕ) (hp : p.Prime) (g : ℤ) (hg : orderOf (g : ZMod p) = p - 1) :
    ∃! j : ℕ, j < p ∧ ((g + j * p : ℤ) : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hg1 : (g : ZMod p) ^ (p - 1) = 1 := hg ▸ pow_orderOf_eq_one _
  have hg1' : (((g ^ (p - 1) - 1 : ℤ)) : ZMod p) = 0 := by push_cast; rw [hg1, sub_self]
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hg1'
  have ha' : g ^ (p - 1) = 1 + p * a := by omega
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by omega⟩
  have hgn : (g : ZMod p) ^ (n + 1) = 1 := hn ▸ hg1
  have key : ∀ j : ℕ, ((g + j * p : ℤ) : ZMod (p ^ 2)) ^ (p - 1) = 1 ↔
      (j : ZMod p) = (a : ZMod p) * g := by
    intro j
    have hy : (((j : ℤ) * p : ℤ) : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨(j : ℤ) ^ 2, by push_cast; ring⟩
    have e1 : ((g + j * p : ℤ) : ZMod (p ^ 2)) ^ (p - 1) - 1 =
        (((p : ℤ) * (a + (n + 1) * g ^ n * j) : ℤ) : ZMod (p ^ 2)) := by
      rw [Int.cast_add, hn, add_pow_of_sq_zero _ _ hy]
      have : (g : ZMod (p ^ 2)) ^ (n + 1) = ((1 + p * a : ℤ) : ZMod (p ^ 2)) := by
        rw [← Int.cast_pow, ← hn, ha']
      rw [this]
      push_cast
      ring
    rw [← sub_eq_zero, e1, ZMod.intCast_zmod_eq_zero_iff_dvd,
      show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p by push_cast; ring,
      mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hn1 : ((n : ZMod p) + 1) = -1 := by
      have : (((n + 1) + 1 : ℕ) : ZMod p) = 0 := by
        rw [show n + 1 + 1 = p by omega, ZMod.natCast_self]
      push_cast at this
      linear_combination this
    push_cast
    rw [hn1]
    constructor
    · intro h
      linear_combination (-(g : ZMod p)) * h - (j : ZMod p) * hgn
    · intro h
      rw [h]
      linear_combination (-(a : ZMod p)) * hgn
  refine ⟨((a : ZMod p) * g).val, ⟨ZMod.val_lt _, (key _).2 (ZMod.natCast_zmod_val _)⟩, ?_⟩
  rintro j ⟨hj, h⟩
  rw [← (key j).1 h, ZMod.val_natCast_of_lt hj]

theorem cast_lift (p : ℕ) (g : ℤ) (j : ℕ) : ((g + j * p : ℤ) : ZMod p) = (g : ZMod p) := by
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]

theorem orderOf_of {M : Type*} [Monoid M] (x : M) (n : ℕ) (hn : 0 < n) (h1 : x ^ n = 1)
    (h2 : ∀ m < n, 0 < m → x ^ m ≠ 1) : orderOf x = n :=
  (orderOf_eq_iff hn).2 ⟨h1, h2⟩

set_option maxRecDepth 20000 in
theorem lifts_below_100 : ∀ p ∈ Finset.range 100, ∀ g ∈ Finset.range p, p.Prime → 1 < g →
    ((∀ m ∈ Finset.range (p - 1), 0 < m → g ^ m % p ≠ 1) ∧ g ^ (p - 1) % (p ^ 2) = 1 ↔
      (p, g) ∈ [(29, 14), (37, 18), (43, 19), (71, 11)]) := by
  decide +kernel

theorem castPow_one_iff (n g m : ℕ) (hn : 1 < n) : ((g : ℤ) : ZMod n) ^ m = 1 ↔ g ^ m % n = 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  rw [Int.cast_natCast, ← Nat.cast_pow]
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  · intro h
    apply ZMod.val_injective
    rwa [ZMod.val_natCast, ZMod.val_one]

/-- `x.grp.foundations.cyclic-by-counting.20.solution`. -/
theorem liftsOfPrimitiveRoots :
    -- (a)
    ([2, 7, 12, 17, 22].map (fun g : ZMod 25 => orderOf g) = [20, 4, 20, 20, 20] ∧
      [2, 5, 8].map (fun g : ZMod 9 => orderOf g) = [6, 6, 2] ∧
      [3, 10, 17, 24, 31, 38, 45].map (fun g : ZMod 49 => orderOf g) =
        [42, 42, 42, 42, 6, 42, 42]) ∧
    -- (b), (c), (d)
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∀ u : ℤ, orderOf (u : ZMod p) = p - 1 →
        (orderOf (u : ZMod (p ^ 2)) = p - 1 ∨ orderOf (u : ZMod (p ^ 2)) = p * (p - 1)) ∧
        (orderOf (u : ZMod (p ^ 2)) = p - 1 ↔ (u : ZMod (p ^ 2)) ^ (p - 1) = 1)) ∧
      (∀ g : ℤ, orderOf (g : ZMod p) = p - 1 →
        (∀ j : ℕ, orderOf ((g + j * p : ℤ) : ZMod p) = p - 1) ∧
        (∃! j : ℕ, j < p ∧ orderOf ((g + j * p : ℤ) : ZMod (p ^ 2)) = p - 1) ∧
        ((Finset.range p).filter fun j : ℕ =>
          orderOf ((g + j * p : ℤ) : ZMod (p ^ 2)) = p * (p - 1)).card = p - 1 ∧
        (orderOf (g : ZMod (p ^ 2)) ≠ p * (p - 1) →
          orderOf ((g + p : ℤ) : ZMod (p ^ 2)) = p * (p - 1))) ∧
      IsCyclic (ZMod (p ^ 2))ˣ ∧
      Nat.totient (p * (p - 1)) = (p - 1) * Nat.totient (p - 1) ∧
      Nat.card {w : (ZMod (p ^ 2))ˣ // orderOf w = p * (p - 1)} = (p - 1) * Nat.totient (p - 1) ∧
      Nat.card {w : (ZMod p)ˣ // orderOf w = p - 1} = Nat.totient (p - 1) ∧
      (∀ k : ℕ, IsCyclic (ZMod (p ^ k))ˣ)) ∧
    -- the data and the further remarks
    ((7 : ℕ) ^ 4 = 96 * 25 + 1 ∧ orderOf (8 : ZMod 9) = 2 ∧ orderOf (31 : ZMod 49) = 6) ∧
    (∀ p < 100, ∀ g < p, p.Prime → 1 < g →
      (orderOf (g : ZMod p) = p - 1 ∧ orderOf (g : ZMod (p ^ 2)) ≠ p * (p - 1) ↔
        (p, g) ∈ [(29, 14), (37, 18), (43, 19), (71, 11)])) ∧
    (orderOf (3 : ZMod 4) = 2 ∧ Nat.card (ZMod 4)ˣ = 2 ∧ IsCyclic (ZMod 4)ˣ ∧
      ¬ IsCyclic (ZMod 8)ˣ) := by
  have o25 : [2, 7, 12, 17, 22].map (fun g : ZMod 25 => orderOf g) = [20, 4, 20, 20, 20] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact orderOf_of _ _ (by norm_num) (by decide) (by decide)
  have o9 : [2, 5, 8].map (fun g : ZMod 9 => orderOf g) = [6, 6, 2] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> exact orderOf_of _ _ (by norm_num) (by decide) (by decide)
  have o49 : [3, 10, 17, 24, 31, 38, 45].map (fun g : ZMod 49 => orderOf g) =
      [42, 42, 42, 42, 6, 42, 42] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact orderOf_of _ _ (by norm_num) (by decide) (by decide)
  refine ⟨⟨o25, o9, o49⟩, ?_, ⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have h2le := hp.two_le
    have hcyc : ∀ k : ℕ, IsCyclic (ZMod (p ^ k))ˣ :=
      fun k => ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    have hne : p - 1 ≠ p * (p - 1) := by
      have h1 : 2 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ h2le
      omega
    have hcop : p.Coprime (p - 1) := by
      rw [Nat.coprime_self_sub_right (by omega)]
      exact Nat.coprime_one_right p
    have htot : Nat.totient (p * (p - 1)) = (p - 1) * Nat.totient (p - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    have hcard2 : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp two_pos]
      simp
    refine ⟨orderOf_dichotomy p hp, ?_, hcyc 2, htot, ?_, ?_, hcyc⟩
    · intro g hg
      have hlift : ∀ j : ℕ, orderOf ((g + j * p : ℤ) : ZMod p) = p - 1 :=
        fun j => by rw [cast_lift]; exact hg
      have huniq : ∃! j : ℕ, j < p ∧ orderOf ((g + j * p : ℤ) : ZMod (p ^ 2)) = p - 1 := by
        obtain ⟨j, hj, hu⟩ := unique_lift p hp g hg
        refine ⟨j, ⟨hj.1, (orderOf_dichotomy p hp _ (hlift j)).2.2 hj.2⟩, fun i hi => ?_⟩
        exact hu i ⟨hi.1, (orderOf_dichotomy p hp _ (hlift i)).2.1 hi.2⟩
      refine ⟨hlift, huniq, ?_, ?_⟩
      · obtain ⟨j, hj, hu⟩ := huniq
        have : ((Finset.range p).filter fun i : ℕ =>
            orderOf ((g + i * p : ℤ) : ZMod (p ^ 2)) = p * (p - 1)) = (Finset.range p).erase j := by
          ext i
          rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
          constructor
          · rintro ⟨hi, h⟩
            refine ⟨fun e => ?_, hi⟩
            rw [e, hj.2] at h
            exact hne h
          · rintro ⟨hij, hi⟩
            refine ⟨hi, ?_⟩
            rcases (orderOf_dichotomy p hp _ (hlift i)).1 with h | h
            · exact absurd (hu i ⟨hi, h⟩) hij
            · exact h
        rw [this, Finset.card_erase_of_mem (Finset.mem_range.2 hj.1), Finset.card_range]
      · intro hng
        have h0 : orderOf (g : ZMod (p ^ 2)) = p - 1 :=
          (orderOf_dichotomy p hp g hg).1.resolve_right hng
        have h1 : orderOf ((g + p : ℤ) : ZMod p) = p - 1 := by
          simpa using hlift 1
        rcases (orderOf_dichotomy p hp _ h1).1 with h | h
        · exfalso
          obtain ⟨j, _, hu⟩ := huniq
          have e0 := hu 0 ⟨hp.pos, by simpa using h0⟩
          have e1 := hu 1 ⟨hp.one_lt, by simpa using h⟩
          omega
        · exact h
    · have := hcyc 2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← htot]
      exact IsCyclic.card_orderOf_eq_totient (by rw [hcard2])
    · have hc := hcyc 1
      rw [pow_one] at hc
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_orderOf_eq_totient (by rw [ZMod.card_units])
  · exact orderOf_of _ _ (by norm_num) (by decide) (by decide)
  · exact orderOf_of _ _ (by norm_num) (by decide) (by decide)
  · intro p hp100 g hg hp hg1
    have : Fact p.Prime := ⟨hp⟩
    have h2le := hp.two_le
    rw [← lifts_below_100 p (Finset.mem_range.2 hp100) g (Finset.mem_range.2 hg) hp hg1]
    simp only [Finset.mem_range]
    have hp1 : 0 < p - 1 := by omega
    have hA : orderOf ((g : ℤ) : ZMod p) = p - 1 ↔ ∀ m < p - 1, 0 < m → g ^ m % p ≠ 1 := by
      rw [orderOf_eq_iff hp1]
      constructor
      · intro h m hm hm0 he
        exact h.2 m hm hm0 ((castPow_one_iff p g m hp.one_lt).2 he)
      · intro h
        refine ⟨?_, fun m hm hm0 he => h m hm hm0 ((castPow_one_iff p g m hp.one_lt).1 he)⟩
        rw [Int.cast_natCast]
        apply ZMod.pow_card_sub_one_eq_one
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    rw [← Int.cast_natCast (R := ZMod p), ← Int.cast_natCast (R := ZMod (p ^ 2)), hA]
    refine and_congr_right fun h => ?_
    have hu := hA.2 h
    obtain ⟨h1, h2⟩ := orderOf_dichotomy p hp g hu
    have hne : p - 1 ≠ p * (p - 1) := by
      have h1 : 2 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right _ h2le
      omega
    have hpp : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    rw [← castPow_one_iff (p ^ 2) g (p - 1) hpp, ← h2]
    exact ⟨fun h => h1.resolve_right h, fun h => h ▸ hne⟩
  · refine ⟨orderOf_of _ _ (by norm_num) (by decide) (by decide), ?_, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [ZMod.isCyclic_units_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have h := ZMod.isCyclic_units_two_pow_iff 3
      norm_num at h
      exact h

/-! ### Exercise 21 -/

theorem powersNearOne (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (hj : 1 ≤ j) (u a : ℤ)
    (h : u ≡ 1 + a * p ^ j [ZMOD p ^ (j + 1)]) :
    u ^ p ≡ 1 + a * p ^ (j + 1) [ZMOD p ^ (j + 2)] := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨c, hc⟩ := h.symm.dvd
  set b : ℤ := a + p * c with hb
  have hu : u = 1 + b * p ^ j := by rw [hb]; rw [pow_succ] at hc; linear_combination hc
  -- the sum `1 + u + ... + u ^ (p - 1)` is `p` modulo `p ^ (j + 1)`
  have hS : (p : ℤ) ^ (j + 1) ∣ (∑ i ∈ Finset.range p, u ^ i) - p := by
    have hsq : ∀ i : ℕ, ((b * p ^ j) ^ 2 : ℤ) ∣ u ^ i - (1 + i * (b * p ^ j)) := by
      intro i
      rw [hu]
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨d * (1 + b * p ^ j) + i, ?_⟩
        rw [pow_succ]
        push_cast
        linear_combination (1 + b * (p : ℤ) ^ j) * hd
    have h1 : (p : ℤ) ^ (j + 1) ∣ ∑ i ∈ Finset.range p, (u ^ i - (1 + i * (b * p ^ j))) := by
      refine Finset.dvd_sum fun i _ => dvd_trans ?_ (hsq i)
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have h2 : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
      have h3 : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) := Finset.sum_range_id_mul_two p
      have h4 : p ∣ (∑ i ∈ Finset.range p, i) * 2 := h3 ▸ dvd_mul_right _ _
      have h5 : p ∣ ∑ i ∈ Finset.range p, i := by
        rcases (Nat.Prime.dvd_mul hp).1 h4 with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
      rw [← Nat.cast_sum]
      exact_mod_cast h5
    have h6 : (p : ℤ) ^ (j + 1) ∣ (∑ i ∈ Finset.range p, (i : ℤ)) * (b * p ^ j) := by
      rw [pow_succ']
      exact mul_dvd_mul h2 (dvd_mul_left _ _)
    have h7 : ∑ i ∈ Finset.range p, (u ^ i - (1 + i * (b * p ^ j))) =
        (∑ i ∈ Finset.range p, u ^ i) - p - (∑ i ∈ Finset.range p, (i : ℤ)) * (b * p ^ j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      simp
      ring
    rw [h7] at h1
    have := dvd_add h1 h6
    rwa [sub_add_cancel] at this
  obtain ⟨t, ht⟩ := hS
  have hgeom := geom_sum_mul u p
  have hy : u - 1 = b * p ^ j := by omega
  have hS' : ∑ i ∈ Finset.range p, u ^ i = p + p ^ (j + 1) * t := by omega
  rw [hS', hy] at hgeom
  symm
  rw [Int.modEq_iff_dvd]
  have e : u ^ p - (1 + a * p ^ (j + 1)) =
      (p : ℤ) ^ (j + 2) * c + b * t * ((p : ℤ) ^ (j + 1) * p ^ j) := by
    have : u ^ p = 1 + (p + p ^ (j + 1) * t) * (b * p ^ j) := by omega
    rw [this, hb]
    ring
  rw [e]
  refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ _)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

/-- `x.grp.foundations.cyclic-by-counting.21.solution`. -/
theorem unitsModOddPrimePower :
    -- (a)
    (∀ p k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
      IsCyclic (ZMod (p ^ k))ˣ ∧ Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1)) ∧
    -- one integer for every `k`, with the congruences of step 3
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ g a : ℤ, ¬ (p : ℤ) ∣ a ∧ orderOf (g : ZMod p) = p - 1 ∧
      g ^ (p - 1) = 1 + a * p ∧
      (∀ m : ℕ, g ^ ((p - 1) * p ^ m) ≡ 1 + a * p ^ (m + 1) [ZMOD p ^ (m + 2)]) ∧
      (∀ k : ℕ, 1 ≤ k → orderOf (g : ZMod (p ^ k)) = p ^ (k - 1) * (p - 1))) ∧
    -- step 2
    (∀ p j : ℕ, p.Prime → p ≠ 2 → 1 ≤ j → ∀ u a : ℤ, u ≡ 1 + a * p ^ j [ZMOD p ^ (j + 1)] →
      u ^ p ≡ 1 + a * p ^ (j + 1) [ZMOD p ^ (j + 2)]) ∧
    -- (b)
    (((3 : ℤ) ^ (2 - 1) = 1 + 1 * 2 ∧ ¬ (2 : ℤ) ∣ 1) ∧
      ((3 : ℤ) ≡ 1 + 1 * 2 ^ 1 [ZMOD 2 ^ (1 + 1)] ∧
        ¬ ((3 : ℤ) ^ 2 ≡ 1 + 1 * 2 ^ (1 + 1) [ZMOD 2 ^ (1 + 2)]) ∧
        (3 : ℤ) ^ 2 ≡ 1 [ZMOD 8]) ∧
      (∀ b : ℤ, (8 : ℤ) ∣ b ^ 2 * 4 ↔ (2 : ℤ) ∣ b) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ u a : ℤ, u ≡ 1 + a * 2 ^ j [ZMOD 2 ^ (j + 1)] →
        u ^ 2 ≡ 1 + a * 2 ^ (j + 1) [ZMOD 2 ^ (j + 2)]) ∧
      (∀ k : ℕ, 3 ≤ k → orderOf (5 : ZMod (2 ^ k)) = 2 ^ (k - 2) ∧
        Nat.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) ∧ ¬ IsCyclic (ZMod (2 ^ k))ˣ ∧
        ∀ w : (ZMod (2 ^ k))ˣ, orderOf w ≤ 2 ^ (k - 2)) ∧
      ¬ IsCyclic (ZMod 8)ˣ) := by
  have h8 : ¬ IsCyclic (ZMod 8)ˣ := liftsOfPrimitiveRoots.2.2.2.2.2.2.2
  have hcard : ∀ p k : ℕ, p.Prime → 1 ≤ k → Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
    intro p k hp hk
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk]
  refine ⟨fun p k hp hp2 hk => ⟨ZMod.isCyclic_units_of_prime_pow p hp hp2 k, hcard p k hp hk⟩, ?_,
    fun p j hp hp2 hj u a h => powersNearOne p hp hp2 j hj u a h,
    ⟨by norm_num, by norm_num⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, h8⟩
  · intro p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have h2le := hp.two_le
    have hp1 : 0 < p - 1 := by omega
    obtain ⟨w, hw⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hw
    obtain ⟨g0, hg0⟩ := ZMod.intCast_surjective (w : ZMod p)
    have hg0' : orderOf (g0 : ZMod p) = p - 1 := by rw [hg0, orderOf_units, hw]
    -- a lift whose `p - 1` power is not `1` modulo `p ^ 2`
    obtain ⟨j, hj, hbad⟩ : ∃ j : ℕ, j < p ∧ ((g0 + j * p : ℤ) : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
      obtain ⟨i, _, hu⟩ := unique_lift p hp g0 hg0'
      by_contra hc
      push Not at hc
      have e0 := hu 0 ⟨by omega, hc 0 (by omega)⟩
      have e1 := hu 1 ⟨by omega, hc 1 (by omega)⟩
      omega
    set g : ℤ := g0 + j * p with hg
    have hgp : orderOf (g : ZMod p) = p - 1 := by rw [hg, cast_lift]; exact hg0'
    have hg1 : (((g ^ (p - 1) - 1 : ℤ)) : ZMod p) = 0 := by
      push_cast
      rw [← hgp, pow_orderOf_eq_one, sub_self]
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hg1
    have ha' : g ^ (p - 1) = 1 + a * p := by rw [mul_comm a]; omega
    have hpa : ¬ (p : ℤ) ∣ a := by
      rintro ⟨d, hd⟩
      apply hbad
      have h0 : (((g ^ (p - 1) - 1 : ℤ)) : ZMod (p ^ 2)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ha, hd]
        exact ⟨d, by push_cast; ring⟩
      rwa [Int.cast_sub, Int.cast_pow, Int.cast_one, sub_eq_zero] at h0
    refine ⟨g, a, hpa, hgp, ha', ?_, ?_⟩
    · intro m
      induction m with
      | zero =>
        rw [pow_zero, mul_one, ha', zero_add, pow_one]
      | succ m ih =>
        have := powersNearOne p hp hp2 (m + 1) (by omega) _ a ih
        rw [← pow_mul, mul_assoc, ← pow_succ] at this
        exact this
    · intro k hk
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hpow : orderOf ((g : ZMod (p ^ (n + 1))) ^ (p - 1)) = p ^ n := by
        have e : (g : ZMod (p ^ (n + 1))) ^ (p - 1) = 1 + p * (a : ZMod (p ^ (n + 1))) := by
          rw [← Int.cast_pow, ha']; push_cast; ring
        rw [e]
        exact ZMod.orderOf_one_add_mul_prime hp hp2 a hpa n
      have hdvd : p - 1 ∣ orderOf (g : ZMod (p ^ (n + 1))) := by
        let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p)
        have := orderOf_map_dvd (f : ZMod (p ^ (n + 1)) →* ZMod p) (g : ZMod (p ^ (n + 1)))
        rwa [MonoidHom.coe_ofClass, map_intCast, hgp] at this
      rw [orderOf_pow' _ hp1.ne', Nat.gcd_eq_right hdvd] at hpow
      rw [← hpow, Nat.div_mul_cancel hdvd]
  · intro b
    have e : (8 : ℤ) ∣ b ^ 2 * 4 ↔ (2 : ℤ) ∣ b ^ 2 := by omega
    rw [e]
    exact ⟨Int.prime_two.dvd_of_dvd_pow, fun h => dvd_pow h two_ne_zero⟩
  · intro j hj u a h
    obtain ⟨c, hc⟩ := h.symm.dvd
    have hu : u = 1 + (a + 2 * c) * 2 ^ j := by rw [pow_succ] at hc; linear_combination hc
    symm
    rw [Int.modEq_iff_dvd]
    have e : u ^ 2 - (1 + a * 2 ^ (j + 1)) =
        2 ^ (j + 2) * c + (a + 2 * c) ^ 2 * (2 ^ j * 2 ^ j) := by
      rw [hu]; ring
    rw [e]
    refine dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ?_ _)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  · intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
    have hc : Nat.card (ZMod (2 ^ (n + 3)))ˣ = 2 ^ (n + 2) := by
      rw [hcard 2 (n + 3) Nat.prime_two (by omega)]
      simp
    have hnc : ¬ IsCyclic (ZMod (2 ^ (n + 3)))ˣ := by
      rw [ZMod.isCyclic_units_two_pow_iff]; omega
    refine ⟨?_, hc, hnc, fun w => ?_⟩
    · exact ZMod.orderOf_five (n + 1)
    · show orderOf w ≤ 2 ^ (n + 1)
      have h1 : orderOf w ∣ 2 ^ (n + 2) := hc ▸ orderOf_dvd_natCard w
      obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
      rw [he]
      apply Nat.pow_le_pow_right (by norm_num)
      by_contra hcon
      have : i = n + 2 := by omega
      exact hnc (isCyclic_of_orderOf_eq_card w (by rw [he, this, hc]))

end Arche.Lessons.Sol.L1.B14
