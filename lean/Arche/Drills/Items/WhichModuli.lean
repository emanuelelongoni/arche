import Mathlib

/-! Certificates for the fixed drills of `dev.grp.homs.cyclic-unit-groups.which-moduli`. Residues
modulo `n` are the elements of `ZMod n`, and the units modulo `n` are the group `(ZMod n)ˣ`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhichModuli

/-- `count-the-units`: there are `40`, `36`, `400` and `54` units modulo `100`, `63`, `1000` and
`162`. For a prime `p` and `e ≥ 1` there are `p^(e-1)(p - 1)` units modulo `p^e`, and the numbers of
units multiply when the moduli have no common divisor except `1`; the numbers of the two parts are
those of the explanation. -/
theorem count_the_units :
    Nat.card (ZMod 100)ˣ = 40 ∧ Nat.card (ZMod 63)ˣ = 36 ∧ Nat.card (ZMod 1000)ˣ = 400 ∧
    Nat.card (ZMod 162)ˣ = 54 ∧
    (∀ p e : ℕ, p.Prime → 1 ≤ e → Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1)) ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m.Coprime n →
      Nat.card (ZMod (m * n))ˣ = Nat.card (ZMod m)ˣ * Nat.card (ZMod n)ˣ) ∧
    (Nat.card (ZMod 4)ˣ = 2 ∧ Nat.card (ZMod 25)ˣ = 20) ∧
    (Nat.card (ZMod 9)ˣ = 6 ∧ Nat.card (ZMod 7)ˣ = 6) ∧
    (Nat.card (ZMod 8)ˣ = 4 ∧ Nat.card (ZMod 125)ˣ = 100) ∧
    (Nat.card (ZMod 2)ˣ = 1 ∧ Nat.card (ZMod 81)ˣ = 54) := by
  have c : ∀ n : ℕ, n ≠ 0 → Nat.card (ZMod n)ˣ = n.totient := fun n hn => by
    have : NeZero n := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have q : ∀ p e : ℕ, p.Prime → 1 ≤ e → Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) :=
    fun p e hp he => by rw [c _ (pow_ne_zero _ hp.ne_zero), Nat.totient_prime_pow hp he]
  have m : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m.Coprime n →
      Nat.card (ZMod (m * n))ˣ = Nat.card (ZMod m)ˣ * Nat.card (ZMod n)ˣ := fun m n hm hn h => by
    rw [c _ (mul_ne_zero hm hn), c _ hm, c _ hn, Nat.totient_mul h]
  have q4 : Nat.card (ZMod 4)ˣ = 2 := q 2 2 (by norm_num) (by norm_num)
  have q25 : Nat.card (ZMod 25)ˣ = 20 := q 5 2 (by norm_num) (by norm_num)
  have q9 : Nat.card (ZMod 9)ˣ = 6 := q 3 2 (by norm_num) (by norm_num)
  have q7 : Nat.card (ZMod 7)ˣ = 6 := q 7 1 (by norm_num) (by norm_num)
  have q8 : Nat.card (ZMod 8)ˣ = 4 := q 2 3 (by norm_num) (by norm_num)
  have q125 : Nat.card (ZMod 125)ˣ = 100 := q 5 3 (by norm_num) (by norm_num)
  have q2 : Nat.card (ZMod 2)ˣ = 1 := q 2 1 (by norm_num) (by norm_num)
  have q81 : Nat.card (ZMod 81)ˣ = 54 := q 3 4 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, q, m, ⟨q4, q25⟩, ⟨q9, q7⟩, ⟨q8, q125⟩, q2, q81⟩
  · have := m 4 25 (by norm_num) (by norm_num) (by norm_num); rwa [q4, q25] at this
  · have := m 9 7 (by norm_num) (by norm_num) (by norm_num); rwa [q9, q7] at this
  · have := m 8 125 (by norm_num) (by norm_num) (by norm_num); rwa [q8, q125] at this
  · have := m 2 81 (by norm_num) (by norm_num) (by norm_num); rwa [q2, q81] at this

/-- The number of residues modulo `n` with the square `1`. -/
noncomputable def roots (n : ℕ) : ℕ := Nat.card {x : ZMod n // x ^ 2 = 1}

/-- The choices are free: for moduli without a common divisor except `1` the numbers of solutions
of `x² = 1` multiply. -/
theorem roots_mul {m n : ℕ} (h : m.Coprime n) : roots (m * n) = roots m * roots n := by
  rw [roots, roots, roots, ← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  refine Nat.card_congr
    { toFun := fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), ?_⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by simp }
  · rw [← Prod.pow_fst, ← map_pow, x.2, map_one, Prod.fst_one]
  · rw [← Prod.pow_snd, ← map_pow, x.2, map_one, Prod.snd_one]
  · rw [← map_pow, Prod.pow_mk, y.1.2, y.2.2]; exact map_one e.symm

/-- Modulo a power of an odd prime only `1` and `-1` have the square `1`. -/
theorem roots_prime_pow {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 1 ≤ e) :
    (∀ x : ZMod (p ^ e), x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧ roots (p ^ e) = 2 := by
  have p3 : 2 < p := lt_of_le_of_ne hp.two_le h2.symm
  have big : 2 < p ^ e := p3.trans_le (Nat.le_self_pow (by omega) p)
  have : Fact (2 < p ^ e) := ⟨big⟩
  have : NeZero (p ^ e) := ⟨by omega⟩
  have ne : (-1 : ZMod (p ^ e)) ≠ 1 := ZMod.neg_one_ne_one
  have cyc : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp h2 e
  have key : ∀ x : ZMod (p ^ e), x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
    intro x
    constructor
    · intro hx
      by_contra hc
      push Not at hc
      let u : (ZMod (p ^ e))ˣ := ⟨x, x, by rw [← sq, hx], by rw [← sq, hx]⟩
      have hu : u ^ 2 = 1 := Units.ext (by simpa [u] using hx)
      have small := IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ e))ˣ) (n := 2) two_pos
      have sub : ({1, -1, u} : Finset (ZMod (p ^ e))ˣ) ⊆
          Finset.univ.filter fun a => a ^ 2 = 1 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_filter]
        rcases ha with rfl | rfl | rfl
        · simp
        · simp
        · exact ⟨Finset.mem_univ _, hu⟩
      have three : ({1, -1, u} : Finset (ZMod (p ^ e))ˣ).card = 3 := by
        refine Finset.card_eq_three.2 ⟨1, -1, u, ?_, ?_, ?_, rfl⟩
        · intro h; exact ne (by simpa using (congrArg Units.val h).symm)
        · intro h; exact hc.1 (by simpa [u] using (congrArg Units.val h).symm)
        · intro h; exact hc.2 (by simpa [u] using (congrArg Units.val h).symm)
      have := Finset.card_le_card sub
      omega
    · rintro (rfl | rfl) <;> simp
  refine ⟨key, ?_⟩
  rw [roots, Nat.card_congr (Equiv.subtypeEquivRight key)]
  have : Nat.card ({1, -1} : Finset (ZMod (p ^ e))) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_pair ne.symm]
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)

/-- `square-roots-of-one`: `x² = 1` has `4`, `2`, `8` and `4` solutions modulo `45`, `49`, `105`
and `70`. Modulo a power of an odd prime the units form a cyclic group, and only `1` and `-1` have
the square `1`; modulo `2` only `1` has; and the numbers of solutions multiply for moduli without a
common divisor except `1`. -/
theorem square_roots_of_one :
    roots 45 = 4 ∧ roots 49 = 2 ∧ roots 105 = 8 ∧ roots 70 = 4 ∧
    (∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e → IsCyclic (ZMod (p ^ e))ˣ ∧
      (∀ x : ZMod (p ^ e), x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧ roots (p ^ e) = 2) ∧
    ((∀ x : ZMod 2, x ^ 2 = 1 ↔ x = 1) ∧ roots 2 = 1) ∧
    (∀ m n : ℕ, m.Coprime n → roots (m * n) = roots m * roots n) := by
  have r2 : roots 2 = 1 := by
    rw [roots, Nat.card_eq_fintype_card]; decide
  have r9 : roots 9 = 2 :=
    (roots_prime_pow (p := 3) (e := 2) (by norm_num) (by norm_num) (by norm_num)).2
  have r49 : roots 49 = 2 :=
    (roots_prime_pow (p := 7) (e := 2) (by norm_num) (by norm_num) (by norm_num)).2
  have r3 : roots 3 = 2 :=
    (roots_prime_pow (p := 3) (e := 1) (by norm_num) (by norm_num) (by norm_num)).2
  have r5 : roots 5 = 2 :=
    (roots_prime_pow (p := 5) (e := 1) (by norm_num) (by norm_num) (by norm_num)).2
  have r7 : roots 7 = 2 :=
    (roots_prime_pow (p := 7) (e := 1) (by norm_num) (by norm_num) (by norm_num)).2
  have r35 : roots 35 = 4 := by
    have := roots_mul (m := 5) (n := 7) (by norm_num); rwa [r5, r7] at this
  refine ⟨?_, r49, ?_, ?_, fun p e hp h2 he =>
    ⟨ZMod.isCyclic_units_of_prime_pow p hp h2 e, roots_prime_pow hp h2 he⟩,
    ⟨by decide, r2⟩, fun m n => roots_mul⟩
  · have := roots_mul (m := 9) (n := 5) (by norm_num); rwa [r9, r5] at this
  · have := roots_mul (m := 3) (n := 35) (by norm_num); rwa [r3, r35] at this
  · have := roots_mul (m := 2) (n := 35) (by norm_num); rwa [r2, r35] at this

/-- One more factor each time: let `x = 1 + p^j u` with `j ≥ 1`, and `j ≥ 2` if `p = 2`, where the
prime `p` does not divide `u`. Then `x^(p^k) = 1 + p^(j+k) u'` where `p` does not divide `u'`. -/
theorem powers_near_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (k : ℕ) :
    ∃ u' : ℤ, ¬ (p : ℤ) ∣ u' ∧ (1 + (p : ℤ) ^ j * u) ^ p ^ k = 1 + (p : ℤ) ^ (j + k) * u' := by
  have hpj : j + 2 ≤ j * p := by
    rcases eq_or_ne p 2 with rfl | h
    · have := h2 rfl; omega
    · have : 3 ≤ p := lt_of_le_of_ne hp.two_le h.symm
      nlinarith
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℤ) (u := (p : ℤ) ^ j)
    (v := p) hp (dvd_pow_self _ (by omega)) (by
      rw [← pow_succ', ← pow_succ, ← pow_mul]
      exact pow_dvd_pow _ hpj) u k
  refine ⟨u + p * y, fun h => hu ((dvd_add_left (dvd_mul_right _ _)).1 h), ?_⟩
  rw [hy]; ring

/-- With the same hypotheses, `p^(j+k)` is the largest power of `p` that divides `x^(p^k) - 1`. -/
theorem largest_power {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (k : ℕ) :
    IsGreatest {i : ℕ | (p : ℤ) ^ i ∣ (1 + (p : ℤ) ^ j * u) ^ p ^ k - 1} (j + k) := by
  obtain ⟨u', hu', e⟩ := powers_near_one hp hj h2 hu k
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [e, add_sub_cancel_left]
  refine ⟨dvd_mul_right _ _, fun i hi => ?_⟩
  by_contra hc
  have : (p : ℤ) ^ (j + k) * p ∣ (p : ℤ) ^ (j + k) * u' := by
    rw [← pow_succ]
    exact (pow_dvd_pow _ (by omega)).trans hi
  exact hu' ((mul_dvd_mul_iff_left (pow_ne_zero _ p0)).1 this)

/-- `count-the-prime-factors`: the largest exponents are `4`, `4`, `3` and `5`. In general, if
`x = 1 + p^j u` with a prime `p` that does not divide `u` and `j ≥ 1`, and `j ≥ 2` for `p = 2`, then
one `p`-th power turns `x - 1` with exactly `j` factors `p` into `x^p - 1` with exactly `j + 1`, and
the exponent `p^k` adds exactly `k`. The condition for `p = 2` is needed: `3 = 1 + 2` and
`3² = 1 + 2³`. -/
theorem count_the_prime_factors :
    IsGreatest {k : ℕ | (3 : ℤ) ^ k ∣ 7 ^ 27 - 1} 4 ∧
    IsGreatest {k : ℕ | (3 : ℤ) ^ k ∣ 10 ^ 9 - 1} 4 ∧
    IsGreatest {k : ℕ | (5 : ℤ) ^ k ∣ 6 ^ 25 - 1} 3 ∧
    IsGreatest {k : ℕ | (2 : ℤ) ^ k ∣ 5 ^ 8 - 1} 5 ∧
    (∀ (p j : ℕ) (u : ℤ), p.Prime → 1 ≤ j → (p = 2 → 2 ≤ j) → ¬ (p : ℤ) ∣ u →
      IsGreatest {i : ℕ | (p : ℤ) ^ i ∣ (1 + (p : ℤ) ^ j * u) - 1} j ∧
      IsGreatest {i : ℕ | (p : ℤ) ^ i ∣ (1 + (p : ℤ) ^ j * u) ^ p - 1} (j + 1) ∧
      ∀ k : ℕ, IsGreatest {i : ℕ | (p : ℤ) ^ i ∣ (1 + (p : ℤ) ^ j * u) ^ p ^ k - 1} (j + k)) ∧
    ((3 : ℤ) = 1 + 2 ^ 1 * 1 ∧ (3 : ℤ) ^ 2 = 1 + 2 ^ 3 * 1) := by
  refine ⟨?_, ?_, ?_, ?_, fun p j u hp hj h2 hu => ⟨?_, ?_, largest_power hp hj h2 hu⟩, by norm_num⟩
  · have := largest_power (p := 3) (j := 1) (u := 2) (by norm_num) le_rfl (by norm_num)
      (by norm_num) 3
    norm_num at this ⊢; exact this
  · have := largest_power (p := 3) (j := 2) (u := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2
    norm_num at this ⊢; exact this
  · have := largest_power (p := 5) (j := 1) (u := 1) (by norm_num) le_rfl (by norm_num)
      (by norm_num) 2
    norm_num at this ⊢; exact this
  · have := largest_power (p := 2) (j := 2) (u := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 3
    norm_num at this ⊢; exact this
  · simpa using largest_power hp hj h2 hu 0
  · simpa using largest_power hp hj h2 hu 1

/-- If `x = 1 + p^j u`, where the prime `p` does not divide `u`, with `1 ≤ j ≤ e`, and `j ≥ 2` for
`p = 2`, then `x` has the order `p^(e-j)` modulo `p^e`. -/
theorem order_near_one {p : ℕ} (hp : p.Prime) {j e : ℕ} (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j)
    (he : j ≤ e) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    orderOf (1 + (p : ZMod (p ^ e)) ^ j * (u : ZMod (p ^ e))) = p ^ (e - j) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + j := ⟨e - j, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ZMod.orderOf_one_add_mul_prime_pow hp j ?_ u hu n
  rcases eq_or_ne p 2 with rfl | h
  · have := h2 rfl; omega
  · have : 3 ≤ p := lt_of_le_of_ne hp.two_le h.symm
    nlinarith

/-- `orders-near-one`: `4` and `10` have the orders `27` and `9` modulo `81`, `8` has the order `7`
modulo `49`, and `5` has the order `16` modulo `64`. In general `1 + p^j u`, where the prime `p` does
not divide `u`, has the order `p^(e-j)` modulo `p^e` if `1 ≤ j ≤ e`, and `j ≥ 2` for `p = 2`. For
`p = 2` and `j = 1` it fails: `3 = 1 + 2` has the order `2` modulo `8`, not `4`. -/
theorem orders_near_one :
    orderOf (4 : ZMod 81) = 27 ∧ orderOf (10 : ZMod 81) = 9 ∧ orderOf (8 : ZMod 49) = 7 ∧
    orderOf (5 : ZMod 64) = 16 ∧
    (∀ (p j e : ℕ) (u : ℤ), p.Prime → 1 ≤ j → (p = 2 → 2 ≤ j) → j ≤ e → ¬ (p : ℤ) ∣ u →
      orderOf (1 + (p : ZMod (p ^ e)) ^ j * (u : ZMod (p ^ e))) = p ^ (e - j)) ∧
    orderOf (3 : ZMod 8) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, fun p j e u hp hj h2 he hu => order_near_one hp hj h2 he hu,
    orderOf_eq_prime (by decide) (by decide)⟩
  · have := order_near_one (p := 3) (j := 1) (e := 4) (u := 1) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 + ((3 : ℕ) : ZMod (3 ^ 4)) ^ 1 * ((1 : ℤ) : ZMod (3 ^ 4))) = 4 by decide] at this
  · have := order_near_one (p := 3) (j := 2) (e := 4) (u := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 + ((3 : ℕ) : ZMod (3 ^ 4)) ^ 2 * ((1 : ℤ) : ZMod (3 ^ 4))) = 10 by decide] at this
  · have := order_near_one (p := 7) (j := 1) (e := 2) (u := 1) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 + ((7 : ℕ) : ZMod (7 ^ 2)) ^ 1 * ((1 : ℤ) : ZMod (7 ^ 2))) = 8 by decide] at this
  · have := order_near_one (p := 2) (j := 2) (e := 6) (u := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 + ((2 : ℕ) : ZMod (2 ^ 6)) ^ 2 * ((1 : ℤ) : ZMod (2 ^ 6))) = 5 by decide] at this

/-- `x` is a primitive root modulo `n`: it is a unit, and every unit is one of its powers. -/
def PrimitiveRoot {n : ℕ} (x : ZMod n) : Prop :=
  IsUnit x ∧ ∀ y : ZMod n, IsUnit y → ∃ k : ℕ, x ^ k = y

/-- A unit is a primitive root modulo `n` exactly when its order is the number of units. -/
theorem primitiveRoot_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    PrimitiveRoot (u : ZMod n) ↔ orderOf u = n.totient := by
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨-, h⟩
    refine orderOf_eq_card_of_forall_mem_zpowers fun v => ?_
    obtain ⟨k, hk⟩ := h v v.isUnit
    exact ⟨k, Units.ext (by simpa using hk)⟩
  · refine fun h => ⟨u.isUnit, ?_⟩
    rintro _ ⟨v, rfl⟩
    have top := Subgroup.eq_top_of_card_eq (Subgroup.zpowers u) (by rw [Nat.card_zpowers, h])
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (top ▸ Subgroup.mem_top v)
    exact ⟨k, by rw [← hk]; simp⟩

/-- One new prime to test: let `p` be a prime and let `g` be a unit modulo `p²` that is a primitive
root modulo `p`. Then `g` is a primitive root modulo `p²` exactly when `g^(p-1)` is not `1` modulo
`p²`. -/
theorem lift_to_square {p : ℕ} (hp : p.Prime) (g : (ZMod (p ^ 2))ˣ)
    (hg : PrimitiveRoot ((ZMod.unitsMap (dvd_pow_self p two_ne_zero) g : (ZMod p)ˣ) : ZMod p)) :
    PrimitiveRoot (g : ZMod (p ^ 2)) ↔ (g : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have t : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp two_pos]; simp
  have pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [primitiveRoot_iff, Nat.totient_prime hp] at hg
  rw [primitiveRoot_iff, t]
  have low : p - 1 ∣ orderOf g := hg ▸ orderOf_map_dvd _ g
  have up : orderOf g ∣ p * (p - 1) := by
    rw [← t, ← ZMod.card_units_eq_totient]; exact orderOf_dvd_card
  have one : (g : ZMod (p ^ 2)) ^ (p - 1) = 1 ↔ orderOf g ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  rw [ne_eq, one]
  obtain ⟨c, hc⟩ := low
  rw [hc] at up ⊢
  have cp : c ∣ p := by
    rw [mul_comm p] at up; exact Nat.dvd_of_mul_dvd_mul_left pos up
  constructor
  · intro e h
    have := Nat.le_of_dvd pos h
    rw [e] at this
    have := hp.two_le
    nlinarith
  · intro h
    rcases (Nat.dvd_prime hp).1 cp with rfl | rfl
    · exact absurd (by rw [mul_one]) h
    · rw [mul_comm]

/-- The unit `2` modulo `25`. -/
def two25 : (ZMod 25)ˣ := ⟨2, 13, by decide, by decide⟩

/-- `2` has order `20` modulo `25`. -/
theorem order_two25 : orderOf two25 = 20 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by
    intro m hm h0
    interval_cases m <;> decide⟩

/-- `primitive-roots-modulo-twenty-five`: of `2, 3, 4, 7, 8` exactly `2`, `3` and `8` are primitive
roots modulo `25`. There are `20` units, and a unit is a primitive root exactly when its powers with
the exponents `10` and `4` are not `1`. The powers computed in the explanation are right; `7` has the
order `4` and `4` the order `10`; `7` is a primitive root modulo `5`; `2^k` is a primitive root
exactly when `k` and `20` have no common divisor except `1`. For every prime `p`, a primitive root
`g` modulo `p` is one modulo `p²` exactly when `g^(p-1)` is not `1` modulo `p²`, and there are
`p(p - 1)` units modulo `p²`. -/
theorem primitive_roots_modulo_twenty_five :
    PrimitiveRoot (2 : ZMod 25) ∧ PrimitiveRoot (3 : ZMod 25) ∧ ¬ PrimitiveRoot (4 : ZMod 25) ∧
    ¬ PrimitiveRoot (7 : ZMod 25) ∧ PrimitiveRoot (8 : ZMod 25) ∧
    Nat.card (ZMod 25)ˣ = 20 ∧
    (∀ x : ZMod 25, IsUnit x → (PrimitiveRoot x ↔ x ^ 10 ≠ 1 ∧ x ^ 4 ≠ 1)) ∧
    ((2 : ZMod 25) ^ 4 = 16 ∧ (2 : ZMod 25) ^ 10 = 24 ∧ (3 : ZMod 25) ^ 4 = 6 ∧
      (3 : ZMod 25) ^ 10 = 24 ∧ (7 : ZMod 25) ^ 2 = -1 ∧ (4 : ZMod 25) = 2 ^ 2 ∧
      (8 : ZMod 25) = 2 ^ 3) ∧
    orderOf (7 : ZMod 25) = 4 ∧ orderOf (4 : ZMod 25) = 10 ∧ PrimitiveRoot (7 : ZMod 5) ∧
    (∀ k : ℕ, PrimitiveRoot ((2 : ZMod 25) ^ k) ↔ k.Coprime 20) ∧
    (∀ (p : ℕ), p.Prime → Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) ∧
      ∀ g : (ZMod (p ^ 2))ˣ,
        PrimitiveRoot ((ZMod.unitsMap (dvd_pow_self p two_ne_zero) g : (ZMod p)ˣ) : ZMod p) →
        (PrimitiveRoot (g : ZMod (p ^ 2)) ↔ (g : ZMod (p ^ 2)) ^ (p - 1) ≠ 1)) := by
  have t25 : Nat.totient 25 = 20 := by decide
  have ord : ∀ k : ℕ, orderOf (two25 ^ k) = 20 / Nat.gcd 20 k := fun k => by
    rw [orderOf_pow, order_two25]
  have ov : ∀ k : ℕ, orderOf ((2 : ZMod 25) ^ k) = 20 / Nat.gcd 20 k := fun k => by
    rw [← ord, ← orderOf_units]; rfl
  have gen : ∀ k : ℕ, PrimitiveRoot ((2 : ZMod 25) ^ k) ↔ k.Coprime 20 := fun k => by
    have h := primitiveRoot_iff (two25 ^ k)
    rw [Units.val_pow_eq_pow_val, show (two25 : ZMod 25) = 2 from rfl, ord, t25] at h
    rw [h, Nat.coprime_comm, Nat.Coprime]
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left 20 k)
    constructor
    · intro e; rw [e] at this; omega
    · intro e; rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, t25],
    ?_, by decide, ?_, ?_, ?_, gen, fun p hp => ⟨?_, lift_to_square hp⟩⟩
  · rw [show (2 : ZMod 25) = 2 ^ 1 by decide, gen]; decide
  · rw [show (3 : ZMod 25) = 2 ^ 7 by decide, gen]; decide
  · rw [show (4 : ZMod 25) = 2 ^ 2 by decide, gen]; decide
  · rw [show (7 : ZMod 25) = 2 ^ 5 by decide, gen]; decide
  · rw [show (8 : ZMod 25) = 2 ^ 3 by decide, gen]; decide
  · rintro _ ⟨u, rfl⟩
    have v : ∀ m, (u : ZMod 25) ^ m = 1 ↔ orderOf u ∣ m := fun m => by
      rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    rw [primitiveRoot_iff, t25, ne_eq, ne_eq, v, v]
    have d : orderOf u ∣ 20 := by
      rw [← t25, ← ZMod.card_units_eq_totient]; exact orderOf_dvd_card
    have := Nat.le_of_dvd (by norm_num) d
    revert d
    generalize orderOf u = m at this ⊢
    interval_cases m <;> decide
  · rw [show (7 : ZMod 25) = 2 ^ 5 by decide, ov]; decide
  · rw [show (4 : ZMod 25) = 2 ^ 2 by decide, ov]; decide
  · refine ⟨⟨⟨2, 3, by decide, by decide⟩, by decide⟩, fun y hy => ?_⟩
    have : y ≠ 0 := by rintro rfl; revert hy; simp; decide
    have all : ∀ y : ZMod 5, y ≠ 0 → ∃ k : Fin 4, (7 : ZMod 5) ^ (k : ℕ) = y := by decide
    obtain ⟨k, hk⟩ := all y this
    exact ⟨k, hk⟩
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp two_pos]
    simp

/-- Two parts of even order are too many: if `q` and `m` are both larger than `2` and have no common
divisor except `1`, the units modulo `qm` do not form a cyclic group. -/
theorem not_cyclic_of_two_parts {q m : ℕ} (hq : 2 < q) (hm : 2 < m) (h : q.Coprime m) :
    ¬ IsCyclic (ZMod (q * m))ˣ := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits
  rw [e.isCyclic, Group.isCyclic_prod_iff]
  rintro ⟨-, -, c⟩
  simp_rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at c
  exact Nat.not_coprime_of_dvd_of_dvd one_lt_two (Nat.totient_even hq).two_dvd
    (Nat.totient_even hm).two_dvd c

/-- `moduli-with-a-primitive-root`: the units modulo `18`, `27` and `50` form a cyclic group, and
those modulo `20`, `32` and `55` do not. For `n ≥ 1` the group is cyclic exactly when `n` is `1`,
`2`, `4`, `p^e` or `2p^e` with an odd prime `p` and `e ≥ 1`. It is not cyclic if `n` splits into two
factors larger than `2` without a common divisor except `1`, nor if `n` is a power of `2` that is at
least `8`. -/
theorem moduli_with_a_primitive_root :
    IsCyclic (ZMod 18)ˣ ∧ ¬ IsCyclic (ZMod 20)ˣ ∧ IsCyclic (ZMod 27)ˣ ∧ ¬ IsCyclic (ZMod 32)ˣ ∧
    IsCyclic (ZMod 50)ˣ ∧ ¬ IsCyclic (ZMod 55)ˣ ∧
    (∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ e ∧ (n = p ^ e ∨ n = 2 * p ^ e))) ∧
    (∀ q m : ℕ, 2 < q → 2 < m → q.Coprime m → ¬ IsCyclic (ZMod (q * m))ˣ) ∧
    (∀ e : ℕ, 3 ≤ e → ¬ IsCyclic (ZMod (2 ^ e))ˣ) := by
  have two : ∀ e : ℕ, 3 ≤ e → ¬ IsCyclic (ZMod (2 ^ e))ˣ := fun e he h => by
    have := (ZMod.isCyclic_units_two_pow_iff e).1 h; omega
  refine ⟨?_, ?_, ?_, two 5 (by norm_num), ?_, ?_, fun n hn => ?_,
    fun q m => not_cyclic_of_two_parts, two⟩
  · exact (ZMod.isCyclic_units_iff 18).2 (.inr <| .inr <| .inr <| .inr
      ⟨3, 2, by norm_num, by decide, by norm_num, by norm_num⟩)
  · exact not_cyclic_of_two_parts (q := 4) (m := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact (ZMod.isCyclic_units_iff 27).2 (.inr <| .inr <| .inr <| .inr
      ⟨3, 3, by norm_num, by decide, by norm_num, by norm_num⟩)
  · exact (ZMod.isCyclic_units_iff 50).2 (.inr <| .inr <| .inr <| .inr
      ⟨5, 2, by norm_num, by decide, by norm_num, by norm_num⟩)
  · exact not_cyclic_of_two_parts (q := 5) (m := 11) (by norm_num) (by norm_num) (by norm_num)
  · rw [ZMod.isCyclic_units_iff, or_iff_right (by omega)]

/-- The order of a unit is the least common multiple of its orders in the two parts, for moduli
without a common divisor except `1`. -/
theorem order_parts {m n : ℕ} (h : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    orderOf u = (orderOf (ZMod.unitsMap (dvd_mul_right m n) u)).lcm
      (orderOf (ZMod.unitsMap (dvd_mul_left n m) u)) := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits
  have e1 : (e u).1 = ZMod.unitsMap (dvd_mul_right m n) u := Units.ext <|
    RingHom.congr_fun (RingHom.ext_zmod ((RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom)
      (ZMod.castHom (dvd_mul_right m n) (ZMod m))) (u : ZMod (m * n))
  have e2 : (e u).2 = ZMod.unitsMap (dvd_mul_left n m) u := Units.ext <|
    RingHom.congr_fun (RingHom.ext_zmod ((RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom)
      (ZMod.castHom (dvd_mul_left n m) (ZMod n))) (u : ZMod (m * n))
  rw [← orderOf_injective e.toMonoidHom e.injective u, Prod.orderOf, ← e1, ← e2]
  rfl

/-- A number is the largest order of a unit modulo `n` if the power with this exponent is `1` for
every residue without a common divisor with `n`, and some unit has this order. -/
theorem largest_order {n k : ℕ} [NeZero n] (hk : 0 < k)
    (all : ∀ x : ZMod n, x.val.Coprime n → x ^ k = 1) (u : (ZMod n)ˣ) (hu : orderOf u = k) :
    IsGreatest (Set.range fun v : (ZMod n)ˣ => orderOf v) k := by
  refine ⟨⟨u, hu⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  refine Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one (Units.ext ?_))
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact all v (ZMod.val_coe_unit_coprime v)

/-- `largest-order-of-a-unit`: the largest order of a unit modulo `24`, `63`, `16` and `100` is `2`,
`6`, `4` and `20`. In general the order of a unit is the least common multiple of its orders in two
parts without a common divisor. Every unit modulo `8` and modulo `3` has the square `1`; the units
modulo `9` and modulo `7` form cyclic groups with `6` elements; `5` has order `4` modulo `16`; the
units modulo `4` and `25` form cyclic groups with `2` and `20` elements. -/
theorem largest_order_of_a_unit :
    IsGreatest (Set.range fun u : (ZMod 24)ˣ => orderOf u) 2 ∧
    IsGreatest (Set.range fun u : (ZMod 63)ˣ => orderOf u) 6 ∧
    IsGreatest (Set.range fun u : (ZMod 16)ˣ => orderOf u) 4 ∧
    IsGreatest (Set.range fun u : (ZMod 100)ˣ => orderOf u) 20 ∧
    (∀ (m n : ℕ), m.Coprime n → ∀ u : (ZMod (m * n))ˣ,
      orderOf u = (orderOf (ZMod.unitsMap (dvd_mul_right m n) u)).lcm
        (orderOf (ZMod.unitsMap (dvd_mul_left n m) u))) ∧
    ((∀ u : (ZMod 8)ˣ, u ^ 2 = 1) ∧ ∀ u : (ZMod 3)ˣ, u ^ 2 = 1) ∧
    ((IsCyclic (ZMod 9)ˣ ∧ Nat.card (ZMod 9)ˣ = 6) ∧
      IsCyclic (ZMod 7)ˣ ∧ Nat.card (ZMod 7)ˣ = 6) ∧
    orderOf (5 : ZMod 16) = 4 ∧
    ((IsCyclic (ZMod 4)ˣ ∧ Nat.card (ZMod 4)ˣ = 2) ∧
      IsCyclic (ZMod 25)ˣ ∧ Nat.card (ZMod 25)ˣ = 20) := by
  have five : orderOf (5 : ZMod 16) = 4 := ZMod.orderOf_five 2
  obtain ⟨-, -, -, -, -, -, ⟨c4, c25⟩, ⟨c9, c7⟩, -⟩ := count_the_units
  have p7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨largest_order two_pos (by decide) ⟨5, 5, by decide, by decide⟩
      (orderOf_eq_prime (by decide) (by decide)),
    largest_order (by norm_num) (by decide) ⟨2, 32, by decide, by decide⟩ ?_,
    largest_order (by norm_num) (by decide) ⟨5, 13, by decide, by decide⟩ ?_,
    largest_order (by norm_num) (by decide) ⟨3, 67, by decide, by decide⟩ ?_,
    fun m n h => order_parts h, by decide,
    ⟨⟨ZMod.isCyclic_units_of_prime_pow 3 (by norm_num) (by norm_num) 2, c9⟩, inferInstance, c7⟩,
    five, ⟨ZMod.isCyclic_units_four, c4⟩,
    ZMod.isCyclic_units_of_prime_pow 5 (by norm_num) (by norm_num) 2, c25⟩
  · refine (orderOf_eq_iff (by norm_num)).2 ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  · rw [← orderOf_units]; exact five
  · refine (orderOf_eq_iff (by norm_num)).2 ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide

end Arche.Drills.Items.WhichModuli
