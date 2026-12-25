import Mathlib

/-! Certificates for the fixed drills of
`dev.grp.foundations.primitive-root-mod-p.units-of-a-prime`. Residues modulo `n` are the elements
of `ZMod n`, and the units modulo `n` are the group `(ZMod n)ˣ`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.UnitsOfAPrime

open Polynomial

/-- `squares-that-are-one`: `x² = 1` has exactly the solutions `1` modulo `2`, `1, 8` modulo `9`,
`1, 5, 7, 11` modulo `12` and `1, 5, 7, 11, 13, 17, 19, 23` modulo `24`, so there are `1`, `2`, `4`
and `8` of them. Modulo `24` they are exactly the residues without a common divisor with `24`
except `1`. The modulus `9` has only two solutions and is not a prime. -/
theorem squares_that_are_one :
    ({x : ZMod 2 | x ^ 2 = 1} : Finset (ZMod 2)).card = 1 ∧
    ({x : ZMod 9 | x ^ 2 = 1} : Finset (ZMod 9)).card = 2 ∧
    ({x : ZMod 12 | x ^ 2 = 1} : Finset (ZMod 12)).card = 4 ∧
    ({x : ZMod 24 | x ^ 2 = 1} : Finset (ZMod 24)).card = 8 ∧
    (∀ x : ZMod 2, x ^ 2 = 1 ↔ x = 1) ∧
    (∀ x : ZMod 9, x ^ 2 = 1 ↔ x ∈ ({1, 8} : Finset (ZMod 9))) ∧
    (∀ x : ZMod 12, x ^ 2 = 1 ↔ x ∈ ({1, 5, 7, 11} : Finset (ZMod 12))) ∧
    (∀ x : ZMod 24, x ^ 2 = 1 ↔ x ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset (ZMod 24))) ∧
    (∀ x : ZMod 24, x ^ 2 = 1 ↔ x.val.Coprime 24) ∧
    ¬ Nat.Prime 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num⟩

/-- Modulo a prime, a polynomial that is not `0` has at most as many roots as its degree. -/
theorem roots_le_degree {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f ≠ 0) :
    ({x : ZMod p | f.eval x = 0} : Finset (ZMod p)).card ≤ f.natDegree := by
  refine le_trans (Finset.card_le_card fun x hx => ?_)
    (f.roots.toFinset_card_le.trans f.card_roots')
  rw [Multiset.mem_toFinset, mem_roots hf]
  exact (Finset.mem_filter.1 hx).2

/-- `degree-modulo-seven`: modulo `7` the three polynomials with integer coefficients become
`3X² + 1`, `X⁵ + X⁴` and `3`, of degree `2`, `5` and `0`. Modulo any prime, the degree of what
remains bounds the number of roots, if something remains. The constant `3` has no root, and
`X⁵ + X⁴ = X⁴(X + 1)` has only the roots `0` and `6`, fewer than five. -/
theorem degree_modulo_seven :
    ((14 * X ^ 3 + 3 * X ^ 2 + 7 * X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = 3 * X ^ 2 + 1 ∧
      (3 * X ^ 2 + 1 : (ZMod 7)[X]).natDegree = 2) ∧
    ((X ^ 5 - 6 * X ^ 4 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = X ^ 5 + X ^ 4 ∧
      (X ^ 5 + X ^ 4 : (ZMod 7)[X]).natDegree = 5) ∧
    ((21 * X ^ 4 + 7 * X + 3 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = 3 ∧
      (3 : (ZMod 7)[X]).natDegree = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : ℤ[X]), f.map (Int.castRingHom (ZMod p)) ≠ 0 →
      ({x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0} : Finset (ZMod p)).card ≤
        (f.map (Int.castRingHom (ZMod p))).natDegree) ∧
    (∀ x : ZMod 7, (3 : (ZMod 7)[X]).eval x ≠ 0) ∧
    (X ^ 5 + X ^ 4 : (ZMod 7)[X]) = X ^ 4 * (X + 1) ∧
    (∀ x : ZMod 7, (X ^ 5 + X ^ 4 : (ZMod 7)[X]).eval x = 0 ↔ x = 0 ∨ x = 6) := by
  have c7 : (7 : (ZMod 7)[X]) = 0 := by
    rw [show (7 : (ZMod 7)[X]) = C 7 from rfl, show (7 : ZMod 7) = 0 from rfl, C_0]
  have c3 : (3 : (ZMod 7)[X]) = C 3 := rfl
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun p _ f hf => roots_le_degree hf, fun x => ?_, by ring,
    fun x => ?_⟩
  · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat, Polynomial.map_one]
    linear_combination (2 * X ^ 3 + X) * c7
  · rw [c3]; compute_degree!
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    linear_combination (-X ^ 4) * c7
  · compute_degree!
  · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    linear_combination (3 * X ^ 4 + X) * c7
  · rw [c3, natDegree_C]
  · rw [c3, eval_C]; exact h3
  · simp only [eval_add, eval_pow, eval_X]
    revert x; decide

/-- In a field, a polynomial with as many different roots as its degree is the product of the
factors `X - a`, up to a constant factor. -/
theorem from_all_roots {F : Type*} [Field F] {f : F[X]} (s : Finset F)
    (hs : ∀ a ∈ s, f.eval a = 0) (hf : f ≠ 0) (hc : s.card = f.natDegree) :
    f = C f.leadingCoeff * ∏ a ∈ s, (X - C a) := by
  classical
  have le : s.val ≤ f.roots :=
    (Multiset.le_iff_subset s.nodup).2 fun a ha => (mem_roots hf).2 (hs a ha)
  have e : s.val = f.roots := Multiset.eq_of_le_of_card_le le (by
    rw [Finset.card_val, hc]; exact f.card_roots')
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := f) (by rw [← e, Finset.card_val, hc])
  rw [← e] at h
  exact h.symm

/-- A polynomial of degree `3` with leading coefficient `1` and three different roots `a, b, c` in a
field is `(X - a)(X - b)(X - c)`. -/
theorem from_three {F : Type*} [Field F] {f : F[X]} (hm : f.Monic) (hd : f.natDegree = 3)
    {a b c : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : f.eval a = 0) (hb : f.eval b = 0)
    (hc : f.eval c = 0) : f = (X - C a) * ((X - C b) * (X - C c)) := by
  classical
  have key := from_all_roots ({a, b, c} : Finset F) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) hm.ne_zero (by
    rw [hd, Finset.card_eq_three]; exact ⟨a, b, c, ab, ac, bc, rfl⟩)
  rwa [hm.leadingCoeff, C_1, one_mul, Finset.prod_insert (by simp [ab, ac]),
    Finset.prod_insert (by simp [bc]), Finset.prod_singleton] at key

/-- The same modulo a prime. -/
theorem from_three_mod {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hm : f.Monic)
    (hd : f.natDegree = 3) {a b c : ZMod p} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : f.eval a = 0) (hb : f.eval b = 0) (hc : f.eval c = 0) :
    f = (X - C a) * ((X - C b) * (X - C c)) := from_three hm hd ab ac bc ha hb hc

/-- `from-three-roots`: a polynomial with integer coefficients, degree `3` and leading coefficient
`1` that has the roots `1`, `2` and `4` modulo `7` is `(X - 1)(X - 2)(X - 4) = X³ - 1` modulo `7`.
So its value at `0` is `6` and its value at `3` is `5` modulo `7`. In every field, as many
different roots as the degree determine a polynomial up to a constant factor. `X³ - 1` itself has
these three roots. -/
theorem from_three_roots :
    (∀ f : ℤ[X], f.Monic → f.natDegree = 3 → ((f.eval 1 : ℤ) : ZMod 7) = 0 →
      ((f.eval 2 : ℤ) : ZMod 7) = 0 → ((f.eval 4 : ℤ) : ZMod 7) = 0 →
      ((f.eval 0 : ℤ) : ZMod 7) = 6 ∧ ((f.eval 3 : ℤ) : ZMod 7) = 5 ∧
      f.map (Int.castRingHom (ZMod 7)) = (X - 1) * (X - 2) * (X - 4) ∧
      f.map (Int.castRingHom (ZMod 7)) = X ^ 3 - 1) ∧
    (∀ (F : Type*) [Field F] (f : F[X]) (s : Finset F), (∀ a ∈ s, f.eval a = 0) → f ≠ 0 →
      s.card = f.natDegree → f = C f.leadingCoeff * ∏ a ∈ s, (X - C a)) ∧
    (∀ x : ZMod 7, x = 1 ∨ x = 2 ∨ x = 4 → x ^ 3 - 1 = 0) := by
  refine ⟨fun f hm hd h1 h2 h4 => ?_, fun F _ f s hs hf hc => from_all_roots s hs hf hc,
    by decide⟩
  have ev : ∀ a : ℤ, (f.map (Int.castRingHom (ZMod 7))).eval (a : ZMod 7) =
      ((f.eval a : ℤ) : ZMod 7) := fun a => by
    simp
  have gm : (f.map (Int.castRingHom (ZMod 7))).Monic := hm.map _
  have n12 : (1 : ZMod 7) ≠ 2 := by decide
  have n14 : (1 : ZMod 7) ≠ 4 := by decide
  have n24 : (2 : ZMod 7) ≠ 4 := by decide
  have key : f.map (Int.castRingHom (ZMod 7)) = (X - C 1) * ((X - C 2) * (X - C 4)) := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have d := hm.natDegree_map (Int.castRingHom (ZMod 7))
    rw [hd] at d
    refine from_three_mod (p := 7) (a := 1) (b := 2) (c := 4) gm d n12 n14 n24 ?_ ?_ ?_
    · have := ev 1; rw [h1, Int.cast_one] at this; exact this
    · have := ev 2; rw [h2, Int.cast_ofNat] at this; exact this
    · have := ev 4; rw [h4, Int.cast_ofNat] at this; exact this
  have k1 : f.map (Int.castRingHom (ZMod 7)) = (X - 1) * (X - 2) * (X - 4) := by
    rw [key, C_1, map_ofNat, map_ofNat, mul_assoc]
  have c7 : (7 : (ZMod 7)[X]) = 0 := by
    rw [show (7 : (ZMod 7)[X]) = C 7 from rfl, show (7 : ZMod 7) = 0 from rfl, C_0]
  refine ⟨?_, ?_, k1, ?_⟩
  · have := ev 0
    rw [← this, key]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    decide
  · have := ev 3
    rw [← this, key]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    decide
  · rw [k1]
    linear_combination (-X ^ 2 + 2 * X - 1) * c7

/-- Every unit modulo `n` is a power of `x`. -/
def AllPowers {n : ℕ} (x : ZMod n) : Prop := ∀ y : ZMod n, IsUnit y → ∃ k : ℕ, x ^ k = y

/-- In a finite group, the order of `u` is the number of elements exactly when every element is a
power of `u`. -/
theorem order_full_iff {G : Type*} [Group G] [Finite G] {u : G} :
    orderOf u = Nat.card G ↔ ∀ v, v ∈ Subgroup.zpowers u := by
  refine ⟨fun h v => ?_, orderOf_eq_card_of_forall_mem_zpowers⟩
  rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers u) (by rw [Nat.card_zpowers, h])]
  exact Subgroup.mem_top v

/-- For a unit `u` modulo `n`, all units are powers of `u` exactly when the order of `u` is the
number of units. -/
theorem allPowers_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    AllPowers (u : ZMod n) ↔ orderOf u = n.totient := by
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, order_full_iff]
  constructor
  · intro h v
    obtain ⟨k, hk⟩ := h v v.isUnit
    exact ⟨k, Units.ext (by simpa using hk)⟩
  · rintro h _ ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (h v)
    exact ⟨k, by rw [← hk]; simp⟩

/-- The unit `2` modulo `13`. -/
def two13 : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

/-- `2` has order `12` modulo `13`. -/
theorem order_two13 : orderOf two13 = 12 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by
    intro m hm h0
    interval_cases m <;> decide⟩

/-- `primitive-roots-modulo-thirteen`: the list of the powers of `2` modulo `13` is right. Of
`3, 5, 6, 10, 11` exactly `6` and `11` have all twelve units as powers. In general `2^k` has them
exactly when `k` and `12` have no common divisor except `1`; among `1, …, 12` these are
`1, 5, 7, 11`, with the powers `2, 6, 11, 7`. And `3 = 2⁴`, `5 = 2⁹`, `10 = 2¹⁰` have the orders
`3`, `4` and `6`. -/
theorem primitive_roots_modulo_thirteen :
    (List.range 12).map (fun k => (2 : ZMod 13) ^ (k + 1)) =
      [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1] ∧
    ¬ AllPowers (3 : ZMod 13) ∧ ¬ AllPowers (5 : ZMod 13) ∧ AllPowers (6 : ZMod 13) ∧
    ¬ AllPowers (10 : ZMod 13) ∧ AllPowers (11 : ZMod 13) ∧
    Fintype.card (ZMod 13)ˣ = 12 ∧
    (∀ k : ℕ, AllPowers ((2 : ZMod 13) ^ k) ↔ k.Coprime 12) ∧
    (∀ k ∈ Finset.Icc 1 12, k.Coprime 12 ↔ k ∈ ({1, 5, 7, 11} : Finset ℕ)) ∧
    ((2 : ZMod 13) ^ 1 = 2 ∧ (2 : ZMod 13) ^ 5 = 6 ∧ (2 : ZMod 13) ^ 7 = 11 ∧
      (2 : ZMod 13) ^ 11 = 7) ∧
    ((3 : ZMod 13) = 2 ^ 4 ∧ orderOf (3 : ZMod 13) = 3) ∧
    ((5 : ZMod 13) = 2 ^ 9 ∧ orderOf (5 : ZMod 13) = 4) ∧
    ((10 : ZMod 13) = 2 ^ 10 ∧ orderOf (10 : ZMod 13) = 6) ∧
    ((3 : ZMod 13) ^ 3 = 27 ∧ (5 : ZMod 13) ^ 2 = 25 ∧ (25 : ZMod 13) = -1) := by
  have ord : ∀ k : ℕ, orderOf (two13 ^ k) = 12 / Nat.gcd 12 k := fun k => by
    rw [orderOf_pow, order_two13]
  have gen : ∀ k : ℕ, AllPowers ((2 : ZMod 13) ^ k) ↔ k.Coprime 12 := fun k => by
    have h := allPowers_iff (two13 ^ k)
    rw [Units.val_pow_eq_pow_val, show (two13 : ZMod 13) = 2 from rfl, ord,
      show Nat.totient 13 = 12 from by decide] at h
    rw [h, Nat.coprime_comm, Nat.Coprime]
    have d := Nat.gcd_dvd_left 12 k
    have := Nat.div_mul_cancel d
    constructor
    · intro e; rw [e] at this; omega
    · intro e; rw [e]
  have ov : ∀ k : ℕ, orderOf ((2 : ZMod 13) ^ k) = 12 / Nat.gcd 12 k := fun k => by
    rw [← ord, ← orderOf_units]; rfl
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by rw [ZMod.card_units_eq_totient]; decide, gen,
    by decide, by decide, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, by decide⟩
  · rw [show (3 : ZMod 13) = 2 ^ 4 by decide, gen]; decide
  · rw [show (5 : ZMod 13) = 2 ^ 9 by decide, gen]; decide
  · rw [show (6 : ZMod 13) = 2 ^ 5 by decide, gen]; decide
  · rw [show (10 : ZMod 13) = 2 ^ 10 by decide, gen]; decide
  · rw [show (11 : ZMod 13) = 2 ^ 7 by decide, gen]; decide
  · rw [show (3 : ZMod 13) = 2 ^ 4 by decide, ov]; decide
  · rw [show (5 : ZMod 13) = 2 ^ 9 by decide, ov]; decide
  · rw [show (10 : ZMod 13) = 2 ^ 10 by decide, ov]; decide

/-- Modulo a prime `p`, with a primitive root `g`: every unit is `g^k` with exactly one
`k < p - 1`, and an equation between powers of `g` is an equation between the exponents modulo
`p - 1`. -/
theorem exponents {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) :
    (∀ u : (ZMod p)ˣ, ∃! k, k < p - 1 ∧ g ^ k = u) ∧
    ∀ a b : ℕ, g ^ a = g ^ b ↔ a ≡ b [MOD p - 1] := by
  have inj : ∀ a b : ℕ, g ^ a = g ^ b ↔ a ≡ b [MOD p - 1] := fun a b => by
    rw [pow_eq_pow_iff_modEq, hg]
  refine ⟨fun u => ?_, inj⟩
  have full : ∀ v, v ∈ Subgroup.zpowers g := order_full_iff.1 (by
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units])
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (full u)
  have pos : 0 < p - 1 := hg ▸ orderOf_pos g
  refine ⟨k % (p - 1), ⟨Nat.mod_lt _ pos, ?_⟩, ?_⟩
  · rw [← hk]; exact (inj _ _).2 (Nat.mod_modEq _ _)
  · rintro m ⟨hm, e⟩
    have := (inj m k).1 (e.trans hk.symm)
    rw [← this, Nat.mod_eq_of_lt hm]

/-- The unit `2` modulo `11`. -/
def two11 : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩

/-- `2` has order `10` modulo `11`. -/
theorem order_two11 : orderOf two11 = 10 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by
    intro m hm h0
    interval_cases m <;> decide⟩

/-- `solve-in-the-exponents`: the list of the powers of `2` modulo `11` is right, and the numbers
of solutions of `x² = 3`, `x² = 2`, `x³ = 2`, `x⁵ = 1` modulo `11` are `2`, `0`, `1`, `5`. The
residue `0` solves none of them. For `x = 2^k` they say `2k = 8`, `2k = 1`, `3k = 1`, `5k = 0`
modulo `10`, and for `k < 10` this gives `k = 4, 9`, no `k`, `k = 7` with `x = 7`, and the five even
`k`. For every prime `p` and primitive root the exponents count modulo `p - 1`. -/
theorem solve_in_the_exponents :
    (List.range 10).map (fun k => (2 : ZMod 11) ^ (k + 1)) = [2, 4, 8, 5, 10, 9, 7, 3, 6, 1] ∧
    ({x : ZMod 11 | x ^ 2 = 3} : Finset (ZMod 11)).card = 2 ∧
    ({x : ZMod 11 | x ^ 2 = 2} : Finset (ZMod 11)).card = 0 ∧
    ({x : ZMod 11 | x ^ 3 = 2} : Finset (ZMod 11)).card = 1 ∧
    ({x : ZMod 11 | x ^ 5 = 1} : Finset (ZMod 11)).card = 5 ∧
    ((0 : ZMod 11) ^ 2 ≠ 3 ∧ (0 : ZMod 11) ^ 2 ≠ 2 ∧ (0 : ZMod 11) ^ 3 ≠ 2 ∧
      (0 : ZMod 11) ^ 5 ≠ 1) ∧
    (∀ x : ZMod 11, x ≠ 0 → ∃! k, k < 10 ∧ 2 ^ k = x) ∧
    (∀ k : ℕ, (((2 : ZMod 11) ^ k) ^ 2 = 3 ↔ 2 * k ≡ 8 [MOD 10]) ∧
      (((2 : ZMod 11) ^ k) ^ 2 = 2 ↔ 2 * k ≡ 1 [MOD 10]) ∧
      (((2 : ZMod 11) ^ k) ^ 3 = 2 ↔ 3 * k ≡ 1 [MOD 10]) ∧
      (((2 : ZMod 11) ^ k) ^ 5 = 1 ↔ 10 ∣ 5 * k)) ∧
    (∀ k < 10, (2 * k ≡ 8 [MOD 10] ↔ k = 4 ∨ k = 9) ∧ ¬ 2 * k ≡ 1 [MOD 10] ∧
      (3 * k ≡ 1 [MOD 10] ↔ k = 7) ∧ (10 ∣ 5 * k ↔ Even k)) ∧
    ({k ∈ Finset.range 10 | Even k}).card = 5 ∧
    (2 : ZMod 11) ^ 7 = 7 ∧
    (∀ (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ), orderOf g = p - 1 →
      (∀ u : (ZMod p)ˣ, ∃! k, k < p - 1 ∧ g ^ k = u) ∧
      ∀ a b : ℕ, g ^ a = g ^ b ↔ a ≡ b [MOD p - 1]) := by
  have e3 : (3 : ZMod 11) = 2 ^ 8 := by decide
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have ex := exponents two11 order_two11
  have key : ∀ a b : ℕ, (2 : ZMod 11) ^ a = 2 ^ b ↔ a ≡ b [MOD 10] := fun a b => by
    rw [← ex.2 a b, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; rfl
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun x hx => ?_,
    fun k => ⟨?_, ?_, ?_, ?_⟩, by decide, by decide, by decide,
    fun p _ g hg => exponents g hg⟩
  · obtain ⟨k, ⟨h1, h2⟩, h3⟩ := ex.1 (Units.mk0 x hx)
    refine ⟨k, ⟨h1, by simpa [two11] using congrArg Units.val h2⟩, fun m hm => h3 m ⟨hm.1, ?_⟩⟩
    apply Units.ext
    simpa [two11] using hm.2
  · rw [← pow_mul, mul_comm k, e3, key]
  · rw [← pow_mul, mul_comm k]
    conv_lhs => rhs; rw [← pow_one (2 : ZMod 11)]
    rw [key]
  · rw [← pow_mul, mul_comm k]
    conv_lhs => rhs; rw [← pow_one (2 : ZMod 11)]
    rw [key]
  · rw [← pow_mul, mul_comm k, ← pow_zero (2 : ZMod 11), key, Nat.modEq_zero_iff_dvd]

/-- In a cyclic group, finite or not, two elements with the square `1` that are both different
from `1` are equal. So at most two elements have the square `1`. -/
theorem two_square_roots {G : Type*} [Group G] [IsCyclic G] (x y : G) (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) (x1 : x ≠ 1) (y1 : y ≠ 1) : x = y := by
  let _ : CommGroup G := IsCyclic.commGroup
  let H : Subgroup G := (powMonoidHom 2 : G →* G).ker
  obtain ⟨⟨h, hh⟩, gen⟩ := IsCyclic.exists_generator (α := H)
  have h2 : h ^ 2 = 1 := hh
  have all : ∀ z : G, z ^ 2 = 1 → z ≠ 1 → z = h := by
    intro z hz z1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (gen ⟨z, hz⟩)
    have hk : h ^ k = z := congrArg Subtype.val hk
    have h2' : h ^ (2 : ℤ) = 1 := by exact_mod_cast h2
    rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
    · rw [zpow_mul, h2', one_zpow] at hk
      exact absurd hk.symm z1
    · rw [zpow_add, zpow_mul, h2', one_zpow, one_mul, zpow_one] at hk
      exact hk.symm
  rw [all x hx x1, all y hy y1]

/-- A rational number of which some power with a positive exponent is `1` is `1` or `-1`. -/
theorem rational_root_of_one (g : ℚˣ) (n : ℕ) (hn : n ≠ 0) (h : g ^ n = 1) : g = 1 ∨ g = -1 := by
  have h' : (g : ℚ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have a : |(g : ℚ)| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).1 ?_
    rw [← abs_pow, h', abs_one]
  rcases (abs_eq zero_le_one).1 a with e | e
  · exact Or.inl (Units.ext e)
  · exact Or.inr (Units.ext (by simpa using e))

/-- `which-groups-of-numbers`: every finite group of nonzero rational numbers is cyclic, and it is
`{1}` or `{1, -1}`; the nonzero elements of every field with `49` elements form a cyclic group, and
there is such a field; the nonzero residues modulo `101` form a cyclic group. The units modulo `21`
do not: `1, 8, 13, 20` are the residues with the square `1`, and a cyclic group has at most two such
elements. All nonzero rational numbers do not either: `-1` or `2` is not a power of `g`. In every
field each finite group of nonzero elements is cyclic. -/
theorem which_groups_of_numbers :
    (∀ G : Subgroup ℚˣ, Finite G → IsCyclic G ∧
      ((G : Set ℚˣ) = {1} ∨ (G : Set ℚˣ) = {1, -1})) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 49 → IsCyclic Fˣ) ∧
    (∃ (F : Type) (_ : Field F), Nat.card F = 49) ∧
    ¬ IsCyclic (ZMod 21)ˣ ∧
    (IsCyclic (ZMod 101)ˣ ∧ ∀ x : ZMod 101, IsUnit x ↔ x ≠ 0) ∧
    ¬ IsCyclic ℚˣ ∧
    (∀ (F : Type*) [Field F] (G : Subgroup Fˣ), Finite G → IsCyclic G) ∧
    (∀ x : ZMod 21, x ^ 2 = 1 ↔ x ∈ ({1, 8, 13, 20} : Finset (ZMod 21))) ∧
    (∀ (G : Type*) [Group G], IsCyclic G → ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → y ≠ 1 →
      x = y) ∧
    (∀ (g : ℚˣ) (k : ℤ), g ^ k = -1 → (g = 1 ∨ g = -1) ∧ ∀ m : ℤ, ((g ^ m : ℚˣ) : ℚ) ≠ 2) := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have pm : ∀ (g : ℚˣ) (k : ℤ), g ^ k = -1 →
      (g = 1 ∨ g = -1) ∧ ∀ m : ℤ, ((g ^ m : ℚˣ) : ℚ) ≠ 2 := by
    intro g k hk
    have k0 : k ≠ 0 := by
      rintro rfl
      have := congrArg Units.val hk
      norm_num at this
    have h1 : g ^ (2 * k) = 1 := by rw [mul_comm, zpow_mul, hk]; norm_num
    have h2 : g ^ (2 * k).natAbs = 1 := by
      rw [pow_natAbs_eq_one]; exact h1
    have hg := rational_root_of_one g _ (by omega) h2
    refine ⟨hg, fun m hm => ?_⟩
    rcases hg with rfl | rfl
    · norm_num at hm
    · rcases Int.even_or_odd m with e | e
      · rw [e.neg_one_zpow] at hm; norm_num at hm
      · rw [e.neg_one_zpow] at hm; norm_num at hm
  refine ⟨fun G hG => ⟨inferInstance, ?_⟩, fun F _ hF => ?_,
    ⟨GaloisField 7 2, inferInstance, by rw [GaloisField.card 7 2 (by norm_num)]; norm_num⟩, ?_,
    ⟨inferInstance, fun x => isUnit_iff_ne_zero⟩, ?_, fun F _ G hG => inferInstance, by decide,
    fun G _ hG x y => two_square_roots x y, pm⟩
  · have sub : ∀ g ∈ G, g = 1 ∨ g = -1 := fun g hg => by
      have f : IsOfFinOrder (⟨g, hg⟩ : G) := isOfFinOrder_of_finite _
      obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 f
      exact rational_root_of_one g n n0.ne' (congrArg Subtype.val hn)
    by_cases h : (-1 : ℚˣ) ∈ G
    · right
      ext g
      refine ⟨sub g, ?_⟩
      rintro (rfl | rfl)
      exacts [G.one_mem, h]
    · left
      ext g
      constructor
      · intro hg
        rcases sub g hg with e | e
        · exact e
        · exact absurd (e ▸ hg) h
      · rintro rfl; exact G.one_mem
  · have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)
    infer_instance
  · intro H
    have := two_square_roots (⟨8, 8, by decide, by decide⟩ : (ZMod 21)ˣ)
      ⟨13, 13, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    revert this
    decide
  · intro H
    obtain ⟨g, hg⟩ := H.exists_generator
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg (-1))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 2 two_ne_zero))
    exact (pm g k hk).2 m (by rw [hm]; rfl)

end Arche.Drills.Items.UnitsOfAPrime
