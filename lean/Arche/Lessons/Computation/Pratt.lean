import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# A certificate of primality, and two congruences that are not one

Certifies `nt.computation.pratt.proof` and `nt.computation.false-half.witness`.
-/

namespace Arche.Lessons.Computation.Pratt

/-- The two properties of `a` in the statement. -/
def Certifies (n : ℕ) (a : ℤ) : Prop :=
  a ^ (n - 1) ≡ 1 [ZMOD n] ∧
    ∀ q : ℕ, q.Prime → q ∣ n - 1 → ¬ a ^ ((n - 1) / q) ≡ 1 [ZMOD n]

lemma pow_modEq_one_iff (n : ℕ) (a : ℤ) (e : ℕ) :
    a ^ e ≡ 1 [ZMOD n] ↔ (a : ZMod n) ^ e = 1 := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- Step 1: a primitive root of a prime has the two properties. -/
lemma primeHas {n : ℕ} (hn : n.Prime) : ∃ a : ℤ, Certifies n a := by
  have := Fact.mk hn
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have hord : orderOf u = n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (u : ZMod n)
  have hpow (e : ℕ) : a ^ e ≡ 1 [ZMOD n] ↔ u ^ e = 1 := by
    rw [pow_modEq_one_iff, ha, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have hpos : 0 < n - 1 := Nat.sub_pos_of_lt hn.one_lt
  refine ⟨a, (hpow _).2 (hord ▸ pow_orderOf_eq_one u), fun q hq hqn h => ?_⟩
  -- `(n - 1) / q` is a smaller positive exponent
  have h1 : 0 < (n - 1) / q := Nat.div_pos (Nat.le_of_dvd hpos hqn) hq.pos
  have h2 : (n - 1) / q < n - 1 := Nat.div_lt_self hpos hq.one_lt
  exact pow_ne_one_of_lt_orderOf h1.ne' (hord ▸ h2) ((hpow _).1 h)

/-- Step 2: the two properties make the class of `a` a unit of order `n - 1`. -/
lemma orderOfClass {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (h : Certifies n a) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧ orderOf u = n - 1 := by
  have h1 : (a : ZMod n) ^ (n - 1) = 1 := (pow_modEq_one_iff n a _).1 h.1
  have hinv : (a : ZMod n) * (a : ZMod n) ^ (n - 2) = 1 := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, h1]
  let u : (ZMod n)ˣ := Units.mkOfMulEqOne _ _ hinv
  have hu : (u : ZMod n) = a := rfl
  have hpow (e : ℕ) : a ^ e ≡ 1 [ZMOD n] ↔ u ^ e = 1 := by
    rw [pow_modEq_one_iff, ← hu, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  refine ⟨u, hu, ?_⟩
  obtain ⟨t, ht⟩ : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one ((hpow _).1 h.1)
  by_contra hne
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hne (by omega)
  -- a prime divisor `q` of the quotient `(n - 1) / k`
  obtain ⟨q, hq, s, rfl⟩ := Nat.exists_prime_and_dvd ht1
  have hdiv : (n - 1) / q = orderOf u * s := by
    rw [ht, show orderOf u * (q * s) = q * (orderOf u * s) by ring,
      Nat.mul_div_cancel_left _ hq.pos]
  refine h.2 q hq ⟨orderOf u * s, by rw [ht]; ring⟩ ((hpow _).2 ?_)
  rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]

/-- Step 3: the powers of a unit of order `n - 1` are all the nonzero classes, so each smaller
number is coprime to `n`. -/
lemma primeOfOrder {n : ℕ} (hn : 2 ≤ n) (u : (ZMod n)ˣ) (hu : orderOf u = n - 1) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  -- the `n - 1` different powers
  let P : Finset (ZMod n) := (Finset.range (n - 1)).image fun i => ((u ^ i : (ZMod n)ˣ) : ZMod n)
  have hcard : P.card = n - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < orderOf u := by simpa [hu] using hi
    have hj' : j < orderOf u := by simpa [hu] using hj
    exact pow_injOn_Iio_orderOf hi' hj' (Units.ext hij)
  have hsub : P ⊆ Finset.univ.erase 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨(u ^ i).ne_zero, Finset.mem_univ _⟩
  have hall : P = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card])
  -- so `1, …, n - 1` are coprime to `n`
  have hcop : ∀ x, 0 < x → x < n → x.Coprime n := by
    intro x h0 hx
    have hx0 : (x : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt h0 hx
    have : (x : ZMod n) ∈ P := hall ▸ Finset.mem_erase.2 ⟨hx0, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
    exact (ZMod.isUnit_iff_coprime x n).1 ⟨u ^ i, hi⟩
  -- and `n` has no divisor `x` with `1 < x < n`
  refine Nat.prime_def_lt.2 ⟨hn, fun x hx hxn => ?_⟩
  exact Nat.eq_one_of_dvd_coprimes (hcop x (Nat.pos_of_dvd_of_pos hxn (by omega)) hx) dvd_rfl hxn

/-- Certifies `nt.computation.pratt.proof`. -/
theorem pratt {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ ∃ a : ℤ, a ^ (n - 1) ≡ 1 [ZMOD n] ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 → ¬ a ^ ((n - 1) / q) ≡ 1 [ZMOD n] := by
  refine ⟨primeHas, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨u, _, hu⟩ := orderOfClass hn ha
  exact primeOfOrder hn u hu

/-- Certifies `nt.computation.false-half.witness`: the claim that the exponents `n - 1` and
`(n - 1) / 2` suffice fails for `n = 15` and `a = 4`. -/
theorem falseHalf :
    ¬ ∀ n : ℕ, 3 ≤ n → Odd n →
      (∃ a : ℤ, a ^ (n - 1) ≡ 1 [ZMOD n] ∧ ¬ a ^ ((n - 1) / 2) ≡ 1 [ZMOD n]) → n.Prime := by
  intro claim
  have square : (4 : ℤ) ^ 2 ≡ 1 [ZMOD 15] := by decide
  have full : (4 : ℤ) ^ 14 ≡ 1 [ZMOD 15] := by
    simpa [← pow_mul] using square.pow 7
  have half : (4 : ℤ) ^ 7 ≡ 4 [ZMOD 15] := by
    have := (square.pow 3).mul_right 4
    simpa [← pow_mul, ← pow_succ] using this
  have notOne : ¬ (4 : ℤ) ^ 7 ≡ 1 [ZMOD 15] := fun h =>
    absurd (half.symm.trans h) (by decide)
  have prime : Nat.Prime 15 := claim 15 (by norm_num) (by decide) ⟨4, full, notOne⟩
  exact Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 5 ≠ 1) prime

end Arche.Lessons.Computation.Pratt
