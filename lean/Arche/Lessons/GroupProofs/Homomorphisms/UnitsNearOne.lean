import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Powers and orders of integers close to 1

If `x = 1 + p ^ j * u` with `p ∤ u`, each `p`-th power moves the exact exponent `j` up by one. The
order of `x` modulo `p ^ e` is read off from this.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.UnitsNearOne

/-- The case `k = 1`: the linear term of the binomial expansion carries the exact power. -/
private theorem step {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    ∃ u' : ℤ, (1 + (p : ℤ) ^ j * u) ^ p = 1 + (p : ℤ) ^ (j + 1) * u' ∧ ¬ (p : ℤ) ∣ u' := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  -- the terms with `2 ≤ i ≤ p - 1`
  have middle : (p : ℤ) ^ (j + 2) ∣
      ∑ i ∈ Finset.range q, ((p : ℤ) ^ j * u) ^ (i + 2) * (p.choose (i + 2) : ℤ) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi' : i < q := Finset.mem_range.mp hi
    obtain ⟨c, hc⟩ : (p : ℤ) ∣ (p.choose (i + 2) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
    have hle : j + 2 ≤ 2 * j + 1 := by omega
    refine (pow_dvd_pow (p : ℤ) hle).trans ⟨((p : ℤ) ^ j) ^ i * u ^ (i + 2) * c, ?_⟩
    rw [hc]
    ring
  -- the last term
  have last : (p : ℤ) ^ (j + 2) ∣ ((p : ℤ) ^ j * u) ^ p := by
    have hle : j + 2 ≤ j * p := by
      rcases hp.two_le.eq_or_lt with h | h
      · have := h2 h.symm
        rw [← h]
        omega
      · nlinarith
    rw [mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ hle) _
  have expand : (1 + (p : ℤ) ^ j * u) ^ p = 1 + (p : ℤ) * ((p : ℤ) ^ j * u) +
      ∑ i ∈ Finset.range q, ((p : ℤ) ^ j * u) ^ (i + 2) * (p.choose (i + 2) : ℤ) +
      ((p : ℤ) ^ j * u) ^ p := by
    generalize (p : ℤ) ^ j * u = y
    rw [add_comm 1 y, add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    congr 1
    conv_lhs => rw [show Finset.range p = Finset.range (q + 2) by rw [hq]]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, mul_one, add_assoc, one_add_one_eq_two]
    ring
  obtain ⟨w, hw⟩ := dvd_add middle last
  refine ⟨u + p * w, ?_, fun h => hu ((dvd_add_left (Dvd.intro w rfl)).mp h)⟩
  rw [expand, add_assoc, hw]
  ring

/-- Atom `grp.homs.powers-near-one.proof-binomial-induction`. The case `k = 1` is the binomial
expansion; the general case is an induction on `k` that carries the exact power of `p`. The last
clause is the example that shows the need of `2 ≤ j` for `p = 2`. -/
theorem powers_near_one :
    (∀ (p : ℕ), p.Prime → ∀ (j : ℕ), 1 ≤ j → (p = 2 → 2 ≤ j) → ∀ u : ℤ, ¬ (p : ℤ) ∣ u →
      ∀ k : ℕ, ∃ v : ℤ, (1 + (p : ℤ) ^ j * u) ^ p ^ k = 1 + (p : ℤ) ^ (j + k) * v ∧
        ¬ (p : ℤ) ∣ v) ∧
    ((3 : ℤ) = 1 + 2 ^ 1 * 1 ∧ (3 : ℤ) ^ 2 = 1 + 2 ^ 3 ∧
      ¬ ∃ v : ℤ, (3 : ℤ) ^ 2 = 1 + 2 ^ (1 + 1) * v ∧ ¬ (2 : ℤ) ∣ v) := by
  refine ⟨fun p hp j hj h2 u hu k => ?_, by norm_num, by norm_num, ?_⟩
  · induction k with
    | zero => exact ⟨u, by rw [pow_zero, pow_one, add_zero], hu⟩
    | succ k ih =>
      obtain ⟨v, hv, hpv⟩ := ih
      obtain ⟨w, hw, hpw⟩ :=
        step hp (j := j + k) (by omega) (fun h => (h2 h).trans (Nat.le_add_right _ _)) hpv
      exact ⟨w, by rw [pow_succ, pow_mul, hv, hw, add_assoc], hpw⟩
  · rintro ⟨v, hv, h⟩
    omega

/-- `x ^ n` is `1` modulo `p ^ e` exactly when `p ^ e` divides `x ^ n - 1`. -/
private theorem pow_eq_one_iff_dvd (p e n : ℕ) (x : ℤ) :
    ((x : ℤ) : ZMod (p ^ e)) ^ n = 1 ↔ (p : ℤ) ^ e ∣ x ^ n - 1 := by
  rw [← sub_eq_zero, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

private theorem order_near_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) {e : ℕ} (he : j ≤ e) :
    ∃ a : (ZMod (p ^ e))ˣ,
      (a : ZMod (p ^ e)) = ((1 + (p : ℤ) ^ j * u : ℤ) : ZMod (p ^ e)) ∧
      orderOf a = p ^ (e - j) := by
  have hunit : IsUnit ((1 + (p : ℤ) ^ j * u : ℤ) : ZMod (p ^ e)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    refine IsCoprime.pow_left ⟨-((p : ℤ) ^ (j - 1) * u), 1, ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  obtain ⟨a, ha⟩ := hunit
  refine ⟨a, ha, ?_⟩
  rw [← orderOf_units, ha]
  have lemmaAt := powers_near_one.1 p hp j hj h2 u hu
  have hdvd : orderOf ((1 + (p : ℤ) ^ j * u : ℤ) : ZMod (p ^ e)) ∣ p ^ (e - j) := by
    obtain ⟨v, hv, -⟩ := lemmaAt (e - j)
    rw [orderOf_dvd_iff_pow_eq_one, pow_eq_one_iff_dvd, hv, Nat.add_sub_cancel' he,
      add_sub_cancel_left]
    exact Dvd.intro _ rfl
  obtain ⟨i, hi, horder⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rw [horder]
  rcases hi.eq_or_lt with h | h
  · rw [h]
  · exfalso
    -- then `x ^ p ^ (e - j - 1)` is `1` modulo `p ^ e`, against the exact power in the lemma
    have hone : ((1 + (p : ℤ) ^ j * u : ℤ) : ZMod (p ^ e)) ^ p ^ (e - j - 1) = 1 := by
      rw [show e - j - 1 = i + (e - j - 1 - i) by omega, pow_add, pow_mul, ← horder,
        pow_orderOf_eq_one, one_pow]
    obtain ⟨v, hv, hpv⟩ := lemmaAt (e - j - 1)
    rw [pow_eq_one_iff_dvd, hv, add_sub_cancel_left] at hone
    obtain ⟨c, hc⟩ := hone
    refine hpv ⟨c, ?_⟩
    have hne : (p : ℤ) ^ (j + (e - j - 1)) ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    refine mul_left_cancel₀ hne (hc.trans ?_)
    rw [← mul_assoc, ← pow_succ, show j + (e - j - 1) + 1 = e by omega]

/-- Atom `grp.homs.order-of-one-plus-p.proof-read-off-the-exponent`. The order divides `p ^ (e - j)`
by the lemma, so it is a power of `p`, and a smaller one contradicts the exact exponent at
`k = e - j - 1`. -/
theorem order_of_one_plus_p :
    (∀ (p : ℕ), p.Prime → ∀ (j : ℕ), 1 ≤ j → (p = 2 → 2 ≤ j) → ∀ u : ℤ, ¬ (p : ℤ) ∣ u →
      ∀ e : ℕ, j ≤ e → ∃ a : (ZMod (p ^ e))ˣ,
        (a : ZMod (p ^ e)) = ((1 + (p : ℤ) ^ j * u : ℤ) : ZMod (p ^ e)) ∧
        orderOf a = p ^ (e - j)) ∧
    (∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ e : ℕ, 1 ≤ e → ∃ a : (ZMod (p ^ e))ˣ,
      (a : ZMod (p ^ e)) = 1 + (p : ZMod (p ^ e)) ∧ orderOf a = p ^ (e - 1)) ∧
    (∀ e : ℕ, 2 ≤ e → ∃ a : (ZMod (2 ^ e))ˣ,
      (a : ZMod (2 ^ e)) = 5 ∧ orderOf a = 2 ^ (e - 2)) := by
  refine ⟨fun p hp j hj h2 u hu e he => order_near_one hp hj h2 hu he,
    fun p hp hp2 e he => ?_, fun e he => ?_⟩
  · have hu : ¬ (p : ℤ) ∣ 1 := fun h =>
      hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast h))
    obtain ⟨a, ha, h⟩ := order_near_one hp le_rfl (fun h => absurd h hp2) hu he
    exact ⟨a, by rw [ha]; push_cast; ring, h⟩
  · obtain ⟨a, ha, h⟩ := order_near_one Nat.prime_two (j := 2) (u := 1) (by norm_num)
      (fun _ => le_rfl) (by norm_num) he
    exact ⟨a, by rw [ha]; push_cast; norm_num, h⟩

end Arche.Lessons.GroupProofs.Homomorphisms.UnitsNearOne
