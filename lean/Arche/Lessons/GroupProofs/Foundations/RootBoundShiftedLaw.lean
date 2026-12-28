import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The root bound modulo a prime, the shifted power law and the square law

Polynomials are written through their coefficients, so that the induction on the degree and the
quotient by `X - r` are visible.
-/

namespace Arche.Lessons.GroupProofs.Foundations.RootBoundShiftedLaw

open Finset

/-! ### The root bound -/

section RootBound

variable {R : Type*} [CommRing R]

/-- The value at `x` of the polynomial `c₀ + c₁ X + ... + c_d X^d`. -/
def value (c : ℕ → R) (d : ℕ) (x : R) : R := ∑ k ∈ range (d + 1), c k * x ^ k

/-- The coefficients of the quotient `q` with `f(x) - f(r) = (x - r) q(x)`: the coefficient of `X^j`
collects `c_{k+1} r^(k-j)` for `j ≤ k ≤ d`. -/
def quotient (c : ℕ → R) (d : ℕ) (r : R) (j : ℕ) : R :=
  ∑ k ∈ range (d + 1), if j ≤ k then c (k + 1) * r ^ (k - j) else 0

/-- The top coefficient of the quotient comes from the term `k = d` only. -/
theorem quotient_top (c : ℕ → R) (d : ℕ) (r : R) : quotient c d r d = c (d + 1) := by
  unfold quotient
  rw [sum_eq_single d]
  · simp
  · intro k hk hkd
    have : k < d + 1 := mem_range.mp hk
    exact ite_eq_right (by omega)
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h

/-- The quotient, with its terms grouped as in the prose. -/
theorem value_quotient (c : ℕ → R) (d : ℕ) (r x : R) :
    value (quotient c d r) d x =
      ∑ k ∈ range (d + 1), c (k + 1) * ∑ i ∈ range (k + 1), x ^ i * r ^ (k - i) := by
  unfold value quotient
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < d + 1 := mem_range.mp hk
  rw [mul_sum]
  symm
  apply sum_subset_zero_on_sdiff (range_subset_range.mpr hk')
  · intro j hj
    have : ¬ j ≤ k := by
      have := (mem_sdiff.mp hj).2
      rw [mem_range] at this
      omega
    rw [ite_eq_right this, zero_mul]
  · intro j hj
    have : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ite_eq_left this]
    ring

/-- Splitting off one root: `f(x) - f(r) = (x - r) q(x)`. -/
theorem value_sub_value (c : ℕ → R) (d : ℕ) (r x : R) :
    value c (d + 1) x - value c (d + 1) r = (x - r) * value (quotient c d r) d x := by
  rw [value_quotient, mul_sum]
  unfold value
  rw [sum_range_succ' _ (d + 1), sum_range_succ' _ (d + 1), pow_zero, pow_zero, add_sub_add_right_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h := geom_sum₂_mul x r (k + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← mul_sub, ← h]
  ring

/-- The induction on the degree, in any commutative ring without zero divisors. -/
theorem root_bound_of_noZeroDivisors [NoZeroDivisors R] (d : ℕ) :
    ∀ c : ℕ → R, c d ≠ 0 → {x : R | value c d x = 0}.encard ≤ d := by
  induction d with
  | zero =>
    intro c hc
    have : {x : R | value c 0 x = 0} = ∅ := by
      ext x
      simpa [value] using hc
    simp [this]
  | succ d ih =>
    intro c hc
    by_cases h : ∃ r, value c (d + 1) r = 0
    · obtain ⟨r, hr⟩ := h
      have hq := ih (quotient c d r) (by rwa [quotient_top])
      have hsub : {x : R | value c (d + 1) x = 0} ⊆
          insert r {x : R | value (quotient c d r) d x = 0} := by
        intro x hx
        have hprod : (x - r) * value (quotient c d r) d x = 0 := by
          rw [← value_sub_value, hr, show value c (d + 1) x = 0 from hx, sub_zero]
        rcases mul_eq_zero.mp hprod with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr h1
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_insert_le _ _
        _ ≤ (d : ℕ∞) + 1 := by gcongr
        _ = _ := by push_cast; rfl
    · have : {x : R | value c (d + 1) x = 0} = ∅ := by
        ext x
        simpa using fun hx => h ⟨x, hx⟩
      simp [this]

end RootBound

/-- Atom `grp.foundations.root-bound-mod-p.proof-split-off-one-root`.
Reduction modulo `p` turns the claim into the one for the ring of residue classes, in which a
product vanishes only if a factor does. There one root is split off and the degree drops by one. -/
theorem root_bound_mod_p :
    (∀ p : ℕ, p.Prime → ∀ (d : ℕ) (c : ℕ → ℤ), ¬ (p : ℤ) ∣ c d →
      (∀ x y : ℤ, x ≡ y [ZMOD p] → (value c d x ≡ 0 [ZMOD p] ↔ value c d y ≡ 0 [ZMOD p])) ∧
      {a : ZMod p | ∃ x : ℤ, (x : ZMod p) = a ∧ value c d x ≡ 0 [ZMOD p]}.encard ≤ d) ∧
    (∀ p : ℕ, p.Prime → ∀ d : ℕ, 1 ≤ d →
      {a : ZMod p | ∃ x : ℤ, (x : ZMod p) = a ∧ x ^ d ≡ 1 [ZMOD p]}.encard ≤ d) ∧
    (∀ (R : Type*) [CommRing R] [NoZeroDivisors R] (d : ℕ) (c : ℕ → R), c d ≠ 0 →
      {x : R | value c d x = 0}.encard ≤ d) := by
  have cast : ∀ (p d : ℕ) (c : ℕ → ℤ) (x : ℤ),
      value c d x ≡ 0 [ZMOD p] ↔ value (fun k => (c k : ZMod p)) d (x : ZMod p) = 0 := by
    intro p d c x
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [value]
  have main : ∀ p : ℕ, p.Prime → ∀ (d : ℕ) (c : ℕ → ℤ), ¬ (p : ℤ) ∣ c d →
      {a : ZMod p | ∃ x : ℤ, (x : ZMod p) = a ∧ value c d x ≡ 0 [ZMOD p]}.encard ≤ d := by
    intro p hp d c hc
    have := Fact.mk hp
    refine le_trans (Set.encard_le_encard ?_)
      (root_bound_of_noZeroDivisors d (fun k => (c k : ZMod p))
        fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    rintro _ ⟨x, rfl, hx⟩
    exact (cast p d c x).mp hx
  refine ⟨fun p hp d c hc => ⟨fun x y hxy => ?_, main p hp d c hc⟩, fun p hp d hd => ?_,
    fun R _ _ d c hc => root_bound_of_noZeroDivisors d c hc⟩
  · rw [cast, cast, (ZMod.intCast_eq_intCast_iff x y p).mpr hxy]
  · -- the polynomial `X ^ d - 1`
    let c : ℕ → ℤ := fun k => (if k = d then 1 else 0) - (if k = 0 then 1 else 0)
    have hd0 : d ≠ 0 := by omega
    have hcd : c d = 1 := by simp [c, hd0]
    have hval : ∀ x : ℤ, value c d x = x ^ d - 1 := by
      intro x
      simp [value, c, sub_mul, sum_sub_distrib]
    have hlead : ¬ (p : ℤ) ∣ c d := by
      rw [hcd]
      intro h
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
    refine le_trans (Set.encard_le_encard ?_) (main p hp d c hlead)
    rintro a ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    rw [hval]
    simpa using h.sub_right 1

/-! ### The shifted law -/

variable {G : Type*} [Group G]

/-- The consequence: cancel the outer factors `a` and `b`, or multiply by them again. -/
theorem outer_factors {a b : G} {n : ℤ} (h : (a * b) ^ n = a * (b * a) ^ (n - 1) * b) :
    (a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1) := by
  have ha : a ^ n = a * a ^ (n - 1) := by rw [← zpow_one_add]; congr 1; ring
  have hb : b ^ n = b ^ (n - 1) * b := by rw [← zpow_add_one]; congr 1; ring
  have hab : a ^ n * b ^ n = a * (a ^ (n - 1) * b ^ (n - 1)) * b := by
    rw [ha, hb]; simp only [mul_assoc]
  rw [h, hab]
  exact ⟨fun e => mul_left_cancel (mul_right_cancel e), fun e => by rw [e]⟩

/-- The word `abab...ab` is `a`, then the pairs `ba`, then `b`. -/
theorem regroup {M : Type*} (a b : M) (k : ℕ) :
    (List.replicate (k + 1) [a, b]).flatten =
      [a] ++ (List.replicate k [b, a]).flatten ++ [b] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ (n := k), List.flatten_cons]
    simp

/-- The product of a word of `k` equal pairs is a `k`-th power. -/
theorem prod_pairs (x y : G) (k : ℕ) : (List.replicate k [x, y]).flatten.prod = (x * y) ^ k := by
  simp [List.prod_flatten]

/-- Atom `grp.foundations.shifted-power-law.proof-regroup-the-word`.
For positive exponents the word is regrouped; exponent zero and negative exponents use the
inverse of a product and the case already proved. -/
theorem shifted_by_regrouping (a b : G) (n : ℤ) :
    (a * b) ^ n = a * (b * a) ^ (n - 1) * b ∧
      ((a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1)) := by
  have pos : ∀ k : ℕ, (a * b) ^ (k + 1) = a * (b * a) ^ k * b := by
    intro k
    rw [← prod_pairs, regroup, List.prod_append, List.prod_append, prod_pairs]
    simp
  have shifted : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      have left : (a * b) ^ (-((k : ℤ) + 1)) = b⁻¹ * (b * a) ^ (-((k : ℤ) + 1)) * b := by
        calc (a * b) ^ (-((k : ℤ) + 1)) = ((a * b) ^ (k + 1))⁻¹ := by
              rw [zpow_neg]; exact_mod_cast rfl
          _ = (a * (b * a) ^ k * b)⁻¹ := by rw [pos]
          _ = b⁻¹ * (b * a) ^ (-(k : ℤ)) * a⁻¹ := by
              rw [mul_inv_rev, mul_inv_rev, zpow_neg, zpow_natCast]; simp only [mul_assoc]
          _ = b⁻¹ * ((b * a) ^ (-((k : ℤ) + 1)) * (b * a)) * a⁻¹ := by
              rw [← zpow_add_one]; congr 3; ring
          _ = _ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      have right : a * (b * a) ^ (-((k : ℤ) + 1) - 1) * b =
          b⁻¹ * (b * a) ^ (-((k : ℤ) + 1)) * b := by
        rw [show -((k : ℤ) + 1) - 1 = -1 + -((k : ℤ) + 1) by ring, zpow_add, zpow_neg_one,
          mul_inv_rev]
        simp only [← mul_assoc, mul_inv_cancel, one_mul]
      rw [left, right]
    · rw [zpow_zero, zero_sub, zpow_neg_one, mul_inv_rev]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [add_sub_cancel_right, zpow_natCast]
      exact_mod_cast pos k
  exact ⟨shifted, outer_factors shifted⟩

/-- Atom `grp.foundations.shifted-power-law.proof-conjugate-by-a`.
Conjugation by `a` carries the powers of `ba` to those of `ab`; then multiply by `ab`. -/
theorem shifted_by_conjugation (a b : G) (n : ℤ) :
    (a * b) ^ n = a * (b * a) ^ (n - 1) * b ∧
      ((a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1)) := by
  have base : a * (b * a) * a⁻¹ = a * b := by simp [mul_assoc]
  have conj : a * (b * a) ^ (n - 1) * a⁻¹ = (a * b) ^ (n - 1) := by rw [← conj_zpow, base]
  have shifted : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
    calc (a * b) ^ n = (a * b) ^ (n - 1) * (a * b) := by rw [← zpow_add_one]; congr 1; ring
      _ = a * (b * a) ^ (n - 1) * a⁻¹ * (a * b) := by rw [conj]
      _ = _ := by simp [mul_assoc]
  exact ⟨shifted, outer_factors shifted⟩

/-- Atom `grp.foundations.square-law-abelian.proof-cancel-outer-factors`.
Expand both squares and cancel the outer letters. -/
theorem square_law (G : Type*) [Group G] :
    (∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a) ∧
      ((∀ a b : G, a * b = b * a) ↔ ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) := by
  have pair : ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a := by
    intro a b
    have h1 : (a * b) ^ 2 = a * (b * a) * b := by rw [pow_two]; simp only [mul_assoc]
    have h2 : a ^ 2 * b ^ 2 = a * (a * b) * b := by rw [pow_two, pow_two]; simp only [mul_assoc]
    rw [h1, h2]
    exact ⟨fun h => (mul_left_cancel (mul_right_cancel h)).symm, fun h => by rw [h]⟩
  exact ⟨pair, forall₂_congr fun a b => (pair a b).symm⟩

end Arche.Lessons.GroupProofs.Foundations.RootBoundShiftedLaw
