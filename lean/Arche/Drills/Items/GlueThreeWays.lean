import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.GlueThreeWays

/-!
Certificates for the drills of `library/drills/dev.ring.spec.glue.three-ways.yaml`. The name `ThreeWays`
belongs to the drills of `dev.ring.circle.degree.three-ways`.
-/

/-! ### Which values can be prescribed? -/

/-- Two integers that leave the same remainder at infinitely many numbers are equal. -/
theorem eq_of_remainders {A : Set ℕ} (hA : A.Infinite) {m n : ℤ} (h : ∀ p ∈ A, m % p = n % p) :
    m = n := by
  by_contra hne
  have h0 : n - m ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  exact hA ((Nat.divisors (n - m).natAbs).finite_toSet.subset fun p hp => Nat.mem_divisors.2
    ⟨Int.natCast_dvd.1 (Int.ModEq.dvd (h p hp)), Int.natAbs_ne_zero.2 h0⟩)

/-- The primes greater than a bound are infinitely many. -/
theorem infinite_above (m : ℕ) : {p : ℕ | p.Prime ∧ m < p}.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (m + b + 1)
    have : p ≤ b := hb ⟨hp, by omega⟩
    omega

/-- Drill `dev.ring.spec.glue.three-ways/remainders-at-all-large-primes`. Such an integer exists in the
first, third and fourth case, and not in the second and the last. Then the explanation: integers with
the same remainder at infinitely many primes are equal; the only integers that satisfy the conditions
at the large primes are `1`, `2` and `0`; the numbers `4`, `2`, `0` do what is asked; and in the last
case the conditions at the odd primes give `n = 1`, with remainder `1` on division by `2`. -/
theorem remainders_at_all_large_primes :
    ((∃ n : ℤ, Even n ∧ n % 3 = 1) ∧
      (¬ ∃ n : ℤ, Even n ∧ ∀ p : ℕ, p.Prime → 10 < p → n % p = 1) ∧
      (∃ n : ℤ, Even n ∧ ∀ p : ℕ, p.Prime → 10 < p → n % p = 2) ∧
      (∃ n : ℤ, 3 ∣ n ∧ ∀ p : ℕ, p.Prime → 10 < p → (p : ℤ) ∣ n) ∧
      ¬ ∃ n : ℤ, (∀ p : ℕ, p.Prime → Odd p → n % p = 1) ∧ n % 2 = 0) ∧
    (∀ A : Set ℕ, A.Infinite → (∀ p ∈ A, p.Prime) → ∀ m n : ℤ, (∀ p ∈ A, m % p = n % p) → m = n) ∧
    (∀ n : ℤ, ((∀ p : ℕ, p.Prime → 10 < p → n % p = 1) ↔ n = 1) ∧
      ((∀ p : ℕ, p.Prime → 10 < p → n % p = 2) ↔ n = 2) ∧
      ((∀ p : ℕ, p.Prime → 10 < p → (p : ℤ) ∣ n) ↔ n = 0) ∧
      ((∀ p : ℕ, p.Prime → Odd p → n % p = 1) ↔ n = 1)) ∧
    (¬ Even (1 : ℤ) ∧ (1 : ℤ) % 2 = 1 ∧ Even (4 : ℤ) ∧ (4 : ℤ) % 3 = 1) := by
  have small : ∀ (k : ℤ) (p : ℕ), 0 ≤ k → k < p → k % p = k := fun k p h h' => Int.emod_eq_of_lt h h'
  have large : ∀ k : ℤ, 0 ≤ k → k ≤ 2 → ∀ n : ℤ,
      (∀ p : ℕ, p.Prime → 10 < p → n % p = k) ↔ n = k := by
    refine fun k h0 h2 n => ⟨fun h => ?_, ?_⟩
    · exact eq_of_remainders (infinite_above 10) fun p hp => by
        rw [h p hp.1 hp.2, small k p h0 (by have := hp.2; omega)]
    · rintro rfl p - hp
      exact small _ p h0 (by omega)
  have zero : ∀ n : ℤ, (∀ p : ℕ, p.Prime → 10 < p → (p : ℤ) ∣ n) ↔ n = 0 := fun n => by
    rw [← large 0 le_rfl (by norm_num) n]
    simp only [Int.dvd_iff_emod_eq_zero]
  have odd : ∀ n : ℤ, (∀ p : ℕ, p.Prime → Odd p → n % p = 1) ↔ n = 1 := by
    refine fun n => ⟨fun h => ?_, ?_⟩
    · exact (large 1 (by norm_num) (by norm_num) n).1 fun p hp h10 =>
        h p hp (hp.odd_of_ne_two (by omega))
    · rintro rfl p hp -
      exact small 1 p (by norm_num) (by exact_mod_cast hp.one_lt)
  have l1 := large 1 (by norm_num) (by norm_num)
  have l2 := large 2 (by norm_num) (by norm_num)
  refine ⟨⟨⟨4, by decide, by norm_num⟩, ?_, ⟨2, by decide, (l2 2).2 rfl⟩,
    ⟨0, dvd_zero _, (zero 0).2 rfl⟩, ?_⟩, fun A hA _ m n => eq_of_remainders hA,
    fun n => ⟨l1 n, l2 n, zero n, odd n⟩, by decide, by norm_num, by decide, by norm_num⟩
  · rintro ⟨n, he, h⟩
    rw [(l1 n).1 h] at he
    exact absurd he (by decide)
  · rintro ⟨n, h, h2⟩
    rw [(odd n).1 h] at h2
    norm_num at h2

/-! ### Which denominators are enough? -/

/-- The rational number `r` is a whole number. -/
def Whole (r : ℚ) : Prop := ∃ k : ℤ, r = k

/-- Every rational number `r` for which `nr` is whole for each `n` in the list is whole. -/
def Enough (l : List ℤ) : Prop := ∀ r : ℚ, (∀ n ∈ l, Whole (n * r)) → Whole r

/-- The prime `p` divides all numbers of the list. -/
def Common (p : ℕ) (l : List ℤ) : Prop := p.Prime ∧ ∀ n ∈ l, (p : ℤ) ∣ n

/-- `1` is a combination of the numbers of the list, with integer coefficients. -/
def Combination (l : List ℤ) : Prop := (1 : ℤ) ∈ Ideal.span {n | n ∈ l}

/-- Without a common prime divisor there is a combination equal to `1`. -/
theorem combination {l : List ℤ} (h : ¬ ∃ p, Common p l) : Combination l := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span {n | n ∈ l})).principal
  have hd : ∀ n ∈ l, g ∣ n := fun n hn => by
    have : n ∈ Ideal.span {n | n ∈ l} := Ideal.subset_span hn
    rw [hg] at this
    exact Ideal.mem_span_singleton.1 this
  have h1 : g.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    exact h ⟨p, hp, fun n hn => (Int.natCast_dvd.2 hpg).trans (hd n hn)⟩
  rw [Combination, hg]
  exact Ideal.mem_span_singleton.2 (Int.isUnit_iff_natAbs_eq.2 h1).dvd

/-- The same combination of the numbers `nr` is `r`, so `r` is whole. -/
theorem enough_of_combination {l : List ℤ} (h : Combination l) : Enough l := by
  intro r hr
  have key : ∀ m ∈ Ideal.span {n | n ∈ l}, Whole (m * r) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm => exact hr m hm
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by push_cast; rw [add_mul, hu, hv]⟩
    | smul c a _ ha =>
      obtain ⟨u, hu⟩ := ha
      exact ⟨c * u, by push_cast [smul_eq_mul]; rw [mul_assoc, hu]⟩
  simpa using key 1 h

/-- For a common prime divisor `p`, the number `1/p` is a counterexample. -/
theorem counterexample {l : List ℤ} {p : ℕ} (h : Common p l) :
    (∀ n ∈ l, Whole (n * (1 / p))) ∧ ¬ Whole (1 / p) := by
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := h.2 n hn
    exact ⟨k, by push_cast; field_simp⟩
  · rintro ⟨k, hk⟩
    have : (p : ℤ) * k = 1 := by
      have : (p : ℚ) * k = 1 := by rw [← hk]; field_simp
      exact_mod_cast this
    exact h.1.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) ⟨k, this.symm⟩)

theorem enough_iff (l : List ℤ) : Enough l ↔ ¬ ∃ p, Common p l :=
  ⟨fun h ⟨_, hp⟩ => (counterexample hp).2 (h _ (counterexample hp).1),
    fun h => enough_of_combination (combination h)⟩

/-- Drill `dev.ring.spec.glue.three-ways/enough-denominators`. The statement is true for the first, the
third and the last list and false for the other two. Then the explanation, for every list of integers:
it is true exactly if no prime divides all numbers of the list; then `1` is a combination of them;
otherwise `1/p` is a counterexample; and powers of the numbers have a common prime divisor only if the
numbers have one. Last, the two combinations and the common divisors `3` and `7`. -/
theorem enough_denominators :
    (Enough [6, 10, 15] ∧ ¬ Enough [12, 18, 27] ∧ Enough [4, 9] ∧ ¬ Enough [14, 21, 35] ∧
      Enough [36 ^ 5, 100 ^ 5, 225 ^ 5]) ∧
    (∀ l : List ℤ, (Enough l ↔ ¬ ∃ p, Common p l) ∧ ((¬ ∃ p, Common p l) → Combination l) ∧
      (∀ p, Common p l → (∀ n ∈ l, Whole (n * (1 / p))) ∧ ¬ Whole (1 / p)) ∧
      ∀ k p : ℕ, Common p (l.map (· ^ k)) → Common p l) ∧
    ((6 : ℤ) + 10 - 15 = 1 ∧ (9 : ℤ) - 2 * 4 = 1 ∧ (¬ ∃ p, Common p [36, 100, 225]) ∧
      Common 3 [12, 18, 27] ∧ Common 7 [14, 21, 35]) := by
  have pow : ∀ (l : List ℤ) (k p : ℕ), Common p (l.map (· ^ k)) → Common p l := fun l k p h =>
    ⟨h.1, fun n hn => (Nat.prime_iff_prime_int.1 h.1).dvd_of_dvd_pow
      (h.2 _ (List.mem_map.2 ⟨n, hn, rfl⟩))⟩
  have not_dvd_one : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1 := fun p hp h =>
    (Nat.prime_iff_prime_int.1 hp).not_dvd_one h
  have n1 : ¬ ∃ p, Common p [6, 10, 15] := by
    rintro ⟨p, hp, h⟩
    refine not_dvd_one p hp ?_
    have := dvd_sub (dvd_add (h 6 (by simp)) (h 10 (by simp))) (h 15 (by simp))
    norm_num at this ⊢
    exact this
  have n3 : ¬ ∃ p, Common p [4, 9] := by
    rintro ⟨p, hp, h⟩
    refine not_dvd_one p hp ?_
    have := dvd_sub (h 9 (by simp)) ((h 4 (by simp)).mul_left 2)
    norm_num at this ⊢
    exact this
  have n5 : ¬ ∃ p, Common p [36, 100, 225] := by
    rintro ⟨p, hp, h⟩
    refine not_dvd_one p hp ?_
    have := dvd_sub (dvd_add (h 100 (by simp)) (h 225 (by simp))) ((h 36 (by simp)).mul_left 9)
    norm_num at this ⊢
    exact this
  have c3 : Common 3 [12, 18, 27] := ⟨by norm_num, by simp⟩
  have c7 : Common 7 [14, 21, 35] := ⟨by norm_num, by simp⟩
  refine ⟨⟨(enough_iff _).2 n1, fun h => (enough_iff _).1 h ⟨3, c3⟩, (enough_iff _).2 n3,
    fun h => (enough_iff _).1 h ⟨7, c7⟩, (enough_iff _).2 ?_⟩,
    fun l => ⟨enough_iff l, combination, fun _ => counterexample, pow l⟩,
    by norm_num, by norm_num, n5, c3, c7⟩
  rintro ⟨p, hp⟩
  exact n5 ⟨p, pow [36, 100, 225] 5 p (by simpa using hp)⟩

/-- `6r`, `10r` and `15r` are whole numbers. -/
def ThreeWhole (r : ℚ) : Prop := Whole (6 * r) ∧ Whole (10 * r) ∧ Whole (15 * r)

/-- Drill `dev.ring.spec.glue.three-ways/coefficients`. Among all rational numbers, `x = -4` is the only
one with `r = xa + b + c` for all such `r`, and `y = -1` the only one with `r = a + b + yc`. Then the
explanation: `x` and `y` are determined by `6x + 10 + 15 = 1` and `6 + 10 + 15y = 1`, and the two
combinations have different coefficients and the same value `r`. -/
theorem coefficients :
    (∀ x : ℚ, (∀ r, ThreeWhole r → r = x * (6 * r) + 10 * r + 15 * r) ↔ x = -4) ∧
    (∀ y : ℚ, (∀ r, ThreeWhole r → r = 6 * r + 10 * r + y * (15 * r)) ↔ y = -1) ∧
    (∀ x : ℚ, (∀ r, ThreeWhole r → r = x * (6 * r) + 10 * r + 15 * r) ↔ 6 * x + 10 + 15 = 1) ∧
    (∀ y : ℚ, (∀ r, ThreeWhole r → r = 6 * r + 10 * r + y * (15 * r)) ↔ 6 + 10 + 15 * y = 1) ∧
    (∀ r : ℚ, -4 * (6 * r) + 10 * r + 15 * r = r ∧ 6 * r + 10 * r + -1 * (15 * r) = r) ∧
    ((-4 : ℚ), (1 : ℚ), (1 : ℚ)) ≠ (1, 1, -1) := by
  have one : ThreeWhole 1 := ⟨⟨6, by norm_num⟩, ⟨10, by norm_num⟩, ⟨15, by norm_num⟩⟩
  refine ⟨fun x => ⟨fun h => ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, fun h r _ => ?_⟩,
    fun y => ⟨fun h => ?_, fun h r _ => ?_⟩, fun r => ⟨by ring, by ring⟩, by norm_num⟩
  · linarith [h 1 one]
  · rintro rfl r -
    ring
  · linarith [h 1 one]
  · rintro rfl r -
    ring
  · linarith [h 1 one]
  · linear_combination -r * h
  · linarith [h 1 one]
  · linear_combination -r * h

/-! ### Glue it yourself -/

/-- `x` is the fraction `a / b` modulo `p`: `b` has an inverse `u` modulo `p`, and `x = au`. -/
def IsFrac (p : ℕ) (a b x : ZMod p) : Prop := ∃ u, b * u = 1 ∧ x = a * u

instance (p : ℕ) [NeZero p] (a b x : ZMod p) : Decidable (IsFrac p a b x) :=
  inferInstanceAs (Decidable (∃ u, b * u = 1 ∧ x = a * u))

/-- Drill `dev.ring.spec.glue.three-ways/glue-in-z-n`. In each row the number given is the only one of
`0, …, n - 1` that is the first fraction modulo the one prime and the second modulo the other. Then the
fractions in the explanation. Last, the recipe of gluing gives the same: extend `b₁/f₁` by `f₁` and
`b₂/f₂` by `f₂`; the new denominators have a combination equal to `1` in `ℤ/n`, and for each such
combination `c₁, c₂` the element `c₁b₁f₁ + c₂b₂f₂` is the number given. -/
theorem glue_in_z_n :
    ((∀ s < 6, IsFrac 3 1 2 (s : ℕ) ∧ IsFrac 2 1 3 (s : ℕ) ↔ s = 5) ∧
      (∀ s < 10, IsFrac 5 1 2 (s : ℕ) ∧ IsFrac 2 0 5 (s : ℕ) ↔ s = 8) ∧
      (∀ s < 15, IsFrac 5 1 3 (s : ℕ) ∧ IsFrac 3 1 5 (s : ℕ) ↔ s = 2)) ∧
    (IsFrac 3 1 2 2 ∧ IsFrac 2 1 3 1 ∧ IsFrac 5 1 2 3 ∧ IsFrac 2 0 5 0 ∧ IsFrac 5 1 3 2 ∧
      (5 : ZMod 3) = 2 ∧ IsFrac 3 1 5 2) ∧
    (((∃ c₁ c₂ : ZMod 6, c₁ * 2 ^ 2 + c₂ * 3 ^ 2 = 1) ∧
        ∀ c₁ c₂ : ZMod 6, c₁ * 2 ^ 2 + c₂ * 3 ^ 2 = 1 → c₁ * (1 * 2) + c₂ * (1 * 3) = 5) ∧
      ((∃ c₁ c₂ : ZMod 10, c₁ * 2 ^ 2 + c₂ * 5 ^ 2 = 1) ∧
        ∀ c₁ c₂ : ZMod 10, c₁ * 2 ^ 2 + c₂ * 5 ^ 2 = 1 → c₁ * (1 * 2) + c₂ * (0 * 5) = 8) ∧
      ((∃ c₁ c₂ : ZMod 15, c₁ * 3 ^ 2 + c₂ * 5 ^ 2 = 1) ∧
        ∀ c₁ c₂ : ZMod 15, c₁ * 3 ^ 2 + c₂ * 5 ^ 2 = 1 → c₁ * (1 * 3) + c₂ * (1 * 5) = 2)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, ⟨⟨1, 1, by decide⟩, by decide⟩,
    ⟨⟨4, 1, by decide⟩, by decide⟩, ⟨⟨4, 1, by decide⟩, by decide +kernel⟩⟩

/-- The fraction `b / f` in the ring of fractions with the powers of `f` as denominators. -/
noncomputable def frac {R : Type*} [CommRing R] (b f : R) : Localization.Away f :=
  IsLocalization.mk' _ b (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f)

/-- The two fractions `b₁/f₁` and `b₂/f₂` become equal in the ring with the powers of `f₁f₂` as
denominators. The two maps are the only ring maps that respect the maps from `R`. -/
def BecomeEqual {R : Type*} [CommRing R] (b₁ f₁ b₂ f₂ : R) : Prop :=
  IsLocalization.Away.awayToAwayRight (P := Localization.Away (f₁ * f₂)) f₁ f₂ (frac b₁ f₁) =
    IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f₁ * f₂)) f₂ f₁ (frac b₂ f₂)

theorem frac_mul {R : Type*} [CommRing R] (b f : R) :
    frac b f * algebraMap R (Localization.Away f) f = algebraMap R _ b :=
  IsLocalization.mk'_spec _ b (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f)

/-- Equality in the ring with the powers of `f₁f₂` as denominators is an equation in `R`. -/
theorem becomeEqual_iff {R : Type*} [CommRing R] (b₁ f₁ b₂ f₂ : R) :
    BecomeEqual b₁ f₁ b₂ f₂ ↔ ∃ M : ℕ, (f₁ * f₂) ^ M * (b₁ * f₂ - b₂ * f₁) = 0 := by
  have h1 := congrArg (IsLocalization.Away.awayToAwayRight
    (P := Localization.Away (f₁ * f₂)) f₁ f₂) (frac_mul b₁ f₁)
  have h2 := congrArg (IsLocalization.Away.awayToAwayLeft
    (P := Localization.Away (f₁ * f₂)) f₂ f₁) (frac_mul b₂ f₂)
  rw [map_mul, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayRight_eq] at h1
  rw [map_mul, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.awayToAwayLeft_eq] at h2
  have hu : IsUnit (algebraMap R (Localization.Away (f₁ * f₂)) (f₁ * f₂)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have e : BecomeEqual b₁ f₁ b₂ f₂ ↔
      algebraMap R (Localization.Away (f₁ * f₂)) (b₁ * f₂) = algebraMap R _ (b₂ * f₁) := by
    rw [BecomeEqual, ← hu.mul_left_inj, map_mul, map_mul, map_mul, ← h1, ← h2]
    constructor <;> intro h <;> linear_combination h
  rw [e, IsLocalization.eq_iff_exists (Submonoid.powers (f₁ * f₂))]
  constructor
  · rintro ⟨⟨_, M, rfl⟩, h⟩
    exact ⟨M, by rw [mul_sub]; exact sub_eq_zero.2 h⟩
  · rintro ⟨M, h⟩
    exact ⟨⟨_, M, rfl⟩, by rw [mul_sub] at h; exact sub_eq_zero.1 h⟩

/-- When an element of `R` is equal to the fraction `b / f`. -/
theorem eq_frac {R : Type*} [CommRing R] {b f x : R} :
    algebraMap R (Localization.Away f) x = frac b f ↔ ∃ m : ℕ, f ^ m * (x * f - b) = 0 := by
  rw [frac, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul,
    IsLocalization.eq_iff_exists (Submonoid.powers f)]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, h⟩
    exact ⟨m, by rw [mul_sub]; exact sub_eq_zero.2 h⟩
  · rintro ⟨m, h⟩
    exact ⟨⟨_, m, rfl⟩, by rw [mul_sub] at h; exact sub_eq_zero.1 h⟩

/-- In `ℤ/6` the element `-1` is not `0/3`. -/
theorem neg_one_ne : algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) (-1) ≠ frac 0 3 := by
  rw [Ne, eq_frac]
  rintro ⟨m, h⟩
  have : ∀ m : ℕ, (3 : ZMod 6) ^ m = 1 ∨ (3 : ZMod 6) ^ m = 3 := fun m => by
    induction m with
    | zero => exact .inl (pow_zero _)
    | succ m ih => rw [pow_succ]; rcases ih with h | h <;> rw [h] <;> decide
  rcases this m with e | e <;> rw [e] at h <;> revert h <;> decide

/-- Drill `dev.ring.spec.glue.three-ways/the-silent-equation`. In every commutative ring the third line
follows from the second, the fourth from the third and the fifth from the fourth. The first line is
what is given, and the second does not follow: in `ℤ/6` with `f₁ = 2`, `f₂ = 3`, `b₁ = 1`, `b₂ = 0` the
fractions become equal and `b₁f₂ ≠ b₂f₁`. What the first line means is an equation with a factor
`(f₁f₂)^M`, and in a domain, with `f₁` and `f₂` not `0`, the second line does follow. In the example
`c₁ = -1`, `c₂ = 1` gives `s = -1`, which is `1/2` and not `0/3`. So with the two fractions exchanged
the claim itself is false. -/
theorem the_silent_equation :
    (∀ (R : Type*) [CommRing R] (f₁ f₂ b₁ b₂ c₁ c₂ : R), c₁ * f₁ + c₂ * f₂ = 1 →
      -- line 3
      (b₁ * f₂ = b₂ * f₁ →
        f₁ * (c₁ * b₁ + c₂ * b₂) = c₁ * b₁ * f₁ + c₂ * b₂ * f₁ ∧
          c₁ * b₁ * f₁ + c₂ * b₂ * f₁ = c₁ * b₁ * f₁ + c₂ * b₁ * f₂) ∧
      -- line 4
      (f₁ * (c₁ * b₁ + c₂ * b₂) = c₁ * b₁ * f₁ + c₂ * b₁ * f₂ →
        f₁ * (c₁ * b₁ + c₂ * b₂) = b₁ * (c₁ * f₁ + c₂ * f₂) ∧ b₁ * (c₁ * f₁ + c₂ * f₂) = b₁) ∧
      -- line 5
      (f₁ * (c₁ * b₁ + c₂ * b₂) = b₁ →
        algebraMap R (Localization.Away f₁) (c₁ * b₁ + c₂ * b₂) = frac b₁ f₁)) ∧
    -- what line 1 means
    (∀ (R : Type*) [CommRing R] (b₁ f₁ b₂ f₂ : R),
      BecomeEqual b₁ f₁ b₂ f₂ ↔ ∃ M : ℕ, (f₁ * f₂) ^ M * (b₁ * f₂ - b₂ * f₁) = 0) ∧
    -- in a domain line 2 follows
    (∀ (R : Type*) [CommRing R] [IsDomain R] (b₁ f₁ b₂ f₂ : R), f₁ ≠ 0 → f₂ ≠ 0 →
      BecomeEqual b₁ f₁ b₂ f₂ → b₁ * f₂ = b₂ * f₁) ∧
    -- in `ℤ/6` it does not
    ((-1 * 2 + 1 * 3 : ZMod 6) = 1 ∧ BecomeEqual (1 : ZMod 6) 2 0 3 ∧
      (1 * 3 : ZMod 6) ≠ 0 * 2 ∧ (-1 * 1 + 1 * 0 : ZMod 6) = -1 ∧
      algebraMap (ZMod 6) (Localization.Away (2 : ZMod 6)) (-1) = frac 1 2 ∧
      algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) (-1) ≠ frac 0 3) ∧
    -- the claim is false for the fractions `0/3` and `1/2`, in this order
    ((1 * 3 + -1 * 2 : ZMod 6) = 1 ∧ BecomeEqual (0 : ZMod 6) 3 1 2 ∧
      algebraMap (ZMod 6) (Localization.Away (3 : ZMod 6)) (1 * 0 + -1 * 1) ≠ frac 0 3) := by
  refine ⟨fun R _ f₁ f₂ b₁ b₂ c₁ c₂ hc => ⟨fun h => ⟨by ring, by linear_combination -c₂ * h⟩,
      fun h => ⟨by linear_combination h, by rw [hc, mul_one]⟩,
      fun h => eq_frac.2 ⟨0, by linear_combination h⟩⟩,
    fun R _ => becomeEqual_iff, fun R _ _ b₁ f₁ b₂ f₂ h1 h2 h => ?_,
    ⟨by decide, (becomeEqual_iff _ _ _ _).2 ⟨1, by decide⟩, by decide, by decide,
      eq_frac.2 ⟨1, by decide⟩, neg_one_ne⟩,
    by decide, (becomeEqual_iff _ _ _ _).2 ⟨1, by decide⟩, ?_⟩
  · obtain ⟨M, hM⟩ := (becomeEqual_iff _ _ _ _).1 h
    exact sub_eq_zero.1 ((mul_eq_zero.1 hM).resolve_left (pow_ne_zero _ (mul_ne_zero h1 h2)))
  · rw [show (1 * 0 + -1 * 1 : ZMod 6) = -1 by decide]
    exact neg_one_ne

end Arche.Drills.Items.GlueThreeWays
