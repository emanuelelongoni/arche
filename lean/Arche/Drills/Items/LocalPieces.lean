import Arche.Lessons.Rings.SplittingFinite
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ring.splitting.finite.local-pieces`.

From `Arche.Lessons.Rings.SplittingFinite` come `piece e`, the ideal of all multiples of `e`;
`Direct I`, which says that the ring is the direct sum of the ideals `I 0, …, I (n - 1)`;
`LocalIdeal I`, which says that the ideal `I` has an identity of its own and is a local ring with it;
and `TrivialIdem R`, which says that `R` has no idempotents besides `0` and `1`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.LocalPieces

open Arche.RingSplitting.FiniteFamily

/-! ### Follow the powers -/

/-- `dev.ring.splitting.finite.local-pieces/first-idempotent`. Among the powers `a, a², a³, …` exactly
one element is its own square: `8` for `2` modulo `28`, `9` for `3` modulo `24`, `1` for `5` modulo `24`
and `0` for `6` modulo `24`. Then the lists of powers in the explanation; `5` is a unit and `6` is
nilpotent modulo `24`. -/
theorem first_idempotent :
    ((∀ x : ZMod 28, ((∃ n, 1 ≤ n ∧ 2 ^ n = x) ∧ x * x = x) ↔ x = 8) ∧
      (∀ x : ZMod 24, ((∃ n, 1 ≤ n ∧ 3 ^ n = x) ∧ x * x = x) ↔ x = 9) ∧
      (∀ x : ZMod 24, ((∃ n, 1 ≤ n ∧ 5 ^ n = x) ∧ x * x = x) ↔ x = 1) ∧
      (∀ x : ZMod 24, ((∃ n, 1 ≤ n ∧ 6 ^ n = x) ∧ x * x = x) ↔ x = 0)) ∧
    ((2 ^ 2 = (4 : ZMod 28) ∧ 2 ^ 3 = (8 : ZMod 28) ∧ 2 ^ 4 = (16 : ZMod 28) ∧
        2 ^ 5 = (4 : ZMod 28) ∧ (64 : ZMod 28) = 8) ∧
      (3 ^ 2 = (9 : ZMod 24) ∧ 3 ^ 3 = (3 : ZMod 24) ∧ (81 : ZMod 24) = 9) ∧
      (5 ^ 2 = (1 : ZMod 24) ∧ IsUnit (5 : ZMod 24)) ∧
      (6 ^ 2 = (12 : ZMod 24) ∧ 6 ^ 3 = (0 : ZMod 24) ∧ IsNilpotent (6 : ZMod 24))) := by
  have h2 : ∀ n, (2 : ZMod 28) ^ (n + 1) ∈ ({2, 4, 8, 16} : Finset (ZMod 28)) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; revert ih; generalize (2 : ZMod 28) ^ (n + 1) = y; revert y; decide
  have h3 : ∀ n, (3 : ZMod 24) ^ (n + 1) ∈ ({3, 9} : Finset (ZMod 24)) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; revert ih; generalize (3 : ZMod 24) ^ (n + 1) = y; revert y; decide
  have h5 : ∀ n, (5 : ZMod 24) ^ (n + 1) ∈ ({5, 1} : Finset (ZMod 24)) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; revert ih; generalize (5 : ZMod 24) ^ (n + 1) = y; revert y; decide
  have h6 : ∀ n, (6 : ZMod 24) ^ (n + 1) ∈ ({6, 12, 0} : Finset (ZMod 24)) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; revert ih; generalize (6 : ZMod 24) ^ (n + 1) = y; revert y; decide
  refine ⟨⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩,
    by decide, by decide, ⟨by decide, IsUnit.of_mul_eq_one 5 (by decide)⟩,
    by decide, by decide, 3, by decide⟩
  · rintro ⟨⟨n, hn, rfl⟩, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h2 n
    revert this h; generalize (2 : ZMod 28) ^ (n + 1) = y; revert y; decide
  · rintro rfl; exact ⟨⟨3, by decide, by decide⟩, by decide⟩
  · rintro ⟨⟨n, hn, rfl⟩, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h3 n
    revert this h; generalize (3 : ZMod 24) ^ (n + 1) = y; revert y; decide
  · rintro rfl; exact ⟨⟨2, by decide, by decide⟩, by decide⟩
  · rintro ⟨⟨n, hn, rfl⟩, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h5 n
    revert this h; generalize (5 : ZMod 24) ^ (n + 1) = y; revert y; decide
  · rintro rfl; exact ⟨⟨2, by decide, by decide⟩, by decide⟩
  · rintro ⟨⟨n, hn, rfl⟩, h⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := h6 n
    revert this h; generalize (6 : ZMod 24) ^ (n + 1) = y; revert y; decide
  · rintro rfl; exact ⟨⟨3, by decide, by decide⟩, by decide⟩

/-- If `a^m = a^(m + p)`, then from the exponent `m` on one may add `p` as often as one likes. -/
theorem add_period {R : Type*} [Monoid R] {a : R} {m p : ℕ} (h : a ^ m = a ^ (m + p)) {n : ℕ}
    (hn : m ≤ n) (t : ℕ) : a ^ (n + p * t) = a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show m + k + p * (t + 1) = (m + p) + (k + p * t) by ring, pow_add, ← h, ← pow_add,
      ← add_assoc, ih]

/-- If `a^m = a^(m + p)`, then `a^(2n) = a^n` for every multiple `n ≥ m` of `p`. -/
theorem idempotent_power {R : Type*} [Monoid R] {a : R} {m p : ℕ} (h : a ^ m = a ^ (m + p)) {n : ℕ}
    (hn : m ≤ n) (hp : p ∣ n) : a ^ (2 * n) = a ^ n := by
  obtain ⟨t, rfl⟩ := hp
  rw [two_mul]
  exact add_period h hn t

/-- If `a⁴ = a⁷`, then every multiple `n ≥ 4` of `3` gives an idempotent `aⁿ`. -/
theorem multiples_of_three {R : Type*} [Ring R] (a : R) (h : a ^ 4 = a ^ 7) (n : ℕ) (hn : 4 ≤ n)
    (hd : 3 ∣ n) : a ^ n * a ^ n = a ^ n := by
  rw [← pow_add, ← two_mul]; exact idempotent_power (p := 3) h hn hd

/-- `dev.ring.splitting.finite.local-pieces/which-exponent`. In every ring, commutative or not, if
`a⁴ = a⁷`, then `a⁶` is idempotent (option 0). For `a = 2` modulo `112` we have `a⁴ = a⁷`, and none of `a³`,
`a⁴`, `a⁷` is idempotent (options 1, 2, 3). Then the explanation: from the exponent `4` on one may add
multiples of `3`; `a¹² = a⁶`; every multiple of `3` that is at least `4` is an exponent that is sure to
work, and for `2` modulo `112` no other exponent `n ≥ 1` works. -/
theorem which_exponent :
    ((∀ (R : Type*) [Ring R] (a : R), a ^ 4 = a ^ 7 → a ^ 6 * a ^ 6 = a ^ 6) ∧
      ∃ a : ZMod 112, a ^ 4 = a ^ 7 ∧ a ^ 3 * a ^ 3 ≠ a ^ 3 ∧ a ^ 4 * a ^ 4 ≠ a ^ 4 ∧
        a ^ 7 * a ^ 7 ≠ a ^ 7 ∧ ∀ n, 1 ≤ n → (a ^ n * a ^ n = a ^ n ↔ 4 ≤ n ∧ 3 ∣ n)) ∧
    (∀ (R : Type*) [Ring R] (a : R), a ^ 4 = a ^ 7 →
      (∀ n t, 4 ≤ n → a ^ (n + 3 * t) = a ^ n) ∧ a ^ 12 = a ^ 6 ∧
      ∀ n, 4 ≤ n → 3 ∣ n → a ^ n * a ^ n = a ^ n) := by
  have h2 : (2 : ZMod 112) ^ 4 = 2 ^ 7 := by decide
  refine ⟨⟨fun R _ a h => multiples_of_three a h 6 (by decide) (by decide), 2, h2, by decide, by decide, by decide,
    fun n h1 => ⟨fun h => ?_, fun h => multiples_of_three 2 h2 n h.1 h.2⟩⟩,
    fun R _ a h => ⟨fun n t hn => add_period (p := 3) h hn t, ?_, multiples_of_three a h⟩⟩
  · by_cases hn : 4 ≤ n
    · refine ⟨hn, ?_⟩
      have e : n = (4 + (n - 4) % 3) + 3 * ((n - 4) / 3) := by omega
      have lt := Nat.mod_lt (n - 4) (show 0 < 3 by decide)
      rw [e, add_period (p := 3) h2 (Nat.le_add_right _ _)] at h
      have : (n - 4) % 3 = 2 := by
        revert h
        interval_cases (n - 4) % 3
        · exact fun h => absurd h (by decide)
        · exact fun h => absurd h (by decide)
        · exact fun _ => rfl
      omega
    · exfalso
      have : n < 4 := by omega
      revert h
      interval_cases n <;> decide
  · exact idempotent_power (p := 3) (n := 6) h (by decide) (by decide)

/-! ### Local or not -/

/-- A commutative ring is local if it has exactly one maximal ideal. -/
def Local (R : Type*) [CommRing R] : Prop := ∃! I : Ideal R, I.IsMaximal

/-- The definition in the drill agrees with the one in Mathlib. -/
theorem local_iff (R : Type*) [CommRing R] : Local R ↔ IsLocalRing R :=
  ⟨IsLocalRing.of_unique_max_ideal, fun _ => IsLocalRing.maximal_ideal_unique R⟩

/-- A ring with one element has no maximal ideal. -/
theorem no_maximal (R : Type*) [CommRing R] [Subsingleton R] (I : Ideal R) : ¬ I.IsMaximal :=
  fun h => h.ne_top (Subsingleton.elim _ _)

/-- A test for the multiples of `p` to form a maximal ideal. -/
theorem maximal_span {R : Type*} [CommRing R] (p : R) (h1 : ¬ ∃ c, c * p = 1)
    (h2 : ∀ x, (¬ ∃ c, c * p = x) → ∃ c d, c * p + d * x = 1) : (Ideal.span {p}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  simp only [Ideal.mem_span_singleton']
  refine ⟨h1, fun J x hJ hx hxJ => ?_⟩
  obtain ⟨c, d, h⟩ := h2 x hx
  rw [← h]
  exact J.add_mem (hJ (Ideal.mem_span_singleton'.2 ⟨c, rfl⟩)) (J.mul_mem_left d hxJ)

/-- For a prime number `p` the multiples of `p` form a maximal ideal of the integers. -/
theorem maximal_int (p : ℕ) (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible

/-- In a local ring the elements that are not units form the only maximal ideal. -/
theorem maximal_iff {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) :
    I.IsMaximal ↔ (I : Set R) = {x | ¬ IsUnit x} := by
  constructor
  · intro h; rw [IsLocalRing.eq_maximalIdeal h]; ext x; simp
  · intro h
    rw [show I = IsLocalRing.maximalIdeal R from SetLike.coe_injective (h.trans (by ext x; simp))]
    infer_instance

/-- `dev.ring.splitting.finite.local-pieces/which-are-local`. The integers modulo `9`, the rational
numbers and `(ℤ/2)[x]/(x²)` have exactly one maximal ideal (options 0, 1, 2). The integers modulo `10`,
the integers and any ring with one element do not (options 3, 4, 5).
Then the explanation. Modulo `9` the elements that are not units are the multiples of `3`, and they form
the only maximal ideal; in `ℚ` it is `{0}`; in the third ring the elements that are not units are `0` and
`x`, and they form the maximal ideal; modulo `10` and in `ℤ` the multiples of `2` and those of `5` form two
different maximal ideals; a ring with one element has none. Last the notes: `5 + 6 = 1` modulo `10` and
`3 + (-2) = 1` in `ℤ`, all four are not units, and a ring with one element has only one ideal. -/
theorem which_are_local :
    (Local (ZMod 9) ∧ Local ℚ ∧ Local Four.D ∧ ¬ Local (ZMod 10) ∧ ¬ Local ℤ ∧
      ∀ (R : Type*) [CommRing R] [Subsingleton R], ¬ Local R) ∧
    ((∀ x : ZMod 9, ¬ IsUnit x ↔ 3 ∣ x) ∧
      (∀ I : Ideal (ZMod 9), I.IsMaximal ↔ I = Ideal.span {3}) ∧
      (∀ I : Ideal ℚ, I.IsMaximal ↔ I = ⊥) ∧
      (∀ x : Four.D, ¬ IsUnit x ↔ x = 0 ∨ x = AdjoinRoot.root _) ∧
      (∀ I : Ideal Four.D, I.IsMaximal ↔ (I : Set Four.D) = {0, AdjoinRoot.root _}) ∧
      ((Ideal.span {(2 : ZMod 10)}).IsMaximal ∧ (Ideal.span {(5 : ZMod 10)}).IsMaximal ∧
        Ideal.span {(2 : ZMod 10)} ≠ Ideal.span {5}) ∧
      ((Ideal.span {(2 : ℤ)}).IsMaximal ∧ (Ideal.span {(5 : ℤ)}).IsMaximal ∧
        Ideal.span {(2 : ℤ)} ≠ Ideal.span {5}) ∧
      ∀ (R : Type*) [CommRing R] [Subsingleton R] (I : Ideal R), ¬ I.IsMaximal) ∧
    ((5 : ZMod 10) + 6 = 1 ∧ ¬ IsUnit (5 : ZMod 10) ∧ ¬ IsUnit (6 : ZMod 10)) ∧
    ((3 : ℤ) + -2 = 1 ∧ ¬ IsUnit (3 : ℤ) ∧ ¬ IsUnit (-2 : ℤ)) ∧
    ∀ (R : Type*) [CommRing R] [Subsingleton R] (I J : Ideal R), I = J := by
  -- the integers modulo 9
  have h9 : IsLocalRing (ZMod 9) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact inferInstanceAs (IsLocalRing (ZMod (3 ^ 2)))
  have n9 : ∀ x : ZMod 9, ¬ IsUnit x ↔ 3 ∣ x := by
    simp only [isUnit_iff_exists_inv, dvd_def]; decide
  -- the ring with x² = 0
  have c : Nat.card Four.D = 4 := Four.quadCard Four.degD
  have hD : IsLocalRing Four.D := (Four.good.{0, 0, 0} c Four.dualTable.1).1
  let a : Four.D := AdjoinRoot.root _
  have cp : CharP Four.D 2 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of _) 2 (by decide)
  have a0 : a ≠ 0 := Four.nonzeroRoot Four.degD (Polynomial.monic_X_pow _)
  have aa : a * a = 0 := by
    have eq := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 : Polynomial (ZMod 2)))
    rw [map_pow, AdjoinRoot.mk_X] at eq
    rw [← pow_two]
    exact eq
  have a1 : a ≠ 1 := by intro e; rw [e, one_mul] at aa; exact one_ne_zero aa
  have na : IsNilpotent a := ⟨2, by rw [pow_two, aa]⟩
  have nD : ∀ x : Four.D, ¬ IsUnit x ↔ x = 0 ∨ x = a := by
    intro x
    constructor
    · intro h
      rcases Four.four c a0 a1 x with e | e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ isUnit_one) h
      · exact Or.inr e
      · exact absurd (e ▸ na.isUnit_one_add) h
    · rintro (rfl | rfl)
      · exact not_isUnit_zero
      · exact na.not_isUnit
  have hZ := integers
  have m2 : (Ideal.span {(2 : ZMod 10)}).IsMaximal := maximal_span _ (by decide) (by decide)
  have m5 : (Ideal.span {(5 : ZMod 10)}).IsMaximal := maximal_span _ (by decide) (by decide)
  have ne10 : Ideal.span {(2 : ZMod 10)} ≠ Ideal.span {5} := by
    intro h
    have : (2 : ZMod 10) ∈ Ideal.span {5} := h ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton'] at this
    revert this; decide
  refine ⟨⟨(local_iff _).2 h9, (local_iff _).2 inferInstance, (local_iff _).2 hD,
      fun h => ne10 (h.unique m2 m5), fun h => hZ.2 ((local_iff _).1 h),
      fun R _ _ h => no_maximal R _ h.exists.choose_spec⟩,
    ⟨n9, fun I => ?_, fun I => ?_, nD, fun I => ?_, ⟨m2, m5, ne10⟩,
      ⟨maximal_int 2 (by decide), maximal_int 5 (by decide), fun h => ?_⟩, no_maximal⟩,
    ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, fun R _ _ I J => Subsingleton.elim _ _⟩
  · rw [maximal_iff]
    have : {x : ZMod 9 | ¬ IsUnit x} = (Ideal.span {(3 : ZMod 9)} : Ideal (ZMod 9)) := by
      ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_span_singleton]; exact n9 x
    rw [this, SetLike.coe_set_eq]
  · refine ⟨fun h => (eq_bot_or_eq_top I).resolve_right h.ne_top, ?_⟩
    rintro rfl; exact Ideal.bot_isMaximal
  · rw [maximal_iff]
    have : {x : Four.D | ¬ IsUnit x} = {0, a} := by ext x; exact nD x
    rw [this]
  · have : (2 : ℤ) ∈ Ideal.span {5} := h ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_span_singleton] at this
    revert this; decide
  · rw [isUnit_iff_exists_inv]; decide
  · rw [isUnit_iff_exists_inv]; decide
  · rw [Int.isUnit_iff]; decide
  · rw [Int.isUnit_iff]; decide

/-- `dev.ring.splitting.finite.local-pieces/units-and-nilpotents`. Yes: every commutative ring with
`1 ≠ 0`, finite or infinite, in which every element is a unit or nilpotent has exactly one maximal ideal.
Then the steps of the explanation: if `x` and `y` are not units, neither is `x + y`; a multiple of an
element that is not a unit is not a unit; so the elements that are not units are the elements of an
ideal, and every ideal other than the whole ring lies in it. The rational numbers are an infinite
example. -/
theorem units_and_nilpotents :
    (∀ (R : Type*) [CommRing R], (1 : R) ≠ 0 → (∀ x : R, IsUnit x ∨ IsNilpotent x) →
      Local R ∧ (∀ x y : R, ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x + y)) ∧
      (∀ r x : R, ¬ IsUnit x → ¬ IsUnit (r * x)) ∧
      ∃ M : Ideal R, (∀ x, x ∈ M ↔ ¬ IsUnit x) ∧ ∀ I : Ideal R, I ≠ ⊤ → I ≤ M) ∧
    (Infinite ℚ ∧ ∀ x : ℚ, IsUnit x ∨ IsNilpotent x) := by
  refine ⟨fun R _ h1 h => ?_, inferInstance, fun x => ?_⟩
  · have : Nontrivial R := ⟨1, 0, h1⟩
    have loc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self
      fun a => (h a).imp_right IsNilpotent.isUnit_one_sub
    refine ⟨(local_iff R).2 loc, fun x y hx hy => IsLocalRing.nonunits_add hx hy,
      fun r x hx hr => hx (isUnit_of_mul_isUnit_right hr), IsLocalRing.maximalIdeal R,
      fun x => by simp, fun I hI => IsLocalRing.le_maximalIdeal hI⟩
  · by_cases hx : x = 0
    · exact Or.inr (hx ▸ IsNilpotent.zero)
    · exact Or.inl (isUnit_iff_ne_zero.2 hx)

/-- `dev.ring.splitting.finite.local-pieces/where-finiteness-enters`.
The first line does not follow: `0` and `1` are the only idempotents of `ℤ`, the powers of `3` are all
different, and `3` is neither a unit nor nilpotent. So the claim is false as well.
In every commutative ring whose only idempotents are `0` and `1` the other lines hold for every element
`a` for which the first one does: there are multiples `n` of `p` with `n ≥ m`, for each of them
`a^(2n) = a^n`, so `a^n` is `0` or `1`; in the first case `a` is nilpotent, and in the second `a^(n - 1)` is
an inverse of `a`. So `a` is a unit or nilpotent. In a finite ring the first line holds. -/
theorem where_finiteness_enters :
    (TrivialIdem ℤ ∧ (¬ ∃ m p : ℕ, 1 ≤ m ∧ 1 ≤ p ∧ (3 : ℤ) ^ m = 3 ^ (m + p)) ∧
      ¬ (IsUnit (3 : ℤ) ∨ IsNilpotent (3 : ℤ))) ∧
    (∀ (R : Type*) [CommRing R], TrivialIdem R → ∀ (a : R) (m p : ℕ), 1 ≤ m → 1 ≤ p →
      a ^ m = a ^ (m + p) →
      (∃ n, p ∣ n ∧ m ≤ n) ∧
      (∀ n, p ∣ n → m ≤ n → a ^ (2 * n) = a ^ n ∧ (a ^ n = 0 ∨ a ^ n = 1) ∧
        (a ^ n = 0 → IsNilpotent a) ∧ (a ^ n = 1 → a * a ^ (n - 1) = 1)) ∧
      (IsUnit a ∨ IsNilpotent a)) ∧
    (∀ (R : Type*) [CommRing R] [Finite R] (a : R),
      ∃ m p : ℕ, 1 ≤ m ∧ 1 ≤ p ∧ a ^ m = a ^ (m + p)) := by
  refine ⟨⟨integers.1, ?_, ?_⟩, fun R _ hR a m p hm hp h => ?_, fun R _ _ a => ?_⟩
  · rintro ⟨m, p, -, hp, h⟩
    have := pow_right_injective₀ (show (0 : ℤ) < 3 by decide) (by decide) h
    omega
  · rintro (h | h)
    · rw [Int.isUnit_iff] at h; revert h; decide
    · exact absurd h.eq_zero (by decide)
  · have ex : ∃ n, p ∣ n ∧ m ≤ n := ⟨p * m, dvd_mul_right _ _, Nat.le_mul_of_pos_left _ hp⟩
    have all : ∀ n, p ∣ n → m ≤ n → a ^ (2 * n) = a ^ n ∧ (a ^ n = 0 ∨ a ^ n = 1) ∧
        (a ^ n = 0 → IsNilpotent a) ∧ (a ^ n = 1 → a * a ^ (n - 1) = 1) := by
      intro n hd hn
      have e := idempotent_power h hn hd
      refine ⟨e, hR _ (by rw [← pow_add, ← two_mul, e]), fun h => ⟨n, h⟩, fun h => ?_⟩
      rw [← pow_succ', Nat.sub_add_cancel (hm.trans hn), h]
    refine ⟨ex, all, ?_⟩
    obtain ⟨n, hd, hn⟩ := ex
    obtain ⟨-, z | o, nil, inv⟩ := all n hd hn
    · exact Or.inr (nil z)
    · exact Or.inl (IsUnit.of_mul_eq_one _ (inv o))
  · obtain ⟨i, j, ne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => a ^ (n + 1)
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact ⟨i + 1, j - i, by omega, by omega, by
        rw [show i + 1 + (j - i) = j + 1 by omega]; exact h⟩
    · exact ⟨j + 1, i - j, by omega, by omega, by
        rw [show j + 1 + (i - j) = i + 1 by omega]; exact h.symm⟩

/-! ### How many idempotents? -/

/-- A product of local rings over any finite index set has `2` to the number of factors idempotents. -/
theorem count_product {ι : Type*} [Finite ι] (B : ι → Type*) [∀ i, CommRing (B i)]
    [∀ i, IsLocalRing (B i)] : Nat.card {x : ∀ i, B i // x * x = x} = 2 ^ Nat.card ι := by
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  rw [← (localIdempotents.{_, 0} fun i => B (e i)).2.2]
  let p := RingEquiv.piCongrLeft B e
  exact (Nat.card_congr (p.toEquiv.subtypeEquiv fun x => by
    change _ ↔ p x * p x = p x
    rw [← map_mul, p.injective.eq_iff])).symm

/-- If a commutative ring is the direct sum of `n` ideals that are local rings, then it has `2^n`
idempotents. -/
theorem count_direct {A : Type*} [CommRing A] {n : ℕ} {I : Fin n → Ideal A} (d : Direct I)
    (l : ∀ i, LocalIdeal (I i)) : Nat.card {x : A // x * x = x} = 2 ^ n := by
  obtain ⟨a, ha, rfl⟩ := backward d
  choose u h loc using l
  let inst : ∀ i, CommRing (piece (a i)) := fun i => internal _ (u i) (h i)
  have hl : ∀ i, IsLocalRing (piece (a i)) := loc
  have c := count_product fun i => piece (a i)
  rw [Nat.card_fin] at c
  rw [← c]
  let p := assemble ha
  refine Nat.card_congr (p.toEquiv.subtypeEquiv fun x => ?_)
  constructor
  · intro e
    exact (map_mul p x x).symm.trans (congrArg p e)
  · intro e
    exact p.injective ((map_mul p x x).trans e)

/-- For `n ≥ 1` the number of idempotents modulo `n` is `2` to the number of primes that divide `n`,
and `ℤ/n` is a product of local rings, one for each of these primes. -/
theorem count_modulo (n : ℕ) (hn : n ≠ 0) :
    (∀ p : n.primeFactors, IsLocalRing (ZMod ((p : ℕ) ^ n.factorization p))) ∧
    Nonempty (ZMod n ≃+* ∀ p : n.primeFactors, ZMod ((p : ℕ) ^ n.factorization p)) ∧
    Nat.card {x : ZMod n // x * x = x} = 2 ^ n.primeFactors.card := by
  have loc : ∀ p : n.primeFactors, IsLocalRing (ZMod ((p : ℕ) ^ n.factorization p)) := by
    rintro ⟨p, hp⟩
    have hp' := Nat.mem_primeFactors.1 hp
    have : Fact p.Prime := ⟨hp'.1⟩
    have : NeZero (n.factorization p) := ⟨(hp'.1.factorization_pos_of_dvd hn hp'.2.1).ne'⟩
    exact inferInstance
  let e := ZMod.equivPi n hn
  refine ⟨loc, ⟨e⟩, ?_⟩
  have c := count_product fun p : n.primeFactors => ZMod ((p : ℕ) ^ n.factorization p)
  rw [Nat.card_eq_fintype_card (α := n.primeFactors), Fintype.card_coe] at c
  rw [← c]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change _ ↔ e x * e x = e x
    rw [← map_mul, e.injective.eq_iff])

/-- `dev.ring.splitting.finite.local-pieces/modulo-n`. The number of elements that are equal to their own
square is `2`, `4`, `8`, `8` modulo `32`, `36`, `60`, `105`. Then the explanation: for every `n ≥ 1` the ring
`ℤ/n` is a product of local rings, one for each prime that divides `n`, and so the number is `2` to the
number of these primes, whatever their powers are; and the four factorisations. -/
theorem modulo_n :
    (Nat.card {x : ZMod 32 // x * x = x} = 2 ∧ Nat.card {x : ZMod 36 // x * x = x} = 4 ∧
      Nat.card {x : ZMod 60 // x * x = x} = 8 ∧ Nat.card {x : ZMod 105 // x * x = x} = 8) ∧
    (∀ n : ℕ, n ≠ 0 →
      (∀ p : n.primeFactors, IsLocalRing (ZMod ((p : ℕ) ^ n.factorization p))) ∧
      Nonempty (ZMod n ≃+* ∀ p : n.primeFactors, ZMod ((p : ℕ) ^ n.factorization p)) ∧
      Nat.card {x : ZMod n // x * x = x} = 2 ^ n.primeFactors.card) ∧
    (32 = 2 ^ 5 ∧ 36 = 2 ^ 2 * 3 ^ 2 ∧ 60 = 2 ^ 2 * 3 * 5 ∧ 105 = 3 * 5 * 7) := by
  have f32 : Nat.primeFactors 32 = {2} := by decide +kernel
  have f36 : Nat.primeFactors 36 = {2, 3} := by decide +kernel
  have f60 : Nat.primeFactors 60 = {2, 3, 5} := by decide +kernel
  have f105 : Nat.primeFactors 105 = {3, 5, 7} := by decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, count_modulo, by norm_num⟩
  · rw [(count_modulo 32 (by decide)).2.2, f32]; rfl
  · rw [(count_modulo 36 (by decide)).2.2, f36]; rfl
  · rw [(count_modulo 60 (by decide)).2.2, f60]; rfl
  · rw [(count_modulo 105 (by decide)).2.2, f105]; rfl

/-- `dev.ring.splitting.finite.local-pieces/possible-numbers`. A number `k` is the number of idempotents
of some finite commutative ring exactly when it is a power of `2`, with `2^0 = 1` among them. So `1`, `2`
and `4` are possible (options 0, 1, 3), and `3` and `6` are not (options 2 and 4).
Then the explanation and the note on `3`: a finite commutative ring is the direct sum of `n` ideals that
are local rings, it then has `2^n` idempotents, and `n = 0` exactly for the ring with one element; and in
any commutative ring, if `e` is an idempotent besides `0` and `1`, then `1 - e` is another one. -/
theorem possible_numbers :
    (∀ k : ℕ, (∃ (R : Type) (_ : CommRing R) (_ : Finite R),
        Nat.card {x : R // x * x = x} = k) ↔ ∃ n, k = 2 ^ n) ∧
    ((∃ n, 1 = 2 ^ n) ∧ (∃ n, 2 = 2 ^ n) ∧ (¬ ∃ n, 3 = 2 ^ n) ∧ (∃ n, 4 = 2 ^ n) ∧
      ¬ ∃ n, 6 = 2 ^ n) ∧
    (∀ (R : Type*) [CommRing R] [Finite R], ∃ n, ∃ I : Fin n → Ideal R,
      Direct I ∧ (∀ i, LocalIdeal (I i)) ∧ Nat.card {x : R // x * x = x} = 2 ^ n ∧
        (n = 0 ↔ Subsingleton R)) ∧
    (∀ (R : Type*) [CommRing R] (e : R), e * e = e → e ≠ 0 → e ≠ 1 →
      (1 - e) * (1 - e) = 1 - e ∧ 1 - e ≠ 0 ∧ 1 - e ≠ 1 ∧ 1 - e ≠ e) := by
  have no : ∀ k, k = 3 ∨ k = 6 → ¬ ∃ n, k = 2 ^ n := by
    rintro k hk ⟨n, hn⟩
    have : n < 3 := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ n by omega)
      omega
    interval_cases n <;> omega
  refine ⟨fun k => ⟨?_, ?_⟩, ⟨⟨0, rfl⟩, ⟨1, rfl⟩, no 3 (Or.inl rfl), ⟨2, rfl⟩, no 6 (Or.inr rfl)⟩,
    fun R _ _ => ?_, fun R _ e he h0 h1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨R, _, _, rfl⟩
    obtain ⟨n, I, d, l, -⟩ := finiteProduct R
    exact ⟨n, count_direct d l⟩
  · rintro ⟨n, rfl⟩
    refine ⟨Fin n → ZMod 2, inferInstance, inferInstance, ?_⟩
    simpa using count_product fun _ : Fin n => ZMod 2
  · obtain ⟨n, I, d, l, -, h⟩ := finiteProduct R
    exact ⟨n, I, d, l, count_direct d l, h.trans
      ⟨fun h => subsingleton_of_zero_eq_one h.symm, fun _ => Subsingleton.elim _ _⟩⟩
  · linear_combination he
  · exact sub_ne_zero.2 h1.symm
  · exact fun h => h0 (sub_eq_self.1 h)
  · intro h
    have z : e * (1 - e) = 0 := by linear_combination -he
    rw [h, he] at z
    exact h0 z

/-- `dev.ring.splitting.finite.local-pieces/from-the-list`. In `ℤ/30` exactly one element has the given
remainders, and it is `21`, `16`, `25`; each is idempotent. Then the explanation: `15`, `10`, `6` are
idempotent, and they are `1` modulo `2`, modulo `3`, modulo `5` and `0` modulo the two other primes; the
three sums; and `21² = 441 = 14 · 30 + 21`. -/
theorem from_the_list :
    ((∀ x < 30, (x % 2 = 1 ∧ x % 5 = 1 ∧ x % 3 = 0) ↔ x = 21) ∧
      (∀ x < 30, (x % 3 = 1 ∧ x % 5 = 1 ∧ x % 2 = 0) ↔ x = 16) ∧
      (∀ x < 30, (x % 2 = 1 ∧ x % 3 = 1 ∧ x % 5 = 0) ↔ x = 25)) ∧
    ((21 : ZMod 30) * 21 = 21 ∧ (16 : ZMod 30) * 16 = 16 ∧ (25 : ZMod 30) * 25 = 25) ∧
    ((15 : ZMod 30) * 15 = 15 ∧ (10 : ZMod 30) * 10 = 10 ∧ (6 : ZMod 30) * 6 = 6) ∧
    ((15 % 2 = 1 ∧ 15 % 3 = 0 ∧ 15 % 5 = 0) ∧ (10 % 2 = 0 ∧ 10 % 3 = 1 ∧ 10 % 5 = 0) ∧
      (6 % 2 = 0 ∧ 6 % 3 = 0 ∧ 6 % 5 = 1)) ∧
    (15 + 6 = 21 ∧ 10 + 6 = 16 ∧ 15 + 10 = 25) ∧ 21 ^ 2 = 441 ∧ 441 = 14 * 30 + 21 := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, by decide, by decide, by decide,
    by decide, by decide, by decide⟩ <;> omega

/-! ### In how many ways? -/

section Ways

variable {A : Type*} [CommRing A]

/-- `S` is a way to write the ring as a direct sum of ideals. `S` is the list of the terms without their
order. -/
def Splitting (S : Multiset (Ideal A)) : Prop :=
  ∃ n, ∃ I : Fin n → Ideal A, Direct I ∧ S = Finset.univ.val.map I

/-- An idempotent is determined by the ideal of its multiples. -/
theorem piece_injective {e f : A} (he : e * e = e) (hf : f * f = f) (h : piece e = piece f) :
    e = f := by
  have h1 : e * f = e := (unitPiece hf).2 e (h ▸ (unitPiece he).1)
  have h2 : f * e = f := (unitPiece he).2 f (h ▸ (unitPiece hf).1)
  rw [← h1, mul_comm, h2]

/-- Only `0` generates the ideal `{0}`. -/
theorem piece_eq_bot (e : A) : piece e = ⊥ ↔ e = 0 := by
  constructor
  · intro h
    have : e ∈ piece e := ⟨1, one_mul e⟩
    rw [h] at this
    exact this
  · rintro rfl
    ext x
    exact ⟨fun ⟨r, hr⟩ => by simpa using hr.symm, fun hx => ⟨0, by simpa using hx.symm⟩⟩

/-- To split a commutative ring into two ideals different from `{0}` is to choose an idempotent `e`
besides `0` and `1`, with its partner `1 - e`. -/
theorem splitting_two (S : Multiset (Ideal A)) :
    (Splitting S ∧ S.card = 2 ∧ ⊥ ∉ S) ↔
      ∃ e : A, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧ S = {piece e, piece (1 - e)} := by
  constructor
  · rintro ⟨⟨n, J, d, rfl⟩, hc, hb⟩
    obtain rfl : n = 2 := by simpa using hc
    obtain ⟨b, hf, rfl⟩ := backward d
    have t : b 0 + b 1 = 1 := by simpa using hf.total
    have b1 : b 1 = 1 - b 0 := by linear_combination t
    simp only [Multiset.mem_map, not_exists, not_and, piece_eq_bot] at hb
    refine ⟨b 0, hf.idem 0, hb 0 (Finset.mem_univ (0 : Fin 2)), fun h => hb 1 (Finset.mem_univ (1 : Fin 2)) ?_, ?_⟩
    · rw [b1, h, sub_self]
    · rw [← b1]; rfl
  · rintro ⟨e, he, h0, h1, rfl⟩
    have z : e * (1 - e) = 0 := by linear_combination -he
    have hf : Frame ![e, 1 - e] := by
      refine ⟨fun _ _ => mul_comm _ _, ?_, ?_, by simp⟩
      · intro i; fin_cases i
        · exact he
        · change (1 - e) * (1 - e) = 1 - e; linear_combination he
      · intro i j ne
        fin_cases i <;> fin_cases j
        · exact absurd rfl ne
        · exact z
        · exact (mul_comm _ _).trans z
        · exact absurd rfl ne
    refine ⟨⟨2, _, forward hf, rfl⟩, rfl, ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨fun h => h0 ((piece_eq_bot e).1 h.symm),
      fun h => h1 (sub_eq_zero.1 ((piece_eq_bot _).1 h.symm)).symm⟩

/-- The multiples of the sum of two idempotents with the product `0` are the sums of their multiples. -/
theorem piece_add {e f : A} (he : e * e = e) (hf : f * f = f) (h : e * f = 0) :
    piece (e + f) = piece e ⊔ piece f := by
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    rw [mul_add]
    exact Submodule.add_mem_sup ⟨r, rfl⟩ ⟨r, rfl⟩
  · refine sup_le (nested ?_) (nested ?_)
    · rw [mul_add, he, h, add_zero]
    · rw [mul_add, hf, mul_comm, h, zero_add]

end Ways

/-- `dev.ring.splitting.finite.local-pieces/ways-to-split`. Let a commutative ring `R`, finite or not, be
the direct sum of the ideals `P`, `Q`, `T`, each of which is a local ring. There is `1` way to write `R` as
a direct sum of ideals that are local rings, whatever their number, namely `P`, `Q`, `T`. There are `3` ways
to write it as a direct sum of two ideals different from `{0}`: one piece on one side, and the sum of the
two others on the other. The order of the terms is not counted.
Then the explanation: `R` has `8` idempotents, `6` without `0` and `1`, and to split a commutative ring into
two ideals different from `{0}` is to choose one of them, `e`, and its partner `1 - e`. There is such a
ring, with `8` elements. -/
theorem ways_to_split :
    (∀ (R : Type*) [CommRing R] (P Q T : Ideal R), Direct ![P, Q, T] → LocalIdeal P →
      LocalIdeal Q → LocalIdeal T →
      ({S : Multiset (Ideal R) | Splitting S ∧ ∀ J ∈ S, LocalIdeal J}.ncard = 1 ∧
        {S : Multiset (Ideal R) | Splitting S ∧ S.card = 2 ∧ ⊥ ∉ S}.ncard = 3) ∧
      {S : Multiset (Ideal R) | Splitting S ∧ ∀ J ∈ S, LocalIdeal J} = {{P, Q, T}} ∧
      {S : Multiset (Ideal R) | Splitting S ∧ S.card = 2 ∧ ⊥ ∉ S} =
        {{P, Q ⊔ T}, {Q, P ⊔ T}, {T, P ⊔ Q}} ∧
      Nat.card {x : R // x * x = x} = 8 ∧ {x : R | x * x = x ∧ x ≠ 0 ∧ x ≠ 1}.ncard = 6) ∧
    (∀ (R : Type*) [CommRing R] (S : Multiset (Ideal R)), (Splitting S ∧ S.card = 2 ∧ ⊥ ∉ S) ↔
      ∃ e : R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧ S = {piece e, piece (1 - e)}) ∧
    (∃ (R : Type) (_ : CommRing R) (P Q T : Ideal R), Nat.card R = 8 ∧ Direct ![P, Q, T] ∧
      LocalIdeal P ∧ LocalIdeal Q ∧ LocalIdeal T) := by
  refine ⟨fun R _ P Q T d lP lQ lT => ?_, fun R _ S => splitting_two S, ?_⟩
  · have l : ∀ i, LocalIdeal (![P, Q, T] i) := by
      intro i; fin_cases i
      · exact lP
      · exact lQ
      · exact lT
    have c8 : Nat.card {x : R // x * x = x} = 8 := count_direct d l
    have one : {S : Multiset (Ideal R) | Splitting S ∧ ∀ J ∈ S, LocalIdeal J} = {{P, Q, T}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨n, J, dJ, rfl⟩, lJ⟩
        obtain ⟨rfl, p, hp⟩ := finiteUnique d dJ l fun j => lJ _ (Multiset.mem_map_of_mem _ (by simp))
        have : ![P, Q, T] = J ∘ p := funext hp
        change _ = Finset.univ.val.map ![P, Q, T]
        rw [this, ← Multiset.map_map]
        congr 1
        exact (congrArg Finset.val (Finset.map_univ_equiv p)).symm
      · rintro rfl
        refine ⟨⟨3, _, d, rfl⟩, fun J hJ => ?_⟩
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hJ
        rcases hJ with rfl | rfl | rfl <;> assumption
    obtain ⟨a, ha, e⟩ := backward d
    obtain ⟨x, hx⟩ : ∃ x, x = a 0 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = a 1 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = a 2 := ⟨_, rfl⟩
    have eP : P = piece x := by rw [hx]; exact (congrFun e 0).symm
    have eQ : Q = piece y := by rw [hy]; exact (congrFun e 1).symm
    have eT : T = piece z := by rw [hz]; exact (congrFun e 2).symm
    have xx : x * x = x := by rw [hx]; exact ha.idem 0
    have yy : y * y = y := by rw [hy]; exact ha.idem 1
    have zz : z * z = z := by rw [hz]; exact ha.idem 2
    have xy : x * y = 0 := by rw [hx, hy]; exact ha.orth 0 1 (by decide)
    have xz : x * z = 0 := by rw [hx, hz]; exact ha.orth 0 2 (by decide)
    have yz : y * z = 0 := by rw [hy, hz]; exact ha.orth 1 2 (by decide)
    have tot : x + y + z = 1 := by rw [hx, hy, hz]; simpa [Fin.sum_univ_three] using ha.total
    obtain ⟨x0, tx⟩ := localTest xx (eP ▸ lP)
    obtain ⟨y0, ty⟩ := localTest yy (eQ ▸ lQ)
    obtain ⟨z0, tz⟩ := localTest zz (eT ▸ lT)
    have sx : Q ⊔ T = piece (1 - x) := by
      rw [eQ, eT, ← piece_add yy zz yz]; congr 1; linear_combination tot
    have sy : P ⊔ T = piece (1 - y) := by
      rw [eP, eT, ← piece_add xx zz xz]; congr 1; linear_combination tot
    have sz : P ⊔ Q = piece (1 - z) := by
      rw [eP, eQ, ← piece_add xx yy xy]; congr 1; linear_combination tot
    have x1 : x ≠ 1 := fun h => y0 (by rw [← one_mul y, ← h, xy])
    have y1 : y ≠ 1 := fun h => z0 (by rw [← one_mul z, ← h, yz])
    have z1 : z ≠ 1 := fun h => x0 (by rw [← mul_one x, ← h, xz])
    have two : {S : Multiset (Ideal R) | Splitting S ∧ S.card = 2 ∧ ⊥ ∉ S} =
        {{P, Q ⊔ T}, {Q, P ⊔ T}, {T, P ⊔ Q}} := by
      ext S
      rw [Set.mem_ofPred_eq, splitting_two, sx, sy, sz, eP, eQ, eT]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, ff, f0, f1, rfl⟩
        have hf : f = f * x + f * y + f * z := by linear_combination -f * tot
        have back : ∀ g, f = 1 - g →
            ({piece f, piece (1 - f)} : Multiset (Ideal R)) = {piece g, piece (1 - g)} := by
          rintro g rfl
          rw [sub_sub_cancel, Multiset.pair_comm]
        rcases tx (f * x) ⟨f, rfl⟩ (by rw [mul_mul_mul_comm, ff, xx]) with h1 | h1 <;>
        rcases ty (f * y) ⟨f, rfl⟩ (by rw [mul_mul_mul_comm, ff, yy]) with h2 | h2 <;>
        rcases tz (f * z) ⟨f, rfl⟩ (by rw [mul_mul_mul_comm, ff, zz]) with h3 | h3 <;>
        rw [h1, h2, h3] at hf
        · exact absurd (by simpa using hf) f0
        · right; right; rw [show f = z by simpa using hf]
        · right; left; rw [show f = y by simpa using hf]
        · left; exact back x (by linear_combination hf + tot)
        · left; rw [show f = x by simpa using hf]
        · right; left; exact back y (by linear_combination hf + tot)
        · right; right; exact back z (by linear_combination hf + tot)
        · exact absurd (hf.trans tot) f1
      · rintro (rfl | rfl | rfl)
        · exact ⟨x, xx, x0, x1, rfl⟩
        · exact ⟨y, yy, y0, y1, rfl⟩
        · exact ⟨z, zz, z0, z1, rfl⟩
    have comp : ∀ {g : R}, g * g = g → (1 - g) * (1 - g) = 1 - g := fun h => by
      linear_combination h
    have ne : ∀ {g h k : R}, g * g = g → h * h = h → k * k = k → g * h = 0 → g * k = 0 → g ≠ 0 →
        k ≠ 0 → g + h + k = 1 →
        ({piece g, piece (1 - g)} : Multiset (Ideal R)) ≠ {piece h, piece (1 - h)} := by
      intro g h k gg hh kk gh gk g0 k0 t eq
      have : piece g ∈ ({piece h, piece (1 - h)} : Multiset (Ideal R)) := eq ▸ by simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      rcases this with q | q
      · have q := piece_injective gg hh q
        rw [← q, gg] at gh
        exact g0 gh
      · have q := piece_injective gg (comp hh) q
        exact k0 (by linear_combination t - q)
    refine ⟨⟨by rw [one, Set.ncard_singleton], ?_⟩, one, two, c8, ?_⟩
    · rw [two, sx, sy, sz, eP, eQ, eT, Set.ncard_insert_of_notMem, Set.ncard_pair]
      · exact ne yy zz xx yz (by rw [mul_comm, xy]) y0 x0 (by linear_combination tot)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne xx yy zz xy xz x0 z0 tot,
          ne xx zz yy xz xy x0 y0 (by linear_combination tot)⟩
    · have fin : Finite {x : R // x * x = x} := Nat.finite_of_card_ne_zero (by omega)
      have hs : {x : R | x * x = x ∧ x ≠ 0 ∧ x ≠ 1} = {x : R | x * x = x} \ {0, 1} := by
        ext w; simp [not_or]
      have h01 : (0 : R) ≠ 1 := fun h => x0 (by rw [← mul_one x, ← h, mul_zero])
      have sub : ({0, 1} : Set R) ⊆ {x : R | x * x = x} := by
        rintro w (rfl | rfl) <;> simp
      rw [hs, Set.ncard_sdiff sub, Set.ncard_pair h01, ← Nat.card_coe_set_eq]
      exact congrArg (· - 2) c8
  · obtain ⟨n, I, d, l, -⟩ := finiteProduct (Fin 3 → ZMod 2)
    have h : 2 ^ n = 2 ^ 3 := by
      rw [← count_direct d l]
      simpa using count_product fun _ : Fin 3 => ZMod 2
    obtain rfl := Nat.pow_right_injective le_rfl h
    refine ⟨Fin 3 → ZMod 2, inferInstance, I 0, I 1, I 2, by simp, ?_, l 0, l 1, l 2⟩
    have : ![I 0, I 1, I 2] = I := by ext i : 1; fin_cases i <;> rfl
    rwa [this]

/-- The ring `ℤ/2 × ℤ/2`. -/
abbrev Pairs := ZMod 2 × ZMod 2

/-- The subgroup `{0, x}` of the addition of `ℤ/2 × ℤ/2`. -/
def two (x : Pairs) : AddSubgroup Pairs where
  carrier := {y | y = 0 ∨ y = x}
  zero_mem' := Or.inl rfl
  add_mem' := by revert x; simp only [Set.mem_ofPred_eq]; decide
  neg_mem' := by revert x; simp only [Set.mem_ofPred_eq]; decide

/-- The addition is the direct sum of `H` and `K`: each element is `h + k` in exactly one way. -/
def Sum (H K : Set Pairs) : Prop := ∀ r, ∃! q : Pairs × Pairs, q.1 ∈ H ∧ q.2 ∈ K ∧ q.1 + q.2 = r

/-- A subset with two elements, one of them `0`, is `{0, x}` for some `x ≠ 0`. -/
theorem two_elements (H : Set Pairs) (h0 : 0 ∈ H) (c : H.ncard = 2) :
    ∃ x, x ≠ 0 ∧ H = {0, x} := by
  obtain ⟨u, v, ne, rfl⟩ := Set.ncard_eq_two.1 c
  rcases h0 with rfl | rfl
  · exact ⟨v, ne.symm, rfl⟩
  · exact ⟨u, ne, Set.pair_comm _ _⟩

/-- `dev.ring.splitting.finite.local-pieces/addition-only`. For `R = ℤ/2 × ℤ/2` there are `3` ways to
write the addition as a direct sum of two subgroups with two elements each, and `1` way to write it so
with two ideals. The order is not counted. So option 0 is right and the three other options are wrong.
Then the explanation and the notes: the subgroups with two elements are `{0, x}` for the three elements
`x ≠ 0`; any two different ones of them split the group, so `{0, (1, 1)}` has two partners; it is not an
ideal, since `(1, 1) · (1, 0) = (1, 0)`; `{0, (1, 0)}` and `{0, (0, 1)}` are ideals. -/
theorem addition_only :
    ({S : Set (AddSubgroup Pairs) | ∃ H K : AddSubgroup Pairs, (H : Set Pairs).ncard = 2 ∧
        (K : Set Pairs).ncard = 2 ∧ Sum H K ∧ S = {H, K}}.ncard = 3 ∧
      {S : Set (Ideal Pairs) | ∃ H K : Ideal Pairs, (H : Set Pairs).ncard = 2 ∧
        (K : Set Pairs).ncard = 2 ∧ Sum H K ∧ S = {H, K}}.ncard = 1) ∧
    (∀ H : AddSubgroup Pairs, (H : Set Pairs).ncard = 2 ↔ ∃ x, x ≠ 0 ∧ (H : Set Pairs) = {0, x}) ∧
    (∀ x : Pairs, x ≠ 0 ↔ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1)) ∧
    (∀ x y : Pairs, x ≠ 0 → y ≠ 0 → (Sum {0, x} {0, y} ↔ x ≠ y)) ∧
    ((1, 1) * (1, 0) = ((1, 0) : Pairs) ∧
      (¬ ∃ I : Ideal Pairs, (I : Set Pairs) = {0, (1, 1)}) ∧
      (∃ I : Ideal Pairs, (I : Set Pairs) = {0, (1, 0)}) ∧
      ∃ I : Ideal Pairs, (I : Set Pairs) = {0, (0, 1)}) := by
  have nz : ∀ x : Pairs, x ≠ 0 ↔ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by decide
  have sums : ∀ x y : Pairs, x ≠ 0 → y ≠ 0 → (Sum {0, x} {0, y} ↔ x ≠ y) := by
    unfold Sum
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ExistsUnique]
    set_option synthInstance.maxHeartbeats 200000 in
    set_option synthInstance.maxSize 1000 in
    decide +kernel
  have card : ∀ x : Pairs, x ≠ 0 → ({0, x} : Set Pairs).ncard = 2 :=
    fun x hx => Set.ncard_pair hx.symm
  have ctwo : ∀ x, (two x : Set Pairs) = {0, x} := fun x => rfl
  have inj : ∀ x y, two x = two y → x = y := by
    intro x y h
    have h1 : x ∈ two y := h ▸ (Or.inr rfl : x ∈ two x)
    have h2 : y ∈ two x := h ▸ (Or.inr rfl : y ∈ two y)
    rcases h1 with rfl | h1
    · rcases h2 with h2 | h2 <;> exact h2.symm
    · exact h1
  have no11 : ∀ I : Ideal Pairs, (I : Set Pairs) ≠ {0, (1, 1)} := by
    intro I h
    have h1 : ((1, 1) : Pairs) ∈ (I : Set Pairs) := by rw [h]; simp
    have h2 : ((1, 0) : Pairs) ∈ (I : Set Pairs) := I.mul_mem_left (1, 0) h1
    rw [h] at h2
    revert h2; simp
  have i10 : (piece ((1, 0) : Pairs) : Set Pairs) = {0, (1, 0)} := by
    ext y; change (∃ r, r * (1, 0) = y) ↔ y = 0 ∨ y = (1, 0); revert y; decide
  have i01 : (piece ((0, 1) : Pairs) : Set Pairs) = {0, (0, 1)} := by
    ext y; change (∃ r, r * (0, 1) = y) ↔ y = 0 ∨ y = (0, 1); revert y; decide
  refine ⟨⟨?_, ?_⟩, fun H => ⟨two_elements _ H.zero_mem, fun ⟨x, hx, h⟩ => h ▸ card x hx⟩, nz, sums,
    by decide, fun ⟨I, h⟩ => no11 I h, ⟨_, i10⟩, ⟨_, i01⟩⟩
  · have : {S : Set (AddSubgroup Pairs) | ∃ H K : AddSubgroup Pairs, (H : Set Pairs).ncard = 2 ∧
        (K : Set Pairs).ncard = 2 ∧ Sum H K ∧ S = {H, K}} =
        {{two (1, 0), two (0, 1)}, {two (1, 0), two (1, 1)}, {two (0, 1), two (1, 1)}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨H, K, cH, cK, s, rfl⟩
        obtain ⟨x, hx, eH⟩ := two_elements _ H.zero_mem cH
        obtain ⟨y, hy, eK⟩ := two_elements _ K.zero_mem cK
        rw [eH, eK, sums x y hx hy] at s
        obtain rfl : H = two x := SetLike.coe_injective (eH.trans (ctwo x).symm)
        obtain rfl : K = two y := SetLike.coe_injective (eK.trans (ctwo y).symm)
        rcases (nz x).1 hx with rfl | rfl | rfl <;> rcases (nz y).1 hy with rfl | rfl | rfl <;>
          first
          | exact absurd rfl s
          | exact Or.inl rfl
          | exact Or.inl (Set.pair_comm _ _)
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inl (Set.pair_comm _ _))
          | exact Or.inr (Or.inr rfl)
          | exact Or.inr (Or.inr (Set.pair_comm _ _))
      · have mk : ∀ x y : Pairs, x ≠ 0 → y ≠ 0 → x ≠ y → ∃ H K : AddSubgroup Pairs,
            (H : Set Pairs).ncard = 2 ∧ (K : Set Pairs).ncard = 2 ∧ Sum H K ∧
              ({two x, two y} : Set (AddSubgroup Pairs)) = {H, K} := fun x y hx hy ne =>
          ⟨two x, two y, card x hx, card y hy, (sums x y hx hy).2 ne, rfl⟩
        rintro (rfl | rfl | rfl) <;> exact mk _ _ (by decide) (by decide) (by decide)
    rw [this, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h
      have : two (1, 0) ∈ ({two (0, 1), two (1, 1)} : Set (AddSubgroup Pairs)) := h ▸ by simp
      rcases this with h | h <;> exact absurd (inj _ _ h) (by decide)
    · rintro (h | h)
      · have : two (0, 1) ∈ ({two (1, 0), two (1, 1)} : Set (AddSubgroup Pairs)) := h ▸ by simp
        rcases this with h | h <;> exact absurd (inj _ _ h) (by decide)
      · have : two (1, 0) ∈ ({two (0, 1), two (1, 1)} : Set (AddSubgroup Pairs)) := h ▸ by simp
        rcases this with h | h <;> exact absurd (inj _ _ h) (by decide)
  · rw [Set.ncard_eq_one]
    refine ⟨{piece (1, 0), piece (0, 1)}, ?_⟩
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨H, K, cH, cK, s, rfl⟩
      obtain ⟨x, hx, eH⟩ := two_elements _ H.zero_mem cH
      obtain ⟨y, hy, eK⟩ := two_elements _ K.zero_mem cK
      rw [eH, eK, sums x y hx hy] at s
      rcases (nz x).1 hx with rfl | rfl | rfl <;> rcases (nz y).1 hy with rfl | rfl | rfl
      · exact absurd rfl s
      · rw [SetLike.coe_injective (eH.trans i10.symm), SetLike.coe_injective (eK.trans i01.symm)]
      · exact absurd eK (no11 K)
      · rw [SetLike.coe_injective (eH.trans i01.symm), SetLike.coe_injective (eK.trans i10.symm),
          Set.pair_comm]
      · exact absurd rfl s
      · exact absurd eK (no11 K)
      all_goals exact absurd eH (no11 H)
    · rintro rfl
      refine ⟨_, _, ?_, ?_, ?_, rfl⟩
      · rw [i10]; exact card _ (by decide)
      · rw [i01]; exact card _ (by decide)
      · rw [i10, i01, sums _ _ (by decide) (by decide)]; decide

/-! ### A ring without an end -/

/-- Take the first entry of a sequence apart from the others. -/
def splitFirst : Seq₂ ≃+* ZMod 2 × Seq₂ where
  toFun s := (s 0, fun i => s (i + 1))
  invFun p i := Nat.casesOn i p.1 p.2
  left_inv s := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `dev.ring.splitting.finite.local-pieces/sequences-of-bits`. `Seq₂` is the ring of all sequences with
entries in `ℤ/2`. Every element is idempotent (option 0) and the ring is isomorphic to `ℤ/2 × Seq₂`
(option 1). It is not isomorphic to a product of `n` local rings, for any `n` and any local rings, finite
or not (option 2), and not every element is a unit or nilpotent (option 3): `(1, 0, 0, …)` is neither.
Then the explanation: the sequences that start with `0` form an ideal that is isomorphic to the whole
ring; a product of `n` local rings has `2^n` idempotents, and `Seq₂` has infinitely many. -/
theorem sequences_of_bits :
    ((∀ s : Seq₂, s * s = s) ∧ Nonempty (Seq₂ ≃+* ZMod 2 × Seq₂) ∧
      (∀ (n : ℕ) (B : Fin n → Type*) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)],
        ¬ Nonempty (Seq₂ ≃+* ∀ i, B i)) ∧
      ¬ ∀ s : Seq₂, IsUnit s ∨ IsNilpotent s) ∧
    (∃ I : Ideal Seq₂, (∀ s, s ∈ I ↔ s 0 = 0) ∧ Nonempty (Seq₂ ≃+* I)) ∧
    ((∀ (n : ℕ) (B : Fin n → Type*) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)],
        Nat.card {x : ∀ i, B i // x * x = x} = 2 ^ n) ∧
      {s : Seq₂ | s * s = s}.Infinite) ∧
    (¬ IsUnit (fun i => if i = 0 then 1 else 0 : Seq₂) ∧
      ¬ IsNilpotent (fun i => if i = 0 then 1 else 0 : Seq₂)) := by
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  have idem : ∀ s : Seq₂, s * s = s := fun s => funext fun i => sq (s i)
  have nu : ¬ IsUnit (fun i => if i = 0 then 1 else 0 : Seq₂) := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨t, ht⟩
    simpa using congrFun ht 1
  have nn : ¬ IsNilpotent (fun i => if i = 0 then 1 else 0 : Seq₂) := by
    rintro ⟨n, hn⟩
    simpa using congrFun hn 0
  refine ⟨⟨idem, ⟨splitFirst⟩, fun n B _ _ => (sequences B).2, fun h => ?_⟩,
    ⟨piece (tailId 1), fun s => ⟨?_, fun h => ⟨s, ?_⟩⟩, ⟨tailIso 1⟩⟩,
    ⟨fun n B _ _ => by simpa using count_product B, ?_⟩, nu, nn⟩
  · exact (h _).elim nu nn
  · rintro ⟨r, rfl⟩; simp [tailId]
  · funext i
    cases i with
    | zero => simp [tailId, h]
    | succ i => simp [tailId]
  · rw [show {s : Seq₂ | s * s = s} = Set.univ from Set.eq_univ_of_forall idem]
    exact Set.infinite_univ

end Arche.Drills.Items.LocalPieces
