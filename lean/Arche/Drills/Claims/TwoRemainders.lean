import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.PNat.Factors
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the claims of `library/pages/ring.crt.preimage.mathematics.yaml`.

In a ring that need not be commutative, Mathlib's `Ideal R` is a left ideal; `I.IsTwoSided` says that
it is a two-sided one. `I ⊔ J` is the sum `I + J` and `I ⊓ J` the intersection.
-/

set_option autoImplicit false

open Polynomial

namespace Arche.Drills.Claims.TwoRemainders

/-- The claim `trick`: `10 r + 6 s` has the remainders `r` and `s`, exactly one number from `0` to
`14` has them, and it is what is left of `10 r + 6 s` when `15` is taken away as often as possible. -/
theorem trick (r s : ℕ) (hr : r < 3) (hs : s < 5) :
    ((10 * r + 6 * s) % 3 = r ∧ (10 * r + 6 * s) % 5 = s) ∧
    (∃! x : ℕ, x < 15 ∧ x % 3 = r ∧ x % 5 = s) ∧
    ((10 * r + 6 * s) % 15 % 3 = r ∧ (10 * r + 6 * s) % 15 % 5 = s) := by
  refine ⟨by omega, ⟨(10 * r + 6 * s) % 15, ?_, ?_⟩, by omega⟩
  · dsimp only
    omega
  · rintro y ⟨h1, h2, h3⟩
    omega

/-- The claim `table`, one conjunct for each row of the table. In the row on functions the set `A` is
the union of the disjoint parts `P` and `Q`. The conjunct after the one on matrices says that the
handles must stand on the right. -/
theorem table :
    ((10 % 3 = 1 ∧ 10 % 5 = 0) ∧ (6 % 3 = 0 ∧ 6 % 5 = 1)) ∧
    (let b : ℚ[X] := C (1 / 2) * (1 + X)
     let a : ℚ[X] := C (1 / 2) * (1 - X)
     (b.eval 1 = 1 ∧ b.eval (-1) = 0) ∧ (a.eval 1 = 0 ∧ a.eval (-1) = 1)) ∧
    (∀ (A K : Type*) [Ring K] (P Q : Set A), Disjoint P Q → P ∪ Q = Set.univ →
      ∃ b a : A → K, ((∀ t ∈ P, b t = 1) ∧ ∀ t ∈ Q, b t = 0) ∧
        ((∀ t ∈ P, a t = 0) ∧ ∀ t ∈ Q, a t = 1) ∧
        ∀ r s : A → K, (∀ t ∈ P, (r * b + s * a) t = r t) ∧ ∀ t ∈ Q, (r * b + s * a) t = s t) ∧
    (∀ (K : Type*) [Ring K] (r s : Matrix (Fin 2) (Fin 2) K) (i : Fin 2),
      (r * !![1, 0; 0, 0] + s * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) i 0 = r i 0 ∧
      (r * !![1, 0; 0, 0] + s * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) i 1 = s i 1) ∧
    (∃ (r s : Matrix (Fin 2) (Fin 2) ℤ) (i : Fin 2),
      (!![1, 0; 0, 0] * r + !![0, 0; 0, 1] * s : Matrix (Fin 2) (Fin 2) ℤ) i 0 ≠ r i 0) ∧
    ((¬ ∃ x : ℤ, x % 8 = 1 ∧ x % 12 = 0) ∧ ¬ ∃ x : ℤ, x % 8 = 0 ∧ x % 12 = 1) := by
  refine ⟨by decide, ?_, ?_, ?_, ⟨!![0, 0; 1, 0], 0, 1, by simp⟩, ?_, ?_⟩
  · norm_num
  · intro A K _ P Q disj all
    classical
    have hQ : ∀ t ∈ Q, t ∉ P := fun t h h' => Set.disjoint_left.1 disj h' h
    refine ⟨fun t => if t ∈ P then 1 else 0, fun t => if t ∈ P then 0 else 1,
      ⟨fun t h => by simp [h], fun t h => by simp [hQ t h]⟩,
      ⟨fun t h => by simp [h], fun t h => by simp [hQ t h]⟩, fun r s =>
      ⟨fun t h => by simp [h], fun t h => by simp [hQ t h]⟩⟩
  · intro K _ r s i
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨x, h⟩
    omega
  · rintro ⟨x, h⟩
    omega

/-- With the handle `b` and `a = 1 - b`, the element `r b + s a` solves the pair `(r, s)`. -/
theorem solves {R : Type*} [Ring R] (I J : Ideal R) (b : R) (h1 : b - 1 ∈ I) (h2 : b ∈ J) (r s : R) :
    r * b + s * (1 - b) - r ∈ I ∧ r * b + s * (1 - b) - s ∈ J := by
  constructor
  · have e : r * b + s * (1 - b) - r = (r - s) * (b - 1) := by noncomm_ring
    exact e ▸ I.mul_mem_left _ h1
  · have e : r * b + s * (1 - b) - s = (r - s) * b := by noncomm_ring
    exact e ▸ J.mul_mem_left _ h2

/-- The claim `handles`, for left ideals of any ring. The first two lines both say `I + J = R`: once
as ideals, once with elements. If `b` is a handle, `1 - b` is the other one, and `r b + s (1 - b)`
solves the pair. -/
theorem handles {R : Type*} [Ring R] (I J : Ideal R) :
    List.TFAE [
      I ⊔ J = ⊤,
      ∀ t : R, ∃ i ∈ I, ∃ j ∈ J, i + j = t,
      ∃ b : R, b - 1 ∈ I ∧ b ∈ J,
      ∀ r s : R, ∃ x : R, x - r ∈ I ∧ x - s ∈ J] ∧
    ∀ b : R, b - 1 ∈ I → b ∈ J → (1 - b ∈ I ∧ (1 - b) - 1 ∈ J) ∧
      ∀ r s : R, r * b + s * (1 - b) - r ∈ I ∧ r * b + s * (1 - b) - s ∈ J := by
  constructor
  · tfae_have 1 → 2 := fun h t => Submodule.mem_sup.1 (h ▸ Submodule.mem_top)
    tfae_have 2 → 3 := by
      intro h
      obtain ⟨a, ha, b, hb, e⟩ := h 1
      exact ⟨b, by rw [← e, sub_add_cancel_right]; exact I.neg_mem ha, hb⟩
    tfae_have 3 → 4 := fun ⟨b, h1, h2⟩ r s => ⟨_, solves I J b h1 h2 r s⟩
    tfae_have 4 → 1 := by
      intro h
      obtain ⟨x, h1, h2⟩ := h 1 0
      rw [sub_zero] at h2
      rw [Ideal.eq_top_iff_one]
      exact Submodule.mem_sup.2 ⟨-(x - 1), I.neg_mem h1, x, h2, by abel⟩
    tfae_finish
  · intro b h1 h2
    refine ⟨⟨?_, ?_⟩, solves I J b h1 h2⟩
    · rw [← neg_sub]
      exact I.neg_mem h1
    · rw [sub_sub_cancel_left]
      exact J.neg_mem h2

instance infTwoSided {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊓ J).IsTwoSided :=
  ⟨fun b h => ⟨I.mul_mem_right b h.1, J.mul_mem_right b h.2⟩⟩

/-- Two integers without a common divisor except `1` and `-1` are coprime in the sense of Bezout. -/
theorem coprime_of_divisors (m n : ℤ) (h : ∀ d : ℤ, d ∣ m → d ∣ n → d = 1 ∨ d = -1) :
    IsCoprime m n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  rcases h (Int.gcd m n) (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..) with h | h <;> omega

/-- The claim `isomorphism`, with both statements at the top of the page. For any ring and two-sided
ideals with `I + J = R` there are `a ∈ I`, `b ∈ J` with `a + b = 1`; for all such `a`, `b` the element
`r b + s a` solves the pair; and `x ↦ (x, x)` is an isomorphism of rings. For integers `m`, `n` with
no common divisor except `1` and `-1`, every pair of remainders occurs, and to agree modulo `m` and
modulo `n` is to agree modulo `m n`. For natural numbers the correspondence is also stated as an
isomorphism of rings. -/
theorem isomorphism :
    (∀ (R : Type*) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided], I ⊔ J = ⊤ →
      (∃ a ∈ I, ∃ b ∈ J, a + b = 1) ∧
      (∀ a ∈ I, ∀ b ∈ J, a + b = 1 → ∀ r s : R,
        r * b + s * a - r ∈ I ∧ r * b + s * a - s ∈ J) ∧
      ∃ e : (R ⧸ (I ⊓ J)) ≃+* (R ⧸ I) × (R ⧸ J), ∀ x : R,
        e (Ideal.Quotient.mk (I ⊓ J) x) = (Ideal.Quotient.mk I x, Ideal.Quotient.mk J x)) ∧
    (∀ m n : ℤ, (∀ d : ℤ, d ∣ m → d ∣ n → d = 1 ∨ d = -1) →
      (∀ r s : ℤ, ∃ x : ℤ, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) ∧
      ∀ x y : ℤ, (x ≡ y [ZMOD m] ∧ x ≡ y [ZMOD n]) ↔ x ≡ y [ZMOD (m * n)]) ∧
    (∀ m n : ℕ, m.Coprime n → ∃ e : ZMod (m * n) ≃+* ZMod m × ZMod n, ∀ x : ℤ,
      e (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ I J _ _ h
    have split : ∃ a ∈ I, ∃ b ∈ J, a + b = 1 := Submodule.mem_sup.1 (h ▸ Submodule.mem_top)
    have every : ∀ a ∈ I, ∀ b ∈ J, a + b = 1 → ∀ r s : R,
        r * b + s * a - r ∈ I ∧ r * b + s * a - s ∈ J := by
      intro a ha b hb e r s
      obtain rfl : a = 1 - b := eq_sub_of_add_eq e
      refine solves I J b ?_ hb r s
      rw [← neg_sub]
      exact I.neg_mem ha
    refine ⟨split, every, ?_⟩
    let f : R →+* (R ⧸ I) × (R ⧸ J) := (Ideal.Quotient.mk I).prod (Ideal.Quotient.mk J)
    have zero : ∀ x ∈ I ⊓ J, f x = 0 := fun x hx =>
      Prod.ext (Ideal.Quotient.eq_zero_iff_mem.2 hx.1) (Ideal.Quotient.eq_zero_iff_mem.2 hx.2)
    refine ⟨RingEquiv.ofBijective (Ideal.Quotient.lift (I ⊓ J) f zero) ⟨?_, ?_⟩, fun x => rfl⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.2
        ⟨Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.fst hq),
          Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd hq)⟩
    · rintro ⟨p, q⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨a, ha, b, hb, e⟩ := split
      obtain ⟨h1, h2⟩ := every a ha b hb e r s
      exact ⟨Ideal.Quotient.mk _ (r * b + s * a),
        Prod.ext (Ideal.Quotient.eq.2 h1) (Ideal.Quotient.eq.2 h2)⟩
  · intro m n h
    have cop := coprime_of_divisors m n h
    constructor
    · intro r s
      obtain ⟨u, v, e⟩ := cop
      refine ⟨r * (v * n) + s * (u * m), ?_, ?_⟩
      · exact (Int.modEq_iff_dvd.2 ⟨(r - s) * u, by linear_combination (-r) * e⟩)
      · exact (Int.modEq_iff_dvd.2 ⟨(s - r) * v, by linear_combination (-s) * e⟩)
    · intro x y
      simp only [Int.modEq_iff_dvd]
      exact ⟨fun ⟨h1, h2⟩ => cop.mul_dvd h1 h2,
        fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩⟩
  · intro m n h
    exact ⟨ZMod.chineseRemainder h, fun x => by rw [map_intCast]; rfl⟩

/-- Modulo an odd prime the solutions of `x² = 1` are `1` and `-1`, and these are different. -/
theorem roots_mod_prime (p : ℕ) (hp : p.Prime) (odd : Odd p) :
    (∀ x : ZMod p, x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧ (1 : ZMod p) ≠ -1 := by
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (by rintro rfl; exact absurd odd (by decide))⟩
  exact ⟨fun _ => sq_eq_one_iff, (ZMod.neg_one_ne_one).symm⟩

/-- For coprime moduli the numbers of roots of one multiply. -/
theorem roots_mul (m n : ℕ) (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // x ^ 2 = 1} =
      Nat.card {x : ZMod m // x ^ 2 = 1} * Nat.card {x : ZMod n // x ^ 2 = 1} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (((ZMod.chineseRemainder h).toEquiv.subtypeEquiv fun x => ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x ^ 2 = 1)
      (q := fun x : ZMod n => x ^ 2 = 1)))
  rw [← (ZMod.chineseRemainder h).injective.eq_iff, map_pow, map_one, Prod.ext_iff]
  rfl

/-- The claim `square-one`. The product of the primes in the finite set `S` is `n`, and `k` is the
number of its elements. -/
theorem square_one :
    ((Finset.range 15).filter fun x => x ^ 2 % 15 = 1) = {1, 4, 11, 14} ∧
    (∀ p : ℕ, p.Prime → Odd p →
      (∀ x : ZMod p, x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧ (1 : ZMod p) ≠ -1) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
      Nat.card {x : ZMod (∏ p ∈ S, p) // x ^ 2 = 1} = 2 ^ S.card := by
  refine ⟨by decide, roots_mod_prime, fun S => ?_⟩
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨⟨1, one_pow 2⟩⟩⟩
  | insert p S hpS ih =>
    intro h
    have hS := fun q hq => h q (Finset.mem_insert_of_mem hq)
    obtain ⟨hp, odd⟩ := h p (Finset.mem_insert_self p S)
    have cop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS q hq).1).2 (by rintro rfl; exact hpS hq)
    rw [Finset.prod_insert hpS, roots_mul _ _ cop, ih hS, Finset.card_insert_of_notMem hpS,
      pow_succ']
    congr 1
    obtain ⟨two, ne⟩ := roots_mod_prime p hp odd
    have e : {x : ZMod p | x ^ 2 = 1} = {1, -1} := Set.ext two
    change Nat.card ({x : ZMod p | x ^ 2 = 1} : Set (ZMod p)) = 2
    rw [e, Nat.card_coe_set_eq, Set.ncard_pair ne]

/-- The claim `any-ideals`, for left ideals of any ring, and then for the numbers `8` and `12`: the
sums of their multiples are the multiples of `4`. -/
theorem any_ideals :
    (∀ (R : Type*) [Ring R] (I J : Ideal R) (r s : R),
      ((∃ x : R, x - r ∈ I ∧ x - s ∈ J) ↔ r - s ∈ I ⊔ J) ∧
      ∀ x₀ : R, x₀ - r ∈ I ∧ x₀ - s ∈ J →
        ∀ x : R, (x - r ∈ I ∧ x - s ∈ J) ↔ ∃ z ∈ I ⊓ J, x = x₀ + z) ∧
    (∀ d : ℤ, (∃ a b : ℤ, d = 8 * a + 12 * b) ↔ 4 ∣ d) ∧
    (∀ r s : ℤ, (∃ x : ℤ, x ≡ r [ZMOD 8] ∧ x ≡ s [ZMOD 12]) ↔ r ≡ s [ZMOD 4]) ∧
    (∀ x y : ℤ, (x ≡ y [ZMOD 8] ∧ x ≡ y [ZMOD 12]) ↔ x ≡ y [ZMOD 24]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I J r s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨x, h1, h2⟩
      exact Submodule.mem_sup.2 ⟨-(x - r), I.neg_mem h1, x - s, h2, by abel⟩
    · intro h
      obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.1 h
      refine ⟨r - i, ?_, ?_⟩
      · rw [sub_sub_cancel_left]
        exact I.neg_mem hi
      · have : r - i - s = j := by rw [sub_right_comm, ← e, add_sub_cancel_left]
        rwa [this]
    · rintro x₀ ⟨h1, h2⟩ x
      constructor
      · rintro ⟨k1, k2⟩
        refine ⟨x - x₀, ⟨?_, ?_⟩, by abel⟩
        · simpa using I.sub_mem k1 h1
        · simpa using J.sub_mem k2 h2
      · rintro ⟨z, hz, rfl⟩
        rw [add_sub_right_comm, add_sub_right_comm]
        exact ⟨I.add_mem h1 hz.1, J.add_mem h2 hz.2⟩
  · intro d
    constructor
    · rintro ⟨a, b, rfl⟩
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨-k, k, by ring⟩
  · intro r s
    simp only [Int.ModEq]
    constructor
    · rintro ⟨x, h1, h2⟩
      omega
    · intro h
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ r - s := by omega
      exact ⟨r + 8 * k, by omega, by omega⟩
  · intro x y
    simp only [Int.ModEq]
    omega

/-- Finitely many conditions with moduli that are coprime in pairs have a common solution. -/
theorem finitely_many {T : Type*} (m c : T → ℤ) (S : Finset T)
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (m i) (m j)) :
    ∃ x : ℤ, ∀ i ∈ S, x ≡ c i [ZMOD m i] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj => cop i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj)
    obtain ⟨u, v, e⟩ : IsCoprime (m a) (∏ i ∈ S, m i) := IsCoprime.prod_right fun i hi =>
      cop a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi)
        (by rintro rfl; exact ha hi)
    refine ⟨c a * (v * ∏ i ∈ S, m i) + x * (u * m a), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Int.modEq_iff_dvd.2 ⟨(c i - x) * u, by linear_combination (-c i) * e⟩
    · refine Int.ModEq.trans ?_ (hx i hi)
      refine Int.modEq_iff_dvd.2 ((Finset.dvd_prod_of_mem m hi).trans ⟨(x - c a) * v, ?_⟩)
      linear_combination (-x) * e

/-- Different primes are coprime, as integers. -/
theorem primes_coprime (p q : Nat.Primes) (h : p ≠ q) : IsCoprime (p.1 : ℤ) (q.1 : ℤ) :=
  Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes p.2 q.2).2 fun e => h (Subtype.ext e))

/-- The claim `infinitely-many`. The numbers `c p` are remainders: `0 ≤ c p < p`. The last lines are
the row on three moduli: no prime divides `6`, `10` and `15`, and no integer is `0` modulo `6` and `1`
modulo `10`. -/
theorem infinitely_many :
    (∃ c : Nat.Primes → ℤ, (∀ p, 0 ≤ c p ∧ c p < p.1) ∧ ¬ ∃ x : ℤ, ∀ p, x ≡ c p [ZMOD p.1]) ∧
    (∀ (c : Nat.Primes → ℤ) (S : Finset Nat.Primes), ∃ x : ℤ, ∀ p ∈ S, x ≡ c p [ZMOD p.1]) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ p ∣ 6 ∧ p ∣ 10 ∧ p ∣ 15) ∧
    (¬ ∃ x : ℤ, x % 6 = 0 ∧ x % 10 = 1) := by
  refine ⟨?_, fun c S => ?_, ?_, ?_⟩
  · obtain ⟨z⟩ : Nonempty (Nat.Primes ≃ ℤ) := nonempty_equiv_of_countable
    have pos : ∀ p : Nat.Primes, (0 : ℤ) < p.1 := fun p => by exact_mod_cast p.2.pos
    refine ⟨fun p => (z p + 1) % p.1, fun p =>
      ⟨Int.emod_nonneg _ (pos p).ne', Int.emod_lt_of_pos _ (pos p)⟩, ?_⟩
    rintro ⟨x, hx⟩
    have h := (hx (z.symm x)).trans (Int.mod_modEq _ _)
    rw [Equiv.apply_symm_apply] at h
    have d := Int.modEq_iff_dvd.1 h
    rw [add_sub_cancel_left] at d
    exact (z.symm x).2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) d)
  · exact finitely_many (fun p : Nat.Primes => (p.1 : ℤ)) c S fun p _ q _ h => primes_coprime p q h
  · rintro ⟨p, hp, h1, h2, h3⟩
    have : p ∣ 1 := by
      have := Nat.dvd_sub (Nat.dvd_add h1 h2) h3
      simpa using this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · rintro ⟨x, h⟩
    omega

/-- The claim `square-row`. For any `n` different primes `p i` some row of `n` consecutive positive
integers has its `i`-th number divisible by `(p i)²`; hence such rows exist for every `n`. The row
`548, 549, 550` is the first one with the squares `4, 9, 25` in this order. -/
theorem square_row :
    (∀ (n : ℕ) (p : Fin n → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
      ∃ x : ℕ, 0 < x ∧ ∀ i : Fin n, p i ^ 2 ∣ x + i) ∧
    (∀ n : ℕ, ∃ x : ℕ, 0 < x ∧ ∀ i < n, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ x + i) ∧
    (548 = 4 * 137 ∧ 549 = 9 * 61 ∧ 550 = 25 * 22) ∧
    IsLeast {x : ℕ | 0 < x ∧ 4 ∣ x ∧ 9 ∣ x + 1 ∧ 25 ∣ x + 2} 548 := by
  have row : ∀ (n : ℕ) (p : Fin n → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
      ∃ x : ℕ, 0 < x ∧ ∀ i : Fin n, p i ^ 2 ∣ x + i := by
    intro n p hp inj
    obtain ⟨x, hx⟩ := finitely_many (fun i => ((p i ^ 2 : ℕ) : ℤ)) (fun i : Fin n => -(i : ℤ))
      Finset.univ fun i _ j _ h => Nat.isCoprime_iff_coprime.2
        (((Nat.coprime_primes (hp i) (hp j)).2 (inj.ne h)).pow 2 2)
    let P : ℕ := ∏ i, p i ^ 2
    have posP : 0 < P := Finset.prod_pos fun i _ => pow_pos (hp i).pos 2
    have big : 0 < x + (|x| + 1) * P := by
      have : (1 : ℤ) ≤ P := by exact_mod_cast posP
      nlinarith [neg_abs_le x, abs_nonneg x]
    refine ⟨(x + (|x| + 1) * P).toNat, by omega, fun i => ?_⟩
    have d1 : ((p i ^ 2 : ℕ) : ℤ) ∣ x + i := by
      have := (Int.modEq_iff_dvd.1 (hx i (Finset.mem_univ i)))
      rw [← dvd_neg]
      convert this using 1
      ring
    have d2 : ((p i ^ 2 : ℕ) : ℤ) ∣ P :=
      Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun i => p i ^ 2) (Finset.mem_univ i))
    rw [← Int.natCast_dvd_natCast, Nat.cast_add, Int.toNat_of_nonneg big.le, add_right_comm]
    exact dvd_add d1 (d2.mul_left _)
  refine ⟨row, fun n => ?_, by norm_num, ⟨by simp, ?_⟩⟩
  · let q := Infinite.natEmbedding Nat.Primes
    obtain ⟨x, pos, h⟩ := row n (fun i => (q i).1) (fun i => (q i).2)
      fun i j h => Fin.ext (q.injective (Subtype.ext h))
    exact ⟨x, pos, fun i hi => ⟨_, (q i).2, h ⟨i, hi⟩⟩⟩
  · rintro x ⟨h0, h1, h2, h3⟩
    omega

end Arche.Drills.Claims.TwoRemainders
