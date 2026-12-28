import Arche.Lessons.Next.N1Shape.Integers
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ZeroEverywhere

/-!
Certificates for the drills of `library/drills/dev.ring.spec.radical.zero-everywhere.yaml`.

`ZMod n` is the ring of the remainders modulo `n`. From the certificate of `ring.spec.eg-integers`
comes the ring `S` of the fractions whose denominator in lowest terms is not divisible by `5`.
-/

open Arche.Lessons.Next.N1Shape Polynomial

/-! ### Which elements have a power that is zero? -/

/-- Some power `a ^ n` with `n ≥ 1` is `0`. -/
def Vanishes {R : Type*} [CommRing R] (a : R) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 0

/-- The exponent `0` makes no difference: if `a ^ 0 = 1` is `0`, then `a` is `0`. -/
theorem vanishes_iff {R : Type*} [CommRing R] {a : R} : Vanishes a ↔ IsNilpotent a := by
  refine ⟨fun ⟨n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, by omega, ?_⟩⟩
  rw [pow_succ, h, zero_mul]

/-- Some power of `a` is divisible by `n` exactly if every prime divisor of `n` divides `a`. -/
theorem rule {n : ℕ} (hn : n ≠ 0) (a : ℤ) :
    Vanishes (a : ZMod n) ↔ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ a := by
  rw [vanishes_iff]
  constructor
  · rintro ⟨k, hk⟩ p hp hd
    have h : (n : ℤ) ∣ a ^ k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 (by exact_mod_cast hk)
    exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ((Int.natCast_dvd_natCast.2 hd).trans h)
  · intro h
    refine nilpotent_iff_mem_prime.2 fun J hJ => ?_
    have hJ' : (J.comap (Int.castRingHom (ZMod n))).IsPrime := hJ.comap _
    have hmem : (n : ℤ) ∈ J.comap (Int.castRingHom (ZMod n)) := by
      rw [Ideal.mem_comap]
      simp
    rcases Ideal.isPrime_int_iff.1 hJ' with h0 | ⟨p, hp, h0⟩
    · rw [h0, Ideal.mem_bot] at hmem
      exact absurd hmem (by exact_mod_cast hn)
    · rw [h0, Ideal.mem_span_singleton] at hmem
      have : a ∈ J.comap (Int.castRingHom (ZMod n)) := by
        rw [h0, Ideal.mem_span_singleton]
        exact h p hp (Int.natCast_dvd_natCast.1 hmem)
      exact this

/-- If every prime divisor of `n` divides `a` only when `r` does, and if some power of `r` is `0`, then
the nilpotent remainders are the multiples of `r`. -/
theorem multiples {n r : ℕ} [NeZero n] (hr : Vanishes (r : ZMod n))
    (h : ∀ a : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → p ∣ a) → r ∣ a) (a : ZMod n) :
    Vanishes a ↔ ∃ b, a = r * b := by
  constructor
  · intro ha
    have ha' : Vanishes (((a.val : ℕ) : ℤ) : ZMod n) := by simpa using ha
    obtain ⟨c, hc⟩ := h a.val fun p hp hd =>
      Int.natCast_dvd_natCast.1 ((rule (NeZero.ne n) _).1 ha' p hp hd)
    exact ⟨c, by rw [← ZMod.natCast_zmod_val a, hc, Nat.cast_mul]⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨k, hk, h0⟩ := hr
    exact ⟨k, hk, by rw [mul_pow, h0, zero_mul]⟩

theorem multiples_72 (a : ZMod 72) : Vanishes a ↔ ∃ b, a = 6 * b :=
  multiples (r := 6) ⟨3, by norm_num, by decide⟩ (fun a h => by
    have h2 := h 2 (by norm_num) (by norm_num)
    have h3 := h 3 (by norm_num) (by norm_num)
    omega) a

theorem multiples_30 (a : ZMod 30) : Vanishes a ↔ ∃ b, a = 30 * b :=
  multiples (r := 30) ⟨1, by norm_num, by decide⟩ (fun a h => by
    have h2 := h 2 (by norm_num) (by norm_num)
    have h3 := h 3 (by norm_num) (by norm_num)
    have h5 := h 5 (by norm_num) (by norm_num)
    omega) a

theorem multiples_16 (a : ZMod 16) : Vanishes a ↔ ∃ b, a = 2 * b :=
  multiples (r := 2) ⟨4, by norm_num, by decide⟩
    (fun _ h => h 2 (by norm_num) (by norm_num)) a

/-- Counting a set of remainders that is given by a decidable condition. -/
theorem ncard_eq {n : ℕ} [NeZero n] {A : Set (ZMod n)} {p : ZMod n → Prop} [DecidablePred p]
    (h : ∀ a, a ∈ A ↔ p a) : A.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [h]

/-- Drill `dev.ring.spec.radical.zero-everywhere/count-nilpotents`. There are `12`, `1` and `8` nilpotent
elements. Then the explanation: for every modulus `n ≥ 1` some power of `a` is divisible by `n` exactly
if every prime divisor of `n` divides `a`; and in the three rings the nilpotent elements are the
multiples of `6`, of `30` (which is only `0`) and of `2`. -/
theorem count_nilpotents :
    ({a : ZMod 72 | Vanishes a}.ncard = 12 ∧ {a : ZMod 30 | Vanishes a}.ncard = 1 ∧
      {a : ZMod 16 | Vanishes a}.ncard = 8) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ a : ℤ, (∃ k : ℕ, 1 ≤ k ∧ (n : ℤ) ∣ a ^ k) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ a) ∧
    ((∀ a : ZMod 72, Vanishes a ↔ ∃ b, a = 6 * b) ∧
      (∀ a : ZMod 30, Vanishes a ↔ ∃ b, a = 30 * b) ∧ (∀ a : ZMod 30, Vanishes a ↔ a = 0) ∧
      ∀ a : ZMod 16, Vanishes a ↔ ∃ b, a = 2 * b) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun n hn a => ?_, multiples_72, multiples_30, fun a => ?_, multiples_16⟩
  · rw [ncard_eq multiples_72]
    decide +kernel
  · rw [ncard_eq multiples_30]
    decide +kernel
  · rw [ncard_eq multiples_16]
    decide +kernel
  · rw [← rule hn a]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_pow]
  · rw [multiples_30]
    revert a
    decide +kernel

/-- Drill `dev.ring.spec.radical.zero-everywhere/which-powers-vanish`. Some power is `0` for `30` in
`ℤ/100` and for `X` in `ℚ[X]/(X³)`, and for none of the other three. Then the reasons of the
explanation. -/
theorem which_powers_vanish :
    (Vanishes (30 : ZMod 100) ∧
      ¬ Vanishes (18 : ZMod 90) ∧
      ¬ Vanishes ((1, 0) : ℤ × ℤ) ∧
      Vanishes (Ideal.Quotient.mk (Ideal.span {(X ^ 3 : ℚ[X])}) X) ∧
      ¬ Vanishes (Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X)) ∧
    (30 ^ 2 = 9 * 100 ∧
      ((2 ∣ 18 ∧ 3 ∣ 18 ∧ ¬ 5 ∣ 18) ∧ ∀ n : ℕ, ¬ 90 ∣ 18 ^ n) ∧
      (∀ (a b : ℤ) (n : ℕ), (a, b) ^ n = (a ^ n, b ^ n)) ∧
      (∀ n : ℕ, 1 ≤ n → (Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X) ^ n =
        Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X) ∧
      ¬ (X ^ 2 - X : ℚ[X]) ∣ X) := by
  have h18 : ∀ n : ℕ, ¬ 90 ∣ 18 ^ n := fun n h => by
    have h5 : 5 ∣ 18 := Nat.prime_five.dvd_of_dvd_pow (Dvd.dvd.trans (by norm_num) h)
    omega
  have hX : ¬ (X ^ 2 - X : ℚ[X]) ∣ X := by
    rintro ⟨g, hg⟩
    have := congrArg (eval 1) hg
    simp at this
  have hp : ∀ n : ℕ, 1 ≤ n → (Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X) ^ n =
      Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X := by
    have h2 : (Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X) ^ 2 =
        Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X : ℚ[X])}) X := by
      rw [← map_pow]
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact pow_one _
    | succ n _ ih => exact (pow_succ _ n).trans ((congrArg (· * _) ih).trans ((sq _).symm.trans h2))
  refine ⟨⟨⟨2, by norm_num, by decide⟩, ?_, ?_, ⟨3, by norm_num, ?_⟩, ?_⟩,
    by norm_num, ⟨by norm_num, h18⟩, fun _ _ _ => rfl, hp, hX⟩
  · rintro ⟨n, _, h⟩
    refine h18 n ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    exact_mod_cast h
  · rintro ⟨n, _, h⟩
    have := congrArg Prod.fst h
    simp at this
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  · rintro ⟨n, hn, h⟩
    rw [hp n hn] at h
    exact hX (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))

/-! ### As large as possible, without what? -/

/-- `I` contains no element of `X`, and no larger ideal has this property. -/
def Largest {R : Type*} [CommRing R] (X : Set R) (I : Ideal R) : Prop :=
  (∀ x ∈ X, x ∉ I) ∧ ∀ J : Ideal R, I < J → ∃ x ∈ X, x ∈ J

/-- The property asked for: every such ideal is prime. -/
def Good {R : Type*} [CommRing R] (X : Set R) : Prop := ∀ I : Ideal R, Largest X I → I.IsPrime

/-- A non-empty set that contains all products of its elements is good. -/
theorem good_of_mul {R : Type*} [CommRing R] {X : Set R} (hne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x * y ∈ X) : Good X := by
  rintro I ⟨hI, hmax⟩
  refine ⟨fun h => ?_, fun {b c} hbc => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact hI x hx (h ▸ Submodule.mem_top)
  · by_contra hn
    obtain ⟨hb, hc⟩ := not_or.1 hn
    have key : ∀ d ∉ I, ∃ x ∈ X, ∃ r, ∃ p ∈ I, r * d + p = x := fun d hd => by
      have hlt : I < Ideal.span {d} ⊔ I :=
        lt_of_le_of_ne le_sup_right fun h => hd (h ▸
          Ideal.mem_sup_left (Ideal.mem_span_singleton_self d))
      obtain ⟨x, hx, hm⟩ := hmax _ hlt
      obtain ⟨r, p, hp, h⟩ := Ideal.mem_span_singleton_sup.1 hm
      exact ⟨x, hx, r, p, hp, h⟩
    obtain ⟨x, hx, r, p, hp, rfl⟩ := key b hb
    obtain ⟨y, hy, s, q, hq, rfl⟩ := key c hc
    refine hI _ (hX _ hx _ hy) ?_
    rw [show (r * b + p) * (s * c + q) = r * s * (b * c) + ((r * b + p) * q + s * c * p) by ring]
    exact I.add_mem (I.mul_mem_left _ hbc) (I.add_mem (I.mul_mem_left _ hq) (I.mul_mem_left _ hp))

/-- The powers of `10`. -/
def tens : Set ℤ := {x | ∃ k : ℕ, x = 10 ^ k}

/-- A power of `10` lies in `(n)` exactly if `n` has no prime divisor other than `2` and `5`. -/
theorem tens_meet (n : ℕ) : (∃ x ∈ tens, x ∈ Ideal.span {(n : ℤ)}) ↔
    ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 5 := by
  have ten : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ 10 ↔ p = 2 ∨ p = 5) := fun p hp => by
    rw [show (10 : ℤ) = ((2 * 5 : ℕ) : ℤ) by norm_num, Int.natCast_dvd_natCast, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, h⟩ p hp hd
    exact (ten p hp).1 ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow
      ((Int.natCast_dvd_natCast.2 hd).trans (Ideal.mem_span_singleton.1 h)))
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      have := h 3 Nat.prime_three (dvd_zero _)
      omega
    obtain ⟨k, _, hk⟩ := (rule hn 10).2 fun p hp hd => (ten p hp).2 (h p hp hd)
    refine ⟨_, ⟨k, rfl⟩, Ideal.mem_span_singleton.2 ?_⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 (by exact_mod_cast hk)

/-- An ideal of the integers that contains `(4)` is `(4)`, `(2)` or `(1)`. -/
theorem above_four (J : Ideal ℤ) (h : Ideal.span {4} ≤ J) :
    J = Ideal.span {4} ∨ J = Ideal.span {2} ∨ J = Ideal.span {1} := by
  obtain ⟨m, rfl⟩ := (IsPrincipalIdealRing.principal J).principal
  change Ideal.span {4} ≤ Ideal.span {m} at h
  change Ideal.span {m} = _ ∨ Ideal.span {m} = _ ∨ Ideal.span {m} = _
  have hd : m.natAbs ∣ 4 := Int.natAbs_dvd_natAbs.2 (Ideal.span_singleton_le_span_singleton.1 h)
  rw [← Int.span_natAbs m]
  have hle := Nat.le_of_dvd (by norm_num) hd
  generalize m.natAbs = k at hd hle
  interval_cases k <;> first | omega | simp

/-- Drill `dev.ring.spec.radical.zero-everywhere/which-set-is-good`. `Good X` says that every ideal
that is as large as possible among those without elements of `X` is prime. This holds for `{1}`, for the
powers of `10` and for the odd numbers, and not for `{2, 3}`. Then the explanation: in every commutative
ring it holds for a non-empty set that contains all products of its elements; for the powers of `10` the
ideals are the `(p)` with a prime `p` other than `2` and `5`, and a power of `10` lies in `(n)` exactly
if `n` has no other prime divisor than these two; for `{2, 3}` the ideal `(4)` is one of the ideals in
question and is not prime. Last, the empty set contains all products of its elements and is not good. -/
theorem which_set_is_good :
    (Good ({1} : Set ℤ) ∧ Good tens ∧ ¬ Good ({2, 3} : Set ℤ) ∧ Good {x : ℤ | Odd x}) ∧
    ((∀ (R : Type*) [CommRing R] (X : Set R), X.Nonempty →
        (∀ x ∈ X, ∀ y ∈ X, x * y ∈ X) → Good X) ∧
      ((1 : ℤ) ∈ tens ∧ ∀ x ∈ tens, ∀ y ∈ tens, x * y ∈ tens) ∧
      (Odd (1 : ℤ) ∧ ∀ x y : ℤ, Odd x → Odd y → Odd (x * y))) ∧
    ((∀ I : Ideal ℤ, Largest tens I ↔
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ I = Ideal.span {(p : ℤ)}) ∧
      ∀ n : ℕ, (∃ x ∈ tens, x ∈ Ideal.span {(n : ℤ)}) ↔
        ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 5) ∧
    (((2 : ℤ) ∉ Ideal.span {(4 : ℤ)} ∧ (3 : ℤ) ∉ Ideal.span {(4 : ℤ)}) ∧
      (∀ J : Ideal ℤ, Ideal.span {4} < J ↔ J = Ideal.span {2} ∨ J = Ideal.span {1}) ∧
      ((2 : ℤ) ∈ Ideal.span {(2 : ℤ)} ∧ (2 : ℤ) ∈ Ideal.span {(1 : ℤ)}) ∧
      Largest {2, 3} (Ideal.span {(4 : ℤ)}) ∧ ¬ (Ideal.span {(4 : ℤ)}).IsPrime) ∧
    ¬ Good (∅ : Set ℤ) := by
  have t1 : (1 : ℤ) ∈ tens := ⟨0, (pow_zero _).symm⟩
  have tm : ∀ x ∈ tens, ∀ y ∈ tens, x * y ∈ tens := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨k + l, (pow_add _ _ _).symm⟩
  have gt : Good tens := good_of_mul ⟨1, t1⟩ tm
  have n2 : (2 : ℤ) ∉ Ideal.span {(4 : ℤ)} := by rw [Ideal.mem_span_singleton]; decide
  have n3 : (3 : ℤ) ∉ Ideal.span {(4 : ℤ)} := by rw [Ideal.mem_span_singleton]; decide
  have m2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self _
  have m1 : (2 : ℤ) ∈ Ideal.span {(1 : ℤ)} := Ideal.mem_span_singleton.2 (one_dvd _)
  have larger : ∀ J : Ideal ℤ, Ideal.span {4} < J ↔ J = Ideal.span {2} ∨ J = Ideal.span {1} := by
    refine fun J => ⟨fun h => (above_four J h.le).resolve_left h.ne', ?_⟩
    rintro (rfl | rfl)
    · exact lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.2 (by norm_num))
        fun h => n2 (h ▸ m2)
    · exact lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.2 (by norm_num))
        fun h => n2 (h ▸ m1)
  have l4 : Largest {2, 3} (Ideal.span {(4 : ℤ)}) := by
    refine ⟨by rintro x (rfl | rfl) <;> assumption, fun J hJ => ⟨2, by simp, ?_⟩⟩
    rcases (larger J).1 hJ with rfl | rfl <;> assumption
  have p4 : ¬ (Ideal.span {(4 : ℤ)}).IsPrime := fun h =>
    n2 ((h.mem_or_mem (show (2 * 2 : ℤ) ∈ _ from
      Ideal.mem_span_singleton.2 (by norm_num))).elim id id)
  refine ⟨⟨good_of_mul ⟨1, rfl⟩ (by rintro _ rfl _ rfl; rfl), gt, fun h => p4 (h _ l4),
      good_of_mul ⟨1, odd_one⟩ fun x hx y hy => Odd.mul hx hy⟩,
    ⟨fun R _ X => good_of_mul, ⟨t1, tm⟩, odd_one, fun x y => Odd.mul⟩,
    ⟨fun I => ⟨fun h => ?_, ?_⟩, tens_meet⟩, ⟨⟨n2, n3⟩, larger, ⟨m2, m1⟩, l4, p4⟩,
    fun h => (h ⊤ ⟨by simp, fun J hJ => (not_top_lt hJ).elim⟩).ne_top rfl⟩
  · have avoid : ∀ p : ℕ, p.Prime → I = Ideal.span {(p : ℤ)} → p ≠ 2 ∧ p ≠ 5 := by
      rintro p hp rfl
      have hn : ¬ (p = 2 ∨ p = 5) := fun h' => by
        obtain ⟨x, hx, hm⟩ := (tens_meet p).2 fun q hq hd =>
          ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm ▸ h'
        exact h.1 x hx hm
      exact not_or.1 hn
    rcases Ideal.isPrime_int_iff.1 (gt I h) with rfl | ⟨p, hp, hI⟩
    · -- `(0)` is not as large as possible, because `(3)` contains no power of `10`
      have h3 : (⊥ : Ideal ℤ) < Ideal.span {((3 : ℕ) : ℤ)} :=
        bot_lt_iff_ne_bot.2 fun h => by simp at h
      have := (tens_meet 3).1 (h.2 _ h3) 3 Nat.prime_three dvd_rfl
      omega
    · exact ⟨p, hp, (avoid p hp hI).1, (avoid p hp hI).2, hI⟩
  · rintro ⟨p, hp, h2, h5, rfl⟩
    refine ⟨fun x hx hm => ?_, fun J hJ => ⟨1, t1, ?_⟩⟩
    · rcases (tens_meet p).1 ⟨x, hx, hm⟩ p hp dvd_rfl with h | h
      · exact h2 h
      · exact h5 h
    · have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
      rw [hmax.1.2 J hJ]
      exact Submodule.mem_top

/-- In the ring `S` the only maximal ideal is `(5)`. -/
theorem maximal_S (M : Ideal Integers.S) : M.IsMaximal ↔ M = Ideal.span {5} := by
  have h5 : Ideal.span {(5 : Integers.S)} ≠ ⊤ := Integers.prime_five.ne_top
  have key : ∀ M : Ideal Integers.S, M.IsMaximal → M = Ideal.span {5} := fun M hM => by
    rcases (Integers.prime_iff M).1 hM.isPrime with rfl | h
    · exact hM.eq_of_le h5 bot_le
    · exact h
  refine ⟨key M, ?_⟩
  rintro rfl
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h5
  exact key M hM ▸ hM

/-- Drill `dev.ring.spec.radical.zero-everywhere/first-false-line`. Let no power of `a` be `0`. The
first two lines follow, and the last line is right for every maximal ideal without `a`. The third line,
the one with the number `2` when counting begins with `0`, does not follow: in the ring of the fractions
whose denominator in lowest terms is not divisible by `5` no power of `5` is `0`, the only maximal ideal
consists of the multiples of `5`, and so every maximal ideal contains `5`. The aim itself can always be
reached: there is a prime ideal without `a`. -/
theorem first_false_line :
    (∀ (R : Type*) [CommRing R] (a : R), (∀ n : ℕ, 1 ≤ n → a ^ n ≠ 0) →
      -- line 1
      (a ≠ 0 ∧ a ∉ (⊥ : Ideal R)) ∧
      -- line 2
      ((⊥ : Ideal R) ≠ ⊤ ∧ ∃ M : Ideal R, M.IsMaximal ∧ ⊥ ≤ M) ∧
      -- line 4, for every maximal ideal as in line 3
      (∀ M : Ideal R, M.IsMaximal → a ∉ M → M.IsPrime ∧ a ∉ M) ∧
      -- what was to be found exists
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P) ∧
    -- line 3 fails
    ((∀ q : ℚ, q ∈ Integers.S ↔ ¬ 5 ∣ q.den) ∧
      (∀ n : ℕ, 1 ≤ n → (5 : Integers.S) ^ n ≠ 0) ∧
      (∀ M : Ideal Integers.S, M.IsMaximal ↔ M = Ideal.span {5}) ∧
      (∀ x : Integers.S, x ∈ Ideal.span {(5 : Integers.S)} ↔ ∃ y, x = 5 * y) ∧
      ¬ ∃ M : Ideal Integers.S, M.IsMaximal ∧ (5 : Integers.S) ∉ M) := by
  refine ⟨fun R _ a ha => ?_, fun _ => Iff.rfl, fun n _ => pow_ne_zero n Integers.five_ne_zero,
    maximal_S, fun x => Ideal.mem_span_singleton, ?_⟩
  · have h0 : a ≠ 0 := by simpa using ha 1 le_rfl
    have hbot : a ∉ (⊥ : Ideal R) := fun h => h0 (Ideal.mem_bot.1 h)
    have hne : (⊥ : Ideal R) ≠ ⊤ := fun h => hbot (h ▸ Submodule.mem_top)
    refine ⟨⟨h0, hbot⟩, ⟨hne, Ideal.exists_le_maximal _ hne⟩, fun M hM h => ⟨hM.isPrime, h⟩, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨n, h1, hn⟩ := vanishes_iff.2 (nilpotent_iff_mem_prime.2 hn)
    exact ha n h1 hn
  · rintro ⟨M, hM, h⟩
    rw [(maximal_S M).1 hM] at h
    exact h (Ideal.mem_span_singleton_self _)

/-! ### Polynomials with an inverse -/

/-- Some polynomial times `f` is `1`. -/
def HasInverse {R : Type*} [CommRing R] (f : R[X]) : Prop := ∃ g : R[X], f * g = 1

theorem hasInverse_iff {R : Type*} [CommRing R] (f : R[X]) : HasInverse f ↔
    (∃ u, f.coeff 0 * u = 1) ∧ ∀ i, i ≠ 0 → Vanishes (f.coeff i) := by
  simp only [HasInverse, vanishes_iff, ← isUnit_iff_exists_inv]
  exact isUnit_iff_coeff_isUnit_isNilpotent

theorem hasInverse_quadratic {R : Type*} [CommRing R] (a b c : R) :
    HasInverse (C a + C b * X + C c * X ^ 2) ↔ (∃ u, a * u = 1) ∧ Vanishes b ∧ Vanishes c := by
  rw [hasInverse_iff]
  have c0 : (C a + C b * X + C c * X ^ 2).coeff 0 = a := by simp
  have c1 : (C a + C b * X + C c * X ^ 2).coeff 1 = b := by simp [coeff_X_pow]
  have c2 : (C a + C b * X + C c * X ^ 2).coeff 2 = c := by simp
  rw [c0]
  refine and_congr_right fun _ => ⟨fun h => ⟨c1 ▸ h 1 (by norm_num), c2 ▸ h 2 (by norm_num)⟩,
    fun ⟨hb, hc⟩ i hi => ?_⟩
  rcases i with _ | _ | _ | i
  · exact (hi rfl).elim
  · exact c1.symm ▸ hb
  · exact c2.symm ▸ hc
  · refine ⟨1, le_rfl, ?_⟩
    simp

theorem multiples_12 (a : ZMod 12) : Vanishes a ↔ a = 0 ∨ a = 6 := by
  rw [multiples (n := 12) (r := 6) ⟨2, by norm_num, by decide⟩ (fun a h => by
    have h2 := h 2 (by norm_num) (by norm_num)
    have h3 := h 3 (by norm_num) (by norm_num)
    omega) a]
  revert a
  decide +kernel

/-- Drill `dev.ring.spec.radical.zero-everywhere/which-have-an-inverse`. The first and the fourth
polynomial have an inverse and the other three have none. Then the explanation: the rule for every
commutative ring, the numbers with an inverse and the nilpotent numbers modulo `12`, the two squares, and
the coefficients that spoil the other three. -/
theorem which_have_an_inverse :
    (HasInverse (5 + 6 * X : (ZMod 12)[X]) ∧
      ¬ HasInverse (1 + 4 * X : (ZMod 12)[X]) ∧
      ¬ HasInverse (3 + 6 * X : (ZMod 12)[X]) ∧
      HasInverse (7 + 6 * X ^ 2 : (ZMod 12)[X]) ∧
      ¬ HasInverse (1 + 6 * X + 3 * X ^ 2 : (ZMod 12)[X])) ∧
    (∀ (R : Type*) [CommRing R] (f : R[X]), HasInverse f ↔
      (∃ u, f.coeff 0 * u = 1) ∧ ∀ i, i ≠ 0 → Vanishes (f.coeff i)) ∧
    ((∀ a : ZMod 12, (∃ u, a * u = 1) ↔ a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11) ∧
      ∀ a : ZMod 12, Vanishes a ↔ a = 0 ∨ a = 6) ∧
    ((5 + 6 * X : (ZMod 12)[X]) ^ 2 = 1 ∧ (7 + 6 * X ^ 2 : (ZMod 12)[X]) ^ 2 = 1) ∧
    ((∀ n : ℕ, 1 ≤ n → (4 : ZMod 12) ^ n = 4) ∧ (¬ ∃ u : ZMod 12, 3 * u = 1) ∧
      ¬ Vanishes (3 : ZMod 12)) := by
  have h12 : (12 : (ZMod 12)[X]) = 0 := by
    have : C (12 : ZMod 12) = 0 := by rw [show (12 : ZMod 12) = 0 by decide, C_0]
    exact_mod_cast this
  have s1 : (5 + 6 * X : (ZMod 12)[X]) ^ 2 = 1 := by linear_combination (2 + 5 * X + 3 * X ^ 2) * h12
  have s2 : (7 + 6 * X ^ 2 : (ZMod 12)[X]) ^ 2 = 1 := by
    linear_combination (4 + 7 * X ^ 2 + 3 * X ^ 4) * h12
  have n3 : ¬ Vanishes (3 : ZMod 12) := by rw [multiples_12]; decide
  have n4 : ¬ Vanishes (4 : ZMod 12) := by rw [multiples_12]; decide
  have u3 : ¬ ∃ u : ZMod 12, 3 * u = 1 := by decide
  have c3 : (C 3 : (ZMod 12)[X]) = 3 := map_ofNat C 3
  have c4 : (C 4 : (ZMod 12)[X]) = 4 := map_ofNat C 4
  have c6 : (C 6 : (ZMod 12)[X]) = 6 := map_ofNat C 6
  refine ⟨⟨⟨_, by rw [← sq]; exact s1⟩, fun h => ?_, fun h => ?_, ⟨_, by rw [← sq]; exact s2⟩,
      fun h => ?_⟩, fun R _ f => hasInverse_iff f, ⟨by decide +kernel, multiples_12⟩, ⟨s1, s2⟩,
    fun n hn => ?_, u3, n3⟩
  · refine n4 ((hasInverse_quadratic 1 4 0).1 ?_).2.1
    simpa [c4] using h
  · refine u3 ((hasInverse_quadratic 3 6 0).1 ?_).1
    simpa [c3, c6] using h
  · refine n3 ((hasInverse_quadratic 1 6 3).1 ?_).2.2
    simpa [c3, c6] using h
  · induction n, hn using Nat.le_induction with
    | base => exact pow_one _
    | succ n _ ih => rw [pow_succ, ih]; decide

/-- The polynomials `a₀ + a₁X + a₂X²` with coefficients modulo `n` that have an inverse of any degree. -/
def invertible (n : ℕ) : Set (ZMod n)[X] :=
  {f | (∃ a b c, f = C a + C b * X + C c * X ^ 2) ∧ HasInverse f}

/-- Their number is the number of the constants with an inverse times the square of the number of the
nilpotent constants. -/
theorem card_invertible (n : ℕ) : (invertible n).ncard =
    {a : ZMod n | ∃ u, a * u = 1}.ncard * ({a : ZMod n | Vanishes a}.ncard *
      {a : ZMod n | Vanishes a}.ncard) := by
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun t _ => C t.1 + C t.2.1 * X + C t.2.2 * X ^ 2) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    exact ⟨⟨a, b, c, rfl⟩, (hasInverse_quadratic a b c).2 ⟨ha, hb, hc⟩⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    have h0 := congrArg (fun f : (ZMod n)[X] => f.coeff 0) h
    have h1 := congrArg (fun f : (ZMod n)[X] => f.coeff 1) h
    have h2 := congrArg (fun f : (ZMod n)[X] => f.coeff 2) h
    simp [coeff_X, coeff_X_pow, coeff_C] at h0 h1 h2
    rw [h0, h1, h2]
  · rintro _ ⟨⟨a, b, c, rfl⟩, h⟩
    exact ⟨(a, b, c), (hasInverse_quadratic a b c).1 h, rfl⟩

theorem multiples_4 (a : ZMod 4) : Vanishes a ↔ ∃ b, a = 2 * b :=
  multiples (r := 2) ⟨2, by norm_num, by decide⟩ (fun _ h => h 2 (by norm_num) (by norm_num)) a

theorem multiples_9 (a : ZMod 9) : Vanishes a ↔ ∃ b, a = 3 * b :=
  multiples (r := 3) ⟨2, by norm_num, by decide⟩ (fun _ h => h 3 (by norm_num) (by norm_num)) a

theorem multiples_5 (a : ZMod 5) : Vanishes a ↔ ∃ b, a = 5 * b :=
  multiples (r := 5) ⟨1, by norm_num, by decide⟩ (fun _ h => h 5 (by norm_num) (by norm_num)) a

/-- Drill `dev.ring.spec.radical.zero-everywhere/count-the-inverses`. There are `8`, `54` and `4`
polynomials. Then the explanation: the condition on the coefficients, in every commutative ring; the
numbers of constants with an inverse and of nilpotent constants, which are `2` and `2` modulo `4`, `6`
and `3` modulo `9`, `4` and `1` modulo `5`; and that modulo `5` only the constants other than `0`
remain. -/
theorem count_the_inverses :
    ((invertible 4).ncard = 8 ∧ (invertible 9).ncard = 54 ∧ (invertible 5).ncard = 4) ∧
    (∀ (R : Type*) [CommRing R] (a b c : R), HasInverse (C a + C b * X + C c * X ^ 2) ↔
      (∃ u, a * u = 1) ∧ Vanishes b ∧ Vanishes c) ∧
    (({a : ZMod 4 | ∃ u, a * u = 1}.ncard = 2 ∧ {a : ZMod 4 | Vanishes a}.ncard = 2) ∧
      ({a : ZMod 9 | ∃ u, a * u = 1}.ncard = 6 ∧ {a : ZMod 9 | Vanishes a}.ncard = 3) ∧
      ({a : ZMod 5 | ∃ u, a * u = 1}.ncard = 4 ∧ {a : ZMod 5 | Vanishes a}.ncard = 1)) ∧
    ((∀ a : ZMod 5, Vanishes a ↔ a = 0) ∧ invertible 5 = {f | ∃ a : ZMod 5, a ≠ 0 ∧ f = C a}) := by
  have u4 : {a : ZMod 4 | ∃ u, a * u = 1}.ncard = 2 := by
    rw [ncard_eq fun _ => Iff.rfl]; decide +kernel
  have u9 : {a : ZMod 9 | ∃ u, a * u = 1}.ncard = 6 := by
    rw [ncard_eq fun _ => Iff.rfl]; decide +kernel
  have u5 : {a : ZMod 5 | ∃ u, a * u = 1}.ncard = 4 := by
    rw [ncard_eq fun _ => Iff.rfl]; decide +kernel
  have v4 : {a : ZMod 4 | Vanishes a}.ncard = 2 := by rw [ncard_eq multiples_4]; decide +kernel
  have v9 : {a : ZMod 9 | Vanishes a}.ncard = 3 := by rw [ncard_eq multiples_9]; decide +kernel
  have v5 : {a : ZMod 5 | Vanishes a}.ncard = 1 := by rw [ncard_eq multiples_5]; decide +kernel
  have z5 : ∀ a : ZMod 5, Vanishes a ↔ a = 0 := fun a => by
    rw [multiples_5]
    revert a
    decide +kernel
  have w5 : ∀ a : ZMod 5, (∃ u, a * u = 1) ↔ a ≠ 0 := by decide +kernel
  refine ⟨⟨by rw [card_invertible, u4, v4], by rw [card_invertible, u9, v9],
      by rw [card_invertible, u5, v5]⟩, fun R _ => hasInverse_quadratic,
    ⟨⟨u4, v4⟩, ⟨u9, v9⟩, u5, v5⟩, z5, Set.ext fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b, c, rfl⟩, h⟩
    obtain ⟨ha, hb, hc⟩ := (hasInverse_quadratic a b c).1 h
    exact ⟨a, (w5 a).1 ha, by simp [(z5 b).1 hb, (z5 c).1 hc]⟩
  · rintro ⟨a, ha, rfl⟩
    have h : C a = C a + C 0 * X + C 0 * X ^ 2 := by simp
    refine ⟨⟨a, 0, 0, h⟩, ?_⟩
    rw [h, hasInverse_quadratic]
    exact ⟨(w5 a).2 ha, (z5 0).2 rfl, (z5 0).2 rfl⟩

end Arche.Drills.Items.ZeroEverywhere
