import Arche.Developments.AroundAPrime.Claim2
import Arche.Lessons.First.W6Points.LocalPrime
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.points.near.around-a-prime.yaml`.

`q.num` and `q.den` are the numerator and the denominator of the rational number `q` in lowest terms. `seen A` is the
ring of the rational numbers whose denominator in lowest terms is divisible by no prime number of the set `A`, and `Z5`
is the case `A = {5}`. `Localization P.primeCompl` is the ring `R_P` of all fractions `a/s` with `s` outside `P`, and
`Localization.mk a s` is the fraction `a/s`. `ZMod n` for `n > 0` is the ring of remainders on division by `n`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.AroundAPrime

open Localization
open Arche.Lessons.First.W6Points Fractions
open Arche.Developments.AroundAPrime Claim1

/-! ### Numbers near `5` -/

/-- The number `x` is `5ᵏ · a/b` with integers `a` and `b` that are not divisible by `5`. -/
def Order (x : ℚ) (k : ℤ) : Prop := ∃ a b : ℤ, ¬ 5 ∣ a ∧ ¬ 5 ∣ b ∧ x = 5 ^ k * (a / b)

/-- `dev.ring.points.near.around-a-prime/how-often-is-it-zero`. For every rational number other than `0` there is
exactly one such `k`. It is `2, 1, 0, -3` for the four numbers. -/
theorem how_often_is_it_zero :
    (∀ x : ℚ, x ≠ 0 → ∃! k : ℤ, Order x k) ∧
    ((∀ k, Order 75 k ↔ k = 2) ∧ (∀ k, Order (15 / 2) k ↔ k = 1) ∧ (∀ k, Order (7 / 3) k ↔ k = 0) ∧
      ∀ k, Order (3 / 125) k ↔ k = -3) ∧
    -- the explanation
    ((75 : ℚ) = 5 ^ 2 * 3 ∧ (15 / 2 : ℚ) = 5 * (3 / 2) ∧ (3 / 125 : ℚ) = 5 ^ (-3 : ℤ) * 3) := by
  have one : ∀ x : ℚ, x ≠ 0 → ∃! k : ℤ, Order x k := fun x hx => Claim2.order hx
  have only : ∀ (x : ℚ) (l : ℤ), x ≠ 0 → Order x l → ∀ k, Order x k ↔ k = l := fun x l hx h k =>
    ⟨fun h' => (one x hx).unique h' h, fun e => e ▸ h⟩
  refine ⟨one, ⟨only _ _ (by norm_num) ⟨3, 1, by norm_num, by norm_num, by norm_num⟩,
    only _ _ (by norm_num) ⟨3, 2, by norm_num, by norm_num, by norm_num⟩,
    only _ _ (by norm_num) ⟨7, 3, by norm_num, by norm_num, by norm_num⟩,
    only _ _ (by norm_num) ⟨3, 1, by norm_num, by norm_num, by norm_num [zpow_neg]⟩⟩,
    by norm_num, by norm_num, by norm_num [zpow_neg]⟩

/-- `dev.ring.points.near.around-a-prime/inverse-near-five`. The numbers `6` and `7/3` have an inverse in the ring, and
`35` and `15/4`, which lie in it too, have none, because `1/35` and `4/15` do not lie in it. -/
theorem inverse_near_five :
    (Z5 : Set ℚ) = {q : ℚ | ¬ 5 ∣ q.den} ∧
    ((∃ x : Z5, (x : ℚ) = 6 ∧ IsUnit x) ∧ (∃ x : Z5, (x : ℚ) = 35 ∧ ¬ IsUnit x) ∧
      (∃ x : Z5, (x : ℚ) = 7 / 3 ∧ IsUnit x) ∧ ∃ x : Z5, (x : ℚ) = 15 / 4 ∧ ¬ IsUnit x) ∧
    -- the explanation
    (((6 : ℚ)⁻¹ = 1 / 6 ∧ (7 / 3 : ℚ)⁻¹ = 3 / 7 ∧ (1 / 6 : ℚ) ∈ Z5 ∧ (3 / 7 : ℚ) ∈ Z5) ∧
      ((35 : ℚ)⁻¹ = 1 / 35 ∧ (15 / 4 : ℚ)⁻¹ = 4 / 15 ∧ (1 / 35 : ℚ).den = 35 ∧ (4 / 15 : ℚ).den = 15 ∧
        (1 / 35 : ℚ) ∉ Z5 ∧ (4 / 15 : ℚ) ∉ Z5)) := by
  refine ⟨Set.ext fun q => mem_Z5, ⟨⟨⟨6, mem_Z5.2 (by norm_num)⟩, rfl, ?_⟩, ⟨⟨35, mem_Z5.2 (by norm_num)⟩, rfl, ?_⟩,
    ⟨⟨7 / 3, mem_Z5.2 (by norm_num)⟩, rfl, ?_⟩, ⟨⟨15 / 4, mem_Z5.2 (by norm_num)⟩, rfl, ?_⟩⟩, ?_⟩
  · exact (isUnit_iff _).2 ⟨by norm_num, mem_Z5.2 (by norm_num)⟩
  · exact fun h => mem_Z5.1 ((isUnit_iff _).1 h).2 (by norm_num)
  · exact (isUnit_iff _).2 ⟨by norm_num, mem_Z5.2 (by norm_num)⟩
  · exact fun h => mem_Z5.1 ((isUnit_iff _).1 h).2 (by norm_num)
  · simp only [mem_Z5]
    norm_num

/-! ### What is still in view? -/

section Primes

variable {A : Set ℕ} {hA : ∀ p ∈ A, p.Prime}

/-- For `p` in `A`, an element of the ring is a multiple of `p` in the ring exactly if `p` divides its numerator in
lowest terms. -/
theorem dvd_iff {p : ℕ} (hp : p ∈ A) (x : seen A hA) : (p : seen A hA) ∣ x ↔ (p : ℤ) ∣ (x : ℚ).num := by
  have hp' := Nat.prime_iff_prime_int.1 (hA p hp)
  constructor
  · rintro ⟨z, rfl⟩
    have e : ((p * z : seen A hA) : ℚ) = p * (z : ℚ) := by push_cast; rfl
    rw [e]
    have h : ((p : ℚ) * z).num * ((z : ℚ).den : ℤ) = p * ((z : ℚ).num * ((p : ℚ) * z).den) := by
      have h1 := Rat.mul_den_eq_num ((p : ℚ) * z)
      have h2 := Rat.mul_den_eq_num (z : ℚ)
      have : (((p : ℚ) * z).num : ℚ) * (z : ℚ).den = p * ((z : ℚ).num * ((p : ℚ) * z).den) := by
        rw [← h1, ← h2]; ring
      exact_mod_cast this
    exact (hp'.dvd_or_dvd ⟨_, h⟩).resolve_right fun h => z.2 p hp (Int.natCast_dvd_natCast.1 h)
  · rintro ⟨m, hm⟩
    refine ⟨⟨m / ((x : ℚ).den : ℤ), div_mem _ _ fun q hq h => x.2 q hq (Int.natCast_dvd_natCast.1 h)⟩,
      Subtype.ext ?_⟩
    push_cast
    conv_lhs => rw [← Rat.num_div_den (x : ℚ), hm]
    push_cast
    ring

theorem multiples_prime {p : ℕ} (hp : p ∈ A) : (Ideal.span {(p : seen A hA)}).IsPrime := by
  have hp' := Nat.prime_iff_prime_int.1 (hA p hp)
  refine ⟨(Ideal.ne_top_iff_one _).2 ?_, fun {x y} => ?_⟩
  · rw [Ideal.mem_span_singleton, dvd_iff hp]
    exact hp'.not_dvd_one
  · rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton, dvd_iff hp, dvd_iff hp,
      dvd_iff hp]
    intro h
    have e : ((x : ℚ) * y).num * (((x : ℚ).den : ℤ) * (y : ℚ).den) =
        (x : ℚ).num * (y : ℚ).num * ((x : ℚ) * y).den := by
      have h1 := Rat.mul_den_eq_num ((x : ℚ) * y)
      have h2 := Rat.mul_den_eq_num (x : ℚ)
      have h3 := Rat.mul_den_eq_num (y : ℚ)
      have : (((x : ℚ) * y).num : ℚ) * ((x : ℚ).den * (y : ℚ).den) =
          (x : ℚ).num * (y : ℚ).num * ((x : ℚ) * y).den := by
        rw [← h1, ← h2, ← h3]; ring
      exact_mod_cast this
    have h' : (p : ℤ) ∣ (x : ℚ).num * (y : ℚ).num * ((x : ℚ) * y).den := e ▸ Dvd.dvd.mul_right h _
    exact hp'.dvd_or_dvd ((hp'.dvd_or_dvd h').resolve_right
      fun h => (x * y).2 p hp (Int.natCast_dvd_natCast.1 h))

/-- A prime number outside `A` has an inverse in the ring. -/
theorem other_prime {p : ℕ} (hp : p.Prime) (h : p ∉ A) : IsUnit (p : seen A hA) := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [isUnit_iff]
  push_cast
  refine ⟨p0, ?_⟩
  have := div_mem (hA := hA) 1 (p : ℤ) fun q hq hd =>
    h ((Nat.prime_dvd_prime_iff_eq (hA q hq) hp).1 (Int.natCast_dvd_natCast.1 hd) ▸ hq)
  rwa [Int.cast_one, Int.cast_natCast, one_div] at this

/-- A prime ideal that contains the image of a natural number `n ≠ 0` contains the image of a prime number. -/
theorem prime_in {T : Type*} [CommRing T] (Q : Ideal T) (hQ : Q.IsPrime) (n : ℕ) (hn : n ≠ 0) (h : (n : T) ∈ Q) :
    ∃ p : ℕ, p.Prime ∧ (p : T) ∈ Q := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact absurd ((Ideal.eq_top_iff_one Q).2 (by simpa using h)) hQ.ne_top
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul] at h
    rcases hQ.mem_or_mem h with h | h
    · exact iha (left_ne_zero_of_mul hn) h
    · exact ihb (right_ne_zero_of_mul hn) h

/-- The prime ideals of the ring are `{0}` and the multiples of each `p` in `A`. -/
theorem primes_of_seen (Q : Ideal (seen A hA)) :
    Q.IsPrime ↔ Q = ⊥ ∨ ∃ p ∈ A, Q = Ideal.span {(p : seen A hA)} := by
  constructor
  · intro hQ
    by_cases hb : Q = ⊥
    · exact Or.inl hb
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have num (y : seen A hA) (hy : y ∈ Q) : (((y : ℚ).num : ℤ) : seen A hA) ∈ Q := by
      have e : (((y : ℚ).num : ℤ) : seen A hA) = ((y : ℚ).den : seen A hA) * y := Subtype.ext (by
        push_cast
        rw [mul_comm]
        exact (Rat.mul_den_eq_num (y : ℚ)).symm)
      rw [e]
      exact Q.mul_mem_left _ hy
    have nat : (((x : ℚ).num.natAbs : ℕ) : seen A hA) ∈ Q := by
      rcases Int.natAbs_eq (x : ℚ).num with h | h
      · have := num x hx
        rw [h] at this
        simpa using this
      · have := num x hx
        rw [h] at this
        simpa using this
    obtain ⟨p, hp, hpQ⟩ := prime_in Q hQ _ (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 fun h => x0 (Subtype.ext h))) nat
    have hpA : p ∈ A := by
      by_contra h
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hpQ (other_prime hp h))
    refine Or.inr ⟨p, hpA, le_antisymm (fun y hy => ?_) ((Ideal.span_singleton_le_iff_mem Q).2 hpQ)⟩
    rw [Ideal.mem_span_singleton, dvd_iff hpA]
    by_contra h
    obtain ⟨u, v, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 h
    refine hQ.ne_top ((Ideal.eq_top_iff_one Q).2 ?_)
    have e' : (1 : seen A hA) = u * p + v * ((y : ℚ).num : ℤ) := by exact_mod_cast e.symm
    rw [e']
    exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ (num y hy))
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Ideal.isPrime_bot
    · exact multiples_prime hp

theorem multiples_ne_bot {p : ℕ} (hp : p ∈ A) : (⊥ : Ideal (seen A hA)) ≠ Ideal.span {(p : seen A hA)} := by
  intro h
  have := Ideal.span_singleton_eq_bot.1 h.symm
  exact (hA p hp).ne_zero (by exact_mod_cast congrArg (Subtype.val : _ → ℚ) this)

end Primes

/-- The set of the multiples of `n` in a ring. -/
def multiples {T : Type*} [CommRing T] (n : T) : Set T := {x | ∃ y, x = n * y}

/-- The set `s` is a prime ideal, as the questions define it. -/
def PrimeIdeal {T : Type*} [CommRing T] (s : Set T) : Prop :=
  ∃ P : Ideal T, (P : Set T) = s ∧ (P : Set T) ≠ Set.univ ∧ ∀ a b : T, a * b ∈ P → a ∈ P ∨ b ∈ P

theorem primeIdeal_iff {T : Type*} [CommRing T] (s : Set T) :
    PrimeIdeal s ↔ ∃ P : Ideal T, (P : Set T) = s ∧ P.IsPrime := by
  refine exists_congr fun P => and_congr_right fun _ => ?_
  have e : (P : Set T) ≠ Set.univ ↔ P ≠ ⊤ := not_congr ⟨fun h => SetLike.coe_injective h, fun h => by rw [h]; rfl⟩
  rw [Ideal.isPrime_iff, e]

theorem coe_span {T : Type*} [CommRing T] (n : T) : ((Ideal.span {n} : Ideal T) : Set T) = multiples n :=
  Set.ext fun _ => Ideal.mem_span_singleton

theorem multiples_iff {T : Type*} [CommRing T] (n : T) : PrimeIdeal (multiples n) ↔ (Ideal.span {n}).IsPrime := by
  rw [primeIdeal_iff, ← coe_span]
  exact ⟨fun ⟨P, h, hP⟩ => SetLike.coe_injective h ▸ hP, fun h => ⟨_, rfl, h⟩⟩

theorem seven_prime : ∀ p ∈ ({7} : Set ℕ), p.Prime := by
  rintro p rfl
  norm_num

/-- `ℤ₍₇₎`, the rational numbers whose denominator in lowest terms is not divisible by `7`. -/
def Z7 : Subring ℚ := seen {7} seven_prime

theorem mem_Z7 {q : ℚ} : q ∈ Z7 ↔ ¬ 7 ∣ q.den := by
  rw [Z7, mem_seen]
  simp

/-- `dev.ring.points.near.around-a-prime/primes-near-seven`. In the ring of the rational numbers whose denominator in
lowest terms is not divisible by `7`, the set `{0}` and the multiples of `7` are prime ideals. The multiples of `5` are
the whole ring, and the multiples of `49` contain `7 · 7` but not `7`, so they are none. -/
theorem primes_near_seven :
    (Z7 : Set ℚ) = {q : ℚ | ¬ 7 ∣ q.den} ∧
    (PrimeIdeal ({0} : Set Z7) ∧ PrimeIdeal (multiples (7 : Z7)) ∧ ¬ PrimeIdeal (multiples (5 : Z7)) ∧
      ¬ PrimeIdeal (multiples (49 : Z7))) ∧
    -- the explanation
    ((∀ a b : Z7, a * b = 0 → a = 0 ∨ b = 0) ∧
      ((∀ x : Z7, x ∈ multiples (7 : Z7) ↔ (7 : ℤ) ∣ (x : ℚ).num) ∧
        ∀ a b : Z7, (7 : ℤ) ∣ ((a * b : Z7) : ℚ).num → (7 : ℤ) ∣ (a : ℚ).num ∨ (7 : ℤ) ∣ (b : ℚ).num) ∧
      ((∃ x : Z7, (x : ℚ) = 1 / 5 ∧ 1 = 5 * x) ∧ multiples (5 : Z7) = Set.univ) ∧
      ((7 : Z7) * 7 = 49 ∧ (7 : Z7) ∉ multiples (49 : Z7) ∧ (1 / 7 : ℚ) ∉ Z7)) := by
  have p7 : (Ideal.span {(7 : Z7)}).IsPrime := by
    have := multiples_prime (hA := seven_prime) (Set.mem_singleton 7)
    rwa [Nat.cast_ofNat] at this
  have num (x : Z7) : x ∈ multiples (7 : Z7) ↔ (7 : ℤ) ∣ (x : ℚ).num := by
    have := dvd_iff (hA := seven_prime) (Set.mem_singleton 7) x
    rwa [Nat.cast_ofNat] at this
  have fifth : (1 : Z7) = 5 * ⟨1 / 5, mem_Z7.2 (by norm_num)⟩ := Subtype.ext (by
    change (1 : ℚ) = 5 * (1 / 5)
    norm_num)
  have all : multiples (5 : Z7) = Set.univ := Set.eq_univ_of_forall fun x =>
    ⟨⟨1 / 5, mem_Z7.2 (by norm_num)⟩ * x, by rw [← mul_assoc, ← fifth, one_mul]⟩
  have sq : (7 : Z7) * 7 = 49 := by norm_num
  have seventh : (1 / 7 : ℚ) ∉ Z7 := fun h => mem_Z7.1 h (by norm_num)
  have not49 : (7 : Z7) ∉ multiples (49 : Z7) := by
    rintro ⟨y, hy⟩
    have h : (7 : ℚ) = 49 * y := congrArg Subtype.val hy
    have h' : (y : ℚ) = 1 / 7 := by linarith
    exact seventh (h' ▸ y.2)
  refine ⟨Set.ext fun q => mem_Z7, ⟨?_, (multiples_iff _).2 p7, ?_, ?_⟩, fun a b => mul_eq_zero.1,
    ⟨num, fun a b h => ?_⟩, ⟨⟨_, rfl, fifth⟩, all⟩, sq, not49, seventh⟩
  · exact (primeIdeal_iff _).2 ⟨⊥, rfl, Ideal.isPrime_bot⟩
  · rintro ⟨P, h, h', -⟩
    exact h' (h.trans all)
  · rintro ⟨P, h, -, h'⟩
    have mem (x : Z7) : x ∈ P ↔ x ∈ multiples (49 : Z7) := by rw [← h]; rfl
    exact not49 ((mem 7).1 ((h' 7 7 ((mem _).2 ⟨1, by rw [sq, mul_one]⟩)).elim id id))
  · rw [← num, ← coe_span] at h
    rw [← num, ← num, ← coe_span]
    exact p7.mem_or_mem h

theorem eleven_prime : ∀ p ∈ ({11} : Set ℕ), p.Prime := by
  rintro p rfl
  norm_num

theorem two_three_prime : ∀ p ∈ ({2, 3} : Set ℕ), p.Prime := by
  rintro p (rfl | rfl) <;> norm_num

/-- The prime ideals of `ℤ/12` are the multiples of `2` and the multiples of `3`. -/
theorem primes_twelve (Q : Ideal (ZMod 12)) : Q.IsPrime ↔ Q = Ideal.span {2} ∨ Q = Ideal.span {3} := by
  have mem (n x : ZMod 12) : x ∈ Ideal.span {n} ↔ ∃ y, x = n * y := Ideal.mem_span_singleton
  constructor
  · intro hQ
    have one : (1 : ZMod 12) ∉ Q := (Ideal.ne_top_iff_one Q).1 hQ.ne_top
    have h : (2 : ZMod 12) * 2 * 3 ∈ Q := (show (2 : ZMod 12) * 2 * 3 = 0 by decide) ▸ Q.zero_mem
    have h' : (2 : ZMod 12) ∈ Q ∨ (3 : ZMod 12) ∈ Q :=
      (hQ.mem_or_mem h).imp_left fun h => (hQ.mem_or_mem h).elim id id
    refine h'.imp (fun h => ?_) (fun h => ?_)
    · refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem Q).2 h)
      rw [mem]
      have : ∀ x : ZMod 12, (∃ y, x = 2 * y) ∨ ∃ y z, 1 = z * x + y * 2 := by decide
      refine (this x).resolve_right ?_
      rintro ⟨y, z, e⟩
      exact one (e ▸ Q.add_mem (Q.mul_mem_left z hx) (Q.mul_mem_left y h))
    · refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem Q).2 h)
      rw [mem]
      have : ∀ x : ZMod 12, (∃ y, x = 3 * y) ∨ ∃ y z, 1 = z * x + y * 3 := by decide
      refine (this x).resolve_right ?_
      rintro ⟨y, z, e⟩
      exact one (e ▸ Q.add_mem (Q.mul_mem_left z hx) (Q.mul_mem_left y h))
  · rintro (rfl | rfl)
    · refine ⟨(Ideal.ne_top_iff_one _).2 (by rw [mem]; decide), fun {x y} => ?_⟩
      rw [mem, mem, mem]
      revert x y
      decide
    · refine ⟨(Ideal.ne_top_iff_one _).2 (by rw [mem]; decide), fun {x y} => ?_⟩
      rw [mem, mem, mem]
      revert x y
      decide

/-- `dev.ring.points.near.around-a-prime/count-the-primes`. The numbers of prime ideals are `2, 3, 2, 1`, and the prime
ideals are the ones that the explanation names. -/
theorem count_the_primes :
    ((seen {11} eleven_prime : Set ℚ) = {q : ℚ | ¬ 11 ∣ q.den} ∧
      (seen {2, 3} two_three_prime : Set ℚ) = {q : ℚ | ¬ 2 ∣ q.den ∧ ¬ 3 ∣ q.den}) ∧
    ({Q : Ideal (seen {11} eleven_prime) | Q.IsPrime}.ncard = 2 ∧
      {Q : Ideal (seen {2, 3} two_three_prime) | Q.IsPrime}.ncard = 3 ∧
      {Q : Ideal (ZMod 12) | Q.IsPrime}.ncard = 2 ∧ {Q : Ideal ℚ | Q.IsPrime}.ncard = 1) ∧
    -- the explanation
    ({Q : Ideal (seen {11} eleven_prime) | Q.IsPrime} = {⊥, Ideal.span {11}} ∧
      {Q : Ideal (seen {2, 3} two_three_prime) | Q.IsPrime} = {⊥, Ideal.span {2}, Ideal.span {3}} ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → IsUnit (p : seen {2, 3} two_three_prime)) ∧
      {Q : Ideal (ZMod 12) | Q.IsPrime} = {Ideal.span {2}, Ideal.span {3}} ∧
      (¬ (⊥ : Ideal (ZMod 12)).IsPrime ∧ (3 : ZMod 12) * 4 = 0) ∧
      ∀ (K : Type*) [Field K] (I : Ideal K), I = ⊥ ∨ I = ⊤) := by
  have e11 : {Q : Ideal (seen {11} eleven_prime) | Q.IsPrime} = {⊥, Ideal.span {11}} := by
    ext Q
    change Q.IsPrime ↔ Q = ⊥ ∨ Q = Ideal.span {11}
    rw [primes_of_seen]
    simp
  have e23 : {Q : Ideal (seen {2, 3} two_three_prime) | Q.IsPrime} = {⊥, Ideal.span {2}, Ideal.span {3}} := by
    ext Q
    change Q.IsPrime ↔ Q = ⊥ ∨ Q = Ideal.span {2} ∨ Q = Ideal.span {3}
    rw [primes_of_seen]
    simp
  have e12 : {Q : Ideal (ZMod 12) | Q.IsPrime} = {Ideal.span {2}, Ideal.span {3}} := Set.ext primes_twelve
  have eQ : {Q : Ideal ℚ | Q.IsPrime} = {⊥} := by
    ext Q
    exact ⟨fun h => (Ideal.eq_bot_or_top Q).resolve_right (Ideal.IsPrime.ne_top h), fun h => by
      rw [Set.mem_singleton_iff.1 h]; exact Ideal.isPrime_bot⟩
  have b11 : (⊥ : Ideal (seen {11} eleven_prime)) ≠ Ideal.span {11} := by
    simpa using multiples_ne_bot (hA := eleven_prime) (Set.mem_singleton 11)
  have b2 : (⊥ : Ideal (seen {2, 3} two_three_prime)) ≠ Ideal.span {2} := by
    simpa using multiples_ne_bot (hA := two_three_prime) (Set.mem_insert 2 {3})
  have b3 : (⊥ : Ideal (seen {2, 3} two_three_prime)) ≠ Ideal.span {3} := by
    simpa using multiples_ne_bot (hA := two_three_prime) (Set.mem_insert_of_mem 2 (Set.mem_singleton 3))
  have n23 : (Ideal.span {2} : Ideal (seen {2, 3} two_three_prime)) ≠ Ideal.span {3} := by
    intro h
    have h2 : (2 : seen {2, 3} two_three_prime) ∈ Ideal.span {(3 : seen {2, 3} two_three_prime)} :=
      h ▸ Ideal.mem_span_singleton_self _
    have := (dvd_iff (hA := two_three_prime) (p := 3) (Set.mem_insert_of_mem 2 (Set.mem_singleton 3)) 2).1
      (by simpa using Ideal.mem_span_singleton.1 h2)
    change (3 : ℤ) ∣ (2 : ℚ).num at this
    norm_num at this
  have n12 : (Ideal.span {2} : Ideal (ZMod 12)) ≠ Ideal.span {3} := by
    intro h
    have h2 : (2 : ZMod 12) ∈ Ideal.span {(3 : ZMod 12)} := h ▸ Ideal.mem_span_singleton_self _
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h2
    revert y
    decide
  refine ⟨⟨?_, ?_⟩, ⟨by rw [e11, Set.ncard_pair b11], ?_, by rw [e12, Set.ncard_pair n12],
    by rw [eQ, Set.ncard_singleton]⟩, e11, e23, fun p hp h2 h3 => other_prime hp ?_, e12, ⟨fun h => ?_, by decide⟩,
    fun K _ I => Ideal.eq_bot_or_top I⟩
  · ext q
    simp [mem_seen]
  · ext q
    simp [mem_seen]
  · rw [e23, Set.ncard_insert_of_notMem (by simp [b2, b3]), Set.ncard_pair n23]
  · simp [h2, h3]
  · have := h.mem_or_mem (show (3 : ZMod 12) * 4 ∈ (⊥ : Ideal (ZMod 12)) by
      rw [show (3 : ZMod 12) * 4 = 0 by decide]; exact Ideal.zero_mem _)
    rw [Ideal.mem_bot, Ideal.mem_bot] at this
    revert this
    decide

/-! ### Near every point -/

/-- `dev.ring.points.near.around-a-prime/zero-near-two`. Let `P` be the ideal of the even elements of `ℤ/12`, which is
prime. In `R_P` the fractions `4/1` and `8/1` are `0`, and `6/1` and `3/1` are not. Equality of fractions means what the
question says. -/
theorem zero_near_two :
    (∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] (a b : R) (s t : P.primeCompl),
      (mk a s : Localization P.primeCompl) = mk b t ↔ ∃ u, u ∉ P ∧ u * (a * t - b * s) = 0) ∧
    (∃ P : Ideal (ZMod 12), P.IsPrime ∧ (P : Set (ZMod 12)) = multiples 2) ∧
    ∀ (P : Ideal (ZMod 12)) [P.IsPrime], (P : Set (ZMod 12)) = multiples 2 →
      ((mk 4 1 : Localization P.primeCompl) = 0 ∧ (mk 6 1 : Localization P.primeCompl) ≠ 0 ∧
        (mk 8 1 : Localization P.primeCompl) = 0 ∧ (mk 3 1 : Localization P.primeCompl) ≠ 0) ∧
      -- the explanation
      ((P.primeCompl : Set (ZMod 12)) = {1, 3, 5, 7, 9, 11} ∧ (3 : ZMod 12) * 4 = 0 ∧ (3 : ZMod 12) * 8 = 0 ∧
        ∀ u ∈ P.primeCompl, u * 6 = 6 ∧ u * 3 ∉ P ∧ u * 3 ≠ 0) := by
  refine ⟨fun R _ P _ a b s t => mk_eq_iff a b s t, ⟨_, (primes_twelve _).2 (Or.inl rfl), coe_span _⟩,
    fun P _ h => ?_⟩
  have mem (x : ZMod 12) : x ∈ P ↔ ∃ y, x = 2 * y := by rw [← SetLike.mem_coe, h]; rfl
  have odd (x : ZMod 12) : x ∈ P.primeCompl ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11 := by
    rw [Ideal.mem_primeCompl_iff, mem]
    revert x
    decide
  have key : ∀ u ∈ P.primeCompl, u * 6 = 6 ∧ u * 3 ∉ P ∧ u * 3 ≠ 0 := by
    intro u hu
    rw [odd] at hu
    rw [mem]
    revert u
    decide
  have three : (3 : ZMod 12) ∈ P.primeCompl := (odd 3).2 (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Set.ext odd, by decide, by decide, key⟩
  · exact (mk_eq_zero_iff _ _).2 ⟨3, three, by decide⟩
  · rw [Ne, mk_eq_zero_iff]
    rintro ⟨u, hu, e⟩
    rw [(key u hu).1] at e
    revert e
    decide
  · exact (mk_eq_zero_iff _ _).2 ⟨3, three, by decide⟩
  · rw [Ne, mk_eq_zero_iff]
    rintro ⟨u, hu, e⟩
    exact (key u hu).2.2 e

/-- An element whose fraction `x/1` has an inverse in `R_P` lies outside `P`. -/
theorem outside {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] {x : R}
    (h : IsUnit (mk x 1 : Localization P.primeCompl)) : x ∉ P := fun hx =>
  (LocalPrime.mem_iff_not_unit P _).1 ((LocalPrime.mem_m P x 1).2 hx) h

/-- `dev.ring.points.near.around-a-prime/what-can-be-checked`. In every commutative ring, an element that is `0` near
every maximal ideal is `0`, and one that has an inverse near every maximal ideal has an inverse. The two statements with
"or" hold for `2` and `3` near every maximal ideal of `ℤ/6`, but not in `ℤ/6`. -/
theorem what_can_be_checked :
    ((∀ (R : Type*) [CommRing R] (x : R),
        (∀ (P : Ideal R) [P.IsMaximal], (mk x 1 : Localization P.primeCompl) = 0) → x = 0) ∧
      (∀ (R : Type*) [CommRing R] (x : R),
        (∀ (P : Ideal R) [P.IsMaximal], IsUnit (mk x 1 : Localization P.primeCompl)) → IsUnit x) ∧
      (¬ ∀ (R : Type) [CommRing R] (x y : R),
        (∀ (P : Ideal R) [P.IsMaximal],
          (mk x 1 : Localization P.primeCompl) = 0 ∨ (mk y 1 : Localization P.primeCompl) = 0) → x = 0 ∨ y = 0) ∧
      ¬ ∀ (R : Type) [CommRing R] (x : R),
        (∀ (P : Ideal R) [P.IsMaximal],
          (mk x 1 : Localization P.primeCompl) = 0 ∨ IsUnit (mk x 1 : Localization P.primeCompl)) →
        x = 0 ∨ IsUnit x) ∧
    -- the explanation
    ((∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsMaximal] (x : R),
        IsUnit (mk x 1 : Localization P.primeCompl) → x ∉ P) ∧
      (∀ (R : Type*) [CommRing R] (x : R), (∀ P : Ideal R, P.IsMaximal → x ∉ P) → IsUnit x) ∧
      (∀ (P : Ideal (ZMod 6)) [P.IsMaximal], (P : Set (ZMod 6)) = multiples 2 ∨ (P : Set (ZMod 6)) = multiples 3) ∧
      (∀ (P : Ideal (ZMod 6)) [P.IsMaximal], (P : Set (ZMod 6)) = multiples 2 →
        (mk 2 1 : Localization P.primeCompl) = 0 ∧ (mk 3 1 : Localization P.primeCompl) = 1) ∧
      (∀ (P : Ideal (ZMod 6)) [P.IsMaximal], (P : Set (ZMod 6)) = multiples 3 →
        IsUnit (mk 2 1 : Localization P.primeCompl) ∧ (mk 3 1 : Localization P.primeCompl) = 0) ∧
      (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 6)) := by
  have unit : ∀ (R : Type _) [CommRing R] (x : R), (∀ P : Ideal R, P.IsMaximal → x ∉ P) → IsUnit x := by
    intro R _ x h
    by_contra hx
    obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hx
    exact h M hM hxM
  have m2 (x : ZMod 6) : x ∈ (multiples 2 : Set (ZMod 6)) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
    change (∃ y, x = 2 * y) ↔ _
    revert x
    decide
  have m3 (x : ZMod 6) : x ∈ (multiples 3 : Set (ZMod 6)) ↔ x = 0 ∨ x = 3 := by
    change (∃ y, x = 3 * y) ↔ _
    revert x
    decide
  have two : ∀ (P : Ideal (ZMod 6)) [P.IsMaximal],
      (P : Set (ZMod 6)) = multiples 2 ∨ (P : Set (ZMod 6)) = multiples 3 := by
    intro P hP
    exact ((LocalPrime.primesSix P).1 hP.isPrime).imp (fun h => h.trans (Set.ext m2).symm)
      fun h => h.trans (Set.ext m3).symm
  have first : ∀ (P : Ideal (ZMod 6)) [P.IsMaximal], (P : Set (ZMod 6)) = multiples 2 →
      (mk 2 1 : Localization P.primeCompl) = 0 ∧ (mk 3 1 : Localization P.primeCompl) = 1 := by
    intro P _ h
    have three : (3 : ZMod 6) ∈ P.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, ← SetLike.mem_coe, h, m2]
      decide
    refine ⟨(mk_eq_zero_iff _ _).2 ⟨3, three, by decide⟩, ?_⟩
    rw [← mk_one, mk_eq_iff]
    exact ⟨3, three, by change (3 : ZMod 6) * (3 * 1 - 1 * 1) = 0; decide⟩
  have second : ∀ (P : Ideal (ZMod 6)) [P.IsMaximal], (P : Set (ZMod 6)) = multiples 3 →
      IsUnit (mk 2 1 : Localization P.primeCompl) ∧ (mk 3 1 : Localization P.primeCompl) = 0 := by
    intro P _ h
    have h2 : (2 : ZMod 6) ∈ P.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, ← SetLike.mem_coe, h, m3]
      decide
    exact ⟨isUnit_den (⟨2, h2⟩ : P.primeCompl), (mk_eq_zero_iff _ _).2 ⟨2, h2, by decide⟩⟩
  have n2 : ¬ IsUnit (2 : ZMod 6) := by
    intro h
    obtain ⟨z, hz⟩ := h.exists_right_inv
    revert z
    decide
  refine ⟨⟨fun R _ x h => LocalPrime.zeroLocally x h, fun R _ x h => ?_, fun claim => ?_, fun claim => ?_⟩,
    fun R _ P _ x h => outside P h, unit, two, first, second, by decide, by decide, n2⟩
  · by_contra hx
    obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hx
    exact outside M (h M) hxM
  · have := claim (ZMod 6) 2 3 fun P _ => (two P).imp (fun h => (first P h).1) fun h => (second P h).2
    revert this
    decide
  · have := claim (ZMod 6) 2 fun P _ => (two P).imp (fun h => (first P h).1) fun h => (second P h).1
    exact this.elim (by decide) n2

end Arche.Drills.Items.AroundAPrime
