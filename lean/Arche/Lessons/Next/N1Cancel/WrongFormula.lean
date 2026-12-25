import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for `ring.cancel.power-additive.proof`, `ring.cancel.false-one-ring.witness`,
`x.ring.cancel.binomial-gcd.solution` and `x.ring.cancel.fermat.solution`.
-/

namespace Arche.Lessons.Next.N1Cancel.WrongFormula

open Polynomial Finset

universe w

/-- The formula `(a + b)^n = a^n + b^n` in every commutative ring of characteristic `m`. -/
def Additive (m n : ℕ) : Prop :=
  ∀ (R : Type w) [CommRing R] [CharP R m] (a b : R), (a + b) ^ n = a ^ n + b ^ n

/-- Step 1. For a prime `m` and `n = m^k` the formula holds. -/
theorem step1 (m k : ℕ) (hm : m.Prime) : Additive.{w} m (m ^ k) := by
  intro R _ _ a b
  have := Fact.mk hm
  exact add_pow_char_pow a b m k

/-- Comparing coefficients: the formula for `X` and `1` over `ℤ/m` says that `m` divides the
inner binomial coefficients. -/
theorem compare (m n : ℕ) (h : (X + 1 : (ZMod m)[X]) ^ n = X ^ n + 1) (i : ℕ) (h0 : 0 < i)
    (hi : i < n) : m ∣ n.choose i := by
  have := congrArg (fun f : (ZMod m)[X] => f.coeff i) h
  simp only [coeff_X_add_one_pow, Polynomial.coeff_add, coeff_X_pow, coeff_one, ite_eq_right hi.ne,
    ite_eq_right h0.ne', add_zero] at this
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

/-- The converse of `compare`, by the binomial theorem, in any commutative ring in which `m = 0`. -/
theorem expand {R : Type*} [CommRing R] (m n : ℕ) (hn : 2 ≤ n) (hm : (m : R) = 0)
    (h : ∀ i, 0 < i → i < n → m ∣ n.choose i) (a b : R) : (a + b) ^ n = a ^ n + b ^ n := by
  rw [add_pow, sum_range_succ, sum_range_eq_add_Ico _ (by omega : 0 < n), sum_eq_zero]
  · simp [add_comm]
  · intro i hi
    obtain ⟨c, hc⟩ := h i (by have := mem_Ico.mp hi; omega) (mem_Ico.mp hi).2
    rw [hc, Nat.cast_mul, hm, zero_mul, mul_zero]

/-- Step 2. If the formula holds in characteristic `m`, then `m` divides the inner coefficients. -/
theorem step2 (m n : ℕ) (h : Additive.{w} m n) (i : ℕ) (h0 : 0 < i) (hi : i < n) :
    m ∣ n.choose i := by
  refine compare m n ?_ i h0 hi
  let e : ULift.{w} (ZMod m)[X] ≃+* (ZMod m)[X] := ULift.ringEquiv
  have := congrArg e (h (ULift.{w} (ZMod m)[X]) (e.symm X) (e.symm 1))
  simpa using this

/-- Step 3. If the formula holds, then `n` is a power of each prime factor `q` of `m`. -/
theorem step3 (m n : ℕ) (hn : 2 ≤ n) (h : Additive.{w} m n) (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) :
    ∃ j, 1 ≤ j ∧ n = q ^ j := by
  have := Fact.mk hq
  obtain ⟨j, s, hs, hjs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact hs (dvd_zero q))
  have hpos : 0 < q ^ j := pow_pos hq.pos j
  -- by the second step the formula for `X` and `1` holds over `ℤ/q` too
  have h1 : (X + 1 : (ZMod q)[X]) ^ n = X ^ n + 1 := by
    have := expand (R := (ZMod q)[X]) q n hn (CharP.cast_eq_zero _ q)
      (fun i h0 hi => hqm.trans (step2 m n h i h0 hi)) X 1
    rwa [one_pow] at this
  -- and the left side is `(X^(q^j) + 1)^s`
  have h2 : (X + 1 : (ZMod q)[X]) ^ n = (X ^ q ^ j + 1) ^ s := by
    have := step1 q j hq (ZMod q)[X] X 1
    rw [hjs, pow_mul, this, one_pow]
  have hs1 : s = 1 := by
    by_contra hne
    have hlt : q ^ j < n := by rw [hjs]; exact lt_mul_of_one_lt_right hpos (by omega)
    have c := congrArg (fun f : (ZMod q)[X] => f.coeff (q ^ j)) (h2.symm.trans h1)
    have c1 : ((X ^ q ^ j + 1 : (ZMod q)[X]) ^ s).coeff (q ^ j) = s := by
      have : ((X ^ q ^ j + 1 : (ZMod q)[X]) ^ s) = Polynomial.expand (ZMod q) (q ^ j)
          ((X + 1) ^ s) := by simp
      have e := coeff_expand_mul (R := ZMod q) hpos ((X + 1) ^ s) 1
      rw [one_mul] at e
      rw [this, e, coeff_X_add_one_pow, Nat.choose_one_right]
    simp only [c1, Polynomial.coeff_add, coeff_X_pow, coeff_one, ite_eq_right hlt.ne, ite_eq_right hpos.ne',
      add_zero] at c
    exact hs ((ZMod.natCast_eq_zero_iff _ _).mp c)
  rw [hs1, mul_one] at hjs
  refine ⟨j, Nat.one_le_iff_ne_zero.mpr ?_, hjs⟩
  rintro rfl
  rw [pow_zero] at hjs
  omega

/-- For `1 ≤ t < q^j` the numbers `t` and `q^j - t` are divisible by the same powers of `q`. -/
theorem same_powers (q j t : ℕ) (hq : q.Prime) (h0 : 0 < t) (ht : t < q ^ j) :
    (q ^ j - t).factorization q = t.factorization q := by
  have key (e : ℕ) : q ^ e ∣ q ^ j - t ↔ q ^ e ∣ t := by
    by_cases he : e ≤ j
    · exact (Nat.dvd_sub_iff_right ht.le (pow_dvd_pow q he))
    · have : q ^ j < q ^ e := Nat.pow_lt_pow_right hq.one_lt (by omega)
      exact ⟨fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega),
        fun h => absurd (Nat.le_of_dvd h0 h) (by omega)⟩
  refine eq_of_forall_le_iff fun e => ?_
  rw [← hq.pow_dvd_iff_le_factorization (by omega), ← hq.pow_dvd_iff_le_factorization h0.ne', key]

/-- The product `∏ (q^j - t)/t` over `1 ≤ t ≤ K`, which is a binomial coefficient, has no factor
`q`: in each fraction the powers of `q` cancel. -/
theorem no_factor (q j : ℕ) (hq : q.Prime) (K : ℕ) (hK : K < q ^ j) :
    (((q ^ j - 1).choose K : ℕ) : ℚ) = ∏ t ∈ Icc 1 K, ((q ^ j - t : ℕ) : ℚ) / t ∧
    ((q ^ j - 1).choose K).factorization q = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have r : (q ^ j - 1).choose (K + 1) * (K + 1) = (q ^ j - 1).choose K * (q ^ j - (K + 1)) := by
      rw [Nat.choose_succ_right_eq, Nat.sub_sub, add_comm 1 K]
    constructor
    · rw [prod_Icc_succ_top (by omega), ← ih1, ← mul_div_assoc,
        eq_div_iff (by positivity)]
      exact_mod_cast r
    · have p1 : (q ^ j - 1).choose (K + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
      have p2 : (q ^ j - 1).choose K ≠ 0 := (Nat.choose_pos (by omega)).ne'
      have e := congrArg (fun x => x.factorization q) r
      simp only [Nat.factorization_mul p1 (by omega : K + 1 ≠ 0),
        Nat.factorization_mul p2 (by omega : q ^ j - (K + 1) ≠ 0), add_apply, ih2,
        same_powers q j (K + 1) hq (by omega) hK] at e
      omega

/-- Step 4. If the formula holds, then `m` is a prime and `n` is a power of `m`. -/
theorem step4 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Additive.{w} m n) :
    m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k := by
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨j, hj, hnj⟩ := step3 m n hn h q hq hqm
  -- `m` has only the prime factor `q`
  have only (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = q := by
    obtain ⟨i, hi, hni⟩ := step3 m n hn h p hp hpm
    have : p ∣ q ^ j := by rw [← hnj, hni]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this)
  have hmr : m = q ^ m.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {p} hp hpm => only p hp hpm
  set r := m.primeFactorsList.length
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, pow_zero] at hmr; omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hlt : q ^ i < q ^ (i + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
  have hpos : 0 < q ^ i := pow_pos hq.pos i
  have hd : m ∣ (q ^ (i + 1)).choose (q ^ i) := by
    have := step2 m n h (q ^ i) hpos (by omega)
    rwa [hnj] at this
  have hc : (q ^ (i + 1)).choose (q ^ i) = q * (q ^ (i + 1) - 1).choose (q ^ i - 1) := by
    have e := Nat.add_one_mul_choose_eq (q ^ (i + 1) - 1) (q ^ i - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at e
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [← e, pow_succ]
    ring
  have hr1 : r = 1 := by
    by_contra hne
    have h2 : q * q ∣ q * (q ^ (i + 1) - 1).choose (q ^ i - 1) := by
      rw [← hc, ← sq]
      exact (pow_dvd_pow q (by omega : 2 ≤ r)).trans (hmr ▸ hd)
    have h3 := Nat.dvd_of_mul_dvd_mul_left hq.pos h2
    have h4 := (no_factor q (i + 1) hq (q ^ i - 1) (by omega)).2
    have h5 := (hq.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne').mp h3
    omega
  rw [hr1, pow_one] at hmr
  exact ⟨hmr ▸ hq, i + 1, hj, hmr ▸ hnj⟩

/-- Step 5. In characteristic `0` the formula fails for `a = b = 1`. -/
theorem step5 (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R] [CharP R 0] :
    (1 + 1 : R) ^ n ≠ 1 ^ n + 1 ^ n := by
  intro h
  have h2 : 2 < 2 ^ n := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
  have h1 : ((2 ^ n - 2 : ℕ) : R) = 0 := by
    rw [Nat.cast_sub h2.le]
    push_cast
    rw [one_pow, one_add_one_eq_two] at h
    rw [h, sub_self]
  have := (CharP.cast_eq_zero_iff R 0 _).mp h1
  omega

/-- `ring.cancel.power-additive.proof`. For `m, n ≥ 2` the formula holds in all commutative rings of
characteristic `m` if and only if `m` is a prime and `n = m^k` with `k ≥ 1`; in characteristic `0`
it fails for every `n ≥ 2` with `a = b = 1`, and `2^n ≠ 2`. -/
theorem power_additive (n : ℕ) (hn : 2 ≤ n) :
    (∀ m : ℕ, 2 ≤ m →
      ((∀ (R : Type w) [CommRing R] [CharP R m] (a b : R), (a + b) ^ n = a ^ n + b ^ n) ↔
        m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k)) ∧
    (∀ (R : Type w) [CommRing R] [CharP R 0], (1 + 1 : R) ^ n ≠ 1 ^ n + 1 ^ n) ∧
    2 ^ n ≠ 2 := by
  refine ⟨fun m hm => ⟨step4 m n hm hn, ?_⟩, fun R _ _ => step5 n hn R, ?_⟩
  · rintro ⟨hp, k, -, rfl⟩
    exact step1 m k hp
  · exact (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)).ne'

/-- `ring.cancel.false-one-ring.witness`. In `ℤ/6` the cubes of `0, …, 5` are `0, 1, 8, 27, 64, 125`
with the remainders `0, …, 5`, so `a³ = a` and cubing respects sums, though `6` is not a prime;
over `ℤ/6` the formula fails for `X` and `1`; so one ring does not decide. -/
theorem one_ring :
    (List.range 6).map (· ^ 3) = [0, 1, 8, 27, 64, 125] ∧
    (List.range 6).map (· ^ 3 % 6) = [0, 1, 2, 3, 4, 5] ∧
    (∀ a : ZMod 6, a ^ 3 = a) ∧
    (∀ a b : ZMod 6, (a + b) ^ 3 = a + b ∧ (a + b) ^ 3 = a ^ 3 + b ^ 3) ∧
    ¬ Nat.Prime 6 ∧
    ((X + 1 : (ZMod 6)[X]) ^ 3 = X ^ 3 + 3 * X ^ 2 + 3 * X + 1 ∧ (3 : ZMod 6) ≠ 0 ∧
      (X + 1 : (ZMod 6)[X]) ^ 3 ≠ X ^ 3 + 1 ^ 3) ∧
    ¬ (∀ (R : Type) [CommRing R] (m n : ℕ) [CharP R m], 2 ≤ m → 2 ≤ n →
        (∀ a b : R, (a + b) ^ n = a ^ n + b ^ n) → m.Prime ∧ ∃ k, n = m ^ k) := by
  have cube : ∀ a : ZMod 6, a ^ 3 = a := by decide
  have add (a b : ZMod 6) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by rw [cube, cube, cube]
  have np : ¬ Nat.Prime 6 := by norm_num
  have three : (3 : ZMod 6) ≠ 0 := by decide
  refine ⟨by decide, by decide, cube, fun a b => ⟨cube _, add a b⟩, np,
    ⟨by ring, three, fun h => ?_⟩, fun h => np (h (ZMod 6) 6 3 (by norm_num) (by norm_num) add).1⟩
  have hd := compare 6 3 (by rwa [one_pow] at h) 1 (by norm_num) (by norm_num)
  norm_num at hd

/-- The greatest common divisor of the inner numbers of the row `n` of Pascal's triangle. -/
def g (n : ℕ) : ℕ := (Ioo 0 n).gcd n.choose

/-- Step 1 of the problem: `m ≥ 2` divides all inner numbers if and only if `m` is a prime and `n`
is a power of it. -/
theorem common (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ i, 0 < i → i < n → m ∣ n.choose i) ↔ m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k := by
  constructor
  · intro h
    refine ((power_additive.{0} n hn).1 m hm).mp fun R _ _ a b => ?_
    exact expand m n hn (CharP.cast_eq_zero R m) h a b
  · intro h
    refine compare m n ?_
    have := ((power_additive.{0} n hn).1 m hm).mpr h (ZMod m)[X] X 1
    rwa [one_pow] at this

/-- `x.ring.cancel.binomial-gcd.solution`. For `n ≥ 2` the greatest common divisor `g n` of the
inner numbers of the row `n` is `p` if `n = p^k` with a prime `p` and `k ≥ 1`, and `1` if `n` is
not of this form; and `g 4 = 2`, `g 6 = 1`. -/
theorem binomial_gcd :
    (∀ n, 2 ≤ n →
      (∀ p k, p.Prime → 1 ≤ k → n = p ^ k → g n = p) ∧
      ((¬ ∃ p k, p.Prime ∧ 1 ≤ k ∧ n = p ^ k) → g n = 1)) ∧
    g 4 = 2 ∧ g 6 = 1 := by
  refine ⟨fun n hn => ?_, by decide, by decide⟩
  have hdiv (i : ℕ) (h0 : 0 < i) (hi : i < n) : g n ∣ n.choose i :=
    Finset.gcd_dvd (mem_Ioo.mpr ⟨h0, hi⟩)
  have hg0 : g n ≠ 0 := fun h => by
    have := hdiv 1 (by norm_num) (by omega)
    rw [h, Nat.choose_one_right, zero_dvd_iff] at this
    omega
  have hbig (h : 2 ≤ g n) := (common (g n) n h hn).mp hdiv
  constructor
  · intro p k hp hk hnk
    have hpg : p ∣ g n := Finset.dvd_gcd fun i hi =>
      (common p n hp.two_le hn).mpr ⟨hp, k, hk, hnk⟩ i (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2
    have h2 : 2 ≤ g n := hp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hpg)
    exact ((Nat.prime_dvd_prime_iff_eq hp (hbig h2).1).mp hpg).symm
  · intro h
    by_contra h1
    obtain ⟨hp, k, hk, hnk⟩ := hbig (by omega)
    exact h ⟨g n, k, hp, hk, hnk⟩

/-- A multiple of `1`, written as a sum of ones, is its own `p`-th power. -/
theorem ones {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (k : ℕ) :
    (k : R) ^ p = k := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  | succ k ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]

/-- Step 2, the first half: `a ↦ a^p` as an isomorphism of a finite field. -/
theorem power_iso (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F] [CharP F p] :
    ∃ e : F ≃+* F, ∀ a, e a = a ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let f : F →+* F :=
    { toFun := fun a => a ^ p
      map_one' := one_pow p
      map_mul' := fun a b => mul_pow a b p
      map_zero' := zero_pow hp
      map_add' := fun a b => add_pow_char a b p }
  have inj : Function.Injective f := by
    intro a b (h : a ^ p = b ^ p)
    have h1 : (a - b) ^ p + b ^ p = a ^ p := by rw [← add_pow_char, sub_add_cancel]
    rw [h, add_eq_right] at h1
    exact sub_eq_zero.mp (pow_eq_zero_iff hp |>.mp h1)
  exact ⟨RingEquiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, fun _ => rfl⟩

/-- Step 2, the second half: the `p` multiples of `1` are the solutions of `a^p = a`. -/
theorem fixed (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    {a : F | a ^ p = a} = Set.range (fun k : ℕ => (k : F)) ∧
    {a : F | a ^ p = a}.ncard = p := by
  classical
  have hp : p.Prime := Fact.out
  let S : Finset F := (range p).image fun k : ℕ => (k : F)
  have cardS : S.card = p := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb h
    exact CharP.natCast_injOn_Iio F p (by simpa using ha) (by simpa using hb) h
  let P : F[X] := X ^ p - X
  have degP : P.natDegree = p := by
    exact natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.one_lt]) |>.trans (natDegree_X_pow p)
  have P0 : P ≠ 0 := fun h => by rw [h, natDegree_zero] at degP; exact hp.ne_zero degP.symm
  have memP (a : F) : a ∈ P.roots.toFinset ↔ a ^ p = a := by
    rw [Multiset.mem_toFinset, mem_roots P0]
    simp [P, sub_eq_zero]
  have sub : S ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp ha
    exact (memP _).mpr (ones p k)
  have le : P.roots.toFinset.card ≤ S.card := by
    rw [cardS]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans degP.le)
  have eq : S = P.roots.toFinset := eq_of_subset_of_card_le sub le
  have set : {a : F | a ^ p = a} = S := by
    ext a
    rw [Set.mem_ofPred_eq, ← memP, ← eq, mem_coe]
  refine ⟨Set.Subset.antisymm ?_ ?_, by rw [set, Set.ncard_coe_finset, cardS]⟩
  · rw [set]
    intro a ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp ha
    exact ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact ones p k

/-- `x.ring.cancel.fermat.solution`. (a) `k^p = k` in `ℤ/p`. (b) On a finite field of
characteristic `p` the map `a ↦ a^p` is an isomorphism of rings, and `a^p = a` holds exactly for the
multiples of `1`, of which there are `p`. (c) Two matrices over `ℤ/2` with `(A+B)² = 1` and
`A² + B² = 0`; the proof breaks at `AB + BA = 2AB`: here `AB + BA = 1` and `AB ≠ BA`. -/
theorem fermat (p : ℕ) [Fact p.Prime] :
    (∀ k : ZMod p, k ^ p = k) ∧
    (∀ (F : Type*) [Field F] [Finite F] [CharP F p],
      (∃ e : F ≃+* F, ∀ a, e a = a ^ p) ∧
      {a : F | a ^ p = a} = Set.range (fun k : ℕ => (k : F)) ∧
      {a : F | a ^ p = a}.ncard = p) ∧
    (let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
     let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 0]
     (A + B) ^ 2 = 1 ∧ A ^ 2 + B ^ 2 = 0 ∧ (A + B) ^ 2 ≠ A ^ 2 + B ^ 2 ∧
      A * B + B * A = 1 ∧ 2 * (A * B) = 0 ∧ A * B ≠ B * A) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 ∧
      (A * B = B * A → A * B + B * A = 2 * (A * B) ∧ (A + B) ^ 2 = A ^ 2 + B ^ 2)) := by
  have sq_add (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
      (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
    rw [sq, sq, sq, add_mul, mul_add, mul_add]
    abel
  have two (C : Matrix (Fin 2) (Fin 2) (ZMod 2)) : 2 * C = 0 := by
    rw [two_mul]
    ext i j
    exact CharTwo.add_self_eq_zero _
  refine ⟨fun k => ?_, fun F _ _ _ => ⟨power_iso p F, fixed p F⟩, ?_, fun A B => ⟨sq_add A B, ?_⟩⟩
  · rw [← ZMod.natCast_zmod_val k]
    exact ones p k.val
  · decide
  · intro h
    have h1 : A * B + B * A = 2 * (A * B) := by rw [← h, two_mul]
    refine ⟨h1, ?_⟩
    rw [sq_add, add_assoc (A ^ 2), h1, two, add_zero]

end Arche.Lessons.Next.N1Cancel.WrongFormula
