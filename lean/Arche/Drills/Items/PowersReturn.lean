import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.NormNum.Prime

/-! Certificates for the fixed drills of `dev.grp.cosets.fermat-euler.what-powers-do`.

`a ≡ b [ZMOD m]` is the congruence of integers modulo `m`, and `Nat.totient m` is Euler's `φ(m)`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.PowersReturn

/-- Euler's theorem for an integer base. -/
theorem euler {m : ℕ} {a : ℤ} (h : IsCoprime a m) : a ^ m.totient ≡ 1 [ZMOD m] := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_intCast_iff_isCoprime a m).mpr h.symm
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ← hu, ← Units.val_pow_eq_pow_val,
    ZMod.pow_totient, Units.val_one, Int.cast_one]

/-- If `a ^ t ≡ 1`, exponents that are congruent modulo `t` may be exchanged. -/
theorem exchange {m a : ℤ} {t : ℕ} (h : a ^ t ≡ 1 [ZMOD m]) {i j : ℕ} (hij : i ≡ j [MOD t]) :
    a ^ i ≡ a ^ j [ZMOD m] := by
  have red : ∀ n : ℕ, a ^ n ≡ a ^ (n % t) [ZMOD m] := fun n => by
    have := (h.pow (n / t)).mul_right (a ^ (n % t))
    rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at this
  have e : i % t = j % t := hij
  exact (red i).trans (e ▸ (red j).symm)

/-- A power of `a` with an exponent `k ≥ 1` is `1` modulo `m ≥ 1` if and only if `a` and `m` are
coprime. -/
theorem returns_iff {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ a ^ k ≡ 1 [ZMOD m]) ↔ IsCoprime a m := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨c, hc⟩ := h.dvd
    have : IsCoprime (a ^ k) (m : ℤ) := ⟨1, c, by linarith⟩
    exact (IsCoprime.pow_left_iff (by omega)).mp this
  · exact fun h => ⟨m.totient, Nat.totient_pos.mpr hm, euler h⟩

/-- `what-powers-do/which-come-back`: the powers of `3` and of `19` return to `1` modulo `20`, those
of `6` and of `15` do not. -/
theorem which_come_back :
    -- the key
    ((∃ k : ℕ, 1 ≤ k ∧ (3 : ℤ) ^ k ≡ 1 [ZMOD 20]) ∧
      (¬ ∃ k : ℕ, 1 ≤ k ∧ (6 : ℤ) ^ k ≡ 1 [ZMOD 20]) ∧
      (¬ ∃ k : ℕ, 1 ≤ k ∧ (15 : ℤ) ^ k ≡ 1 [ZMOD 20]) ∧
      ∃ k : ℕ, 1 ≤ k ∧ (19 : ℤ) ^ k ≡ 1 [ZMOD 20]) ∧
    -- the criterion, for every modulus `m ≥ 1`
    (∀ m : ℕ, 1 ≤ m → ∀ a : ℤ, (∃ k : ℕ, 1 ≤ k ∧ a ^ k ≡ 1 [ZMOD m]) ↔ IsCoprime a m) ∧
    -- the explanation and the notes
    ((3 : ℤ) ^ 4 = 81 ∧ (81 : ℤ) ≡ 1 [ZMOD 20]) ∧
    ((19 : ℤ) ≡ -1 [ZMOD 20] ∧ (19 : ℤ) ^ 2 ≡ (-1) ^ 2 [ZMOD 20] ∧ (-1 : ℤ) ^ 2 = 1) ∧
    (∀ k : ℕ, 1 ≤ k → (2 : ℤ) ∣ 6 ^ k ∧ (2 : ℤ) ∣ 6 ^ k % 20) ∧
    (∀ k : ℕ, 1 ≤ k → (5 : ℤ) ∣ 15 ^ k ∧ (5 : ℤ) ∣ 15 ^ k % 20) := by
  have six : ∀ k : ℕ, 1 ≤ k → (2 : ℤ) ∣ 6 ^ k ∧ (2 : ℤ) ∣ 6 ^ k % 20 := fun k hk => by
    have : (2 : ℤ) ∣ 6 ^ k := dvd_pow (by norm_num) (by omega)
    omega
  have fifteen : ∀ k : ℕ, 1 ≤ k → (5 : ℤ) ∣ 15 ^ k ∧ (5 : ℤ) ∣ 15 ^ k % 20 := fun k hk => by
    have : (5 : ℤ) ∣ 15 ^ k := dvd_pow (by norm_num) (by omega)
    omega
  refine ⟨⟨⟨4, by norm_num, by decide⟩, ?_, ?_, ⟨2, by norm_num, by decide⟩⟩,
    fun m hm a => returns_iff hm a, by decide, by decide, six, fifteen⟩
  · rintro ⟨k, hk, h⟩
    have := (six k hk).2
    rw [Int.ModEq] at h
    omega
  · rintro ⟨k, hk, h⟩
    have := (fifteen k hk).2
    rw [Int.ModEq] at h
    omega

/-- `what-powers-do/how-many-steps`: the least exponents are `3`, `2`, `4` and `6`. -/
theorem how_many_steps :
    -- the key
    (IsLeast {k : ℕ | 1 ≤ k ∧ (2 : ℤ) ^ k ≡ 1 [ZMOD 7]} 3 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ (10 : ℤ) ^ k ≡ 1 [ZMOD 11]} 2 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ (3 : ℤ) ^ k ≡ 1 [ZMOD 10]} 4 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ (2 : ℤ) ^ k ≡ 1 [ZMOD 9]} 6) ∧
    -- the remainders of the powers
    ([1, 2, 3].map (fun k => (2 : ℤ) ^ k % 7) = [2, 4, 1] ∧
      ((10 : ℤ) ≡ -1 [ZMOD 11] ∧ (-1 : ℤ) ^ 2 = 1) ∧
      [1, 2, 3, 4].map (fun k => (3 : ℤ) ^ k % 10) = [3, 9, 7, 1] ∧
      [1, 2, 3, 4, 5, 6].map (fun k => (2 : ℤ) ^ k % 9) = [2, 4, 8, 7, 5, 1]) ∧
    -- the numbers of remainders coprime to the modulus, and the divisibilities
    ((Nat.totient 7 = 6 ∧ Nat.totient 11 = 10 ∧ Nat.totient 10 = 4 ∧ Nat.totient 9 = 6) ∧
      3 ∣ 6 ∧ 2 ∣ 10 ∧ 4 ∣ 4 ∧ 6 ∣ 6) ∧
    -- the note of the pile: from the first `1` on everything repeats
    ((∀ m a : ℤ, ∀ k : ℕ, a ^ k ≡ 1 [ZMOD m] → ∀ n : ℕ, a ^ (k + n) ≡ a ^ n [ZMOD m]) ∧
      ∀ m : ℤ, m - 1 ≡ -1 [ZMOD m]) := by
  refine ⟨⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩, by decide,
    by decide, fun m a k h n => exchange h (by simp [Nat.ModEq]), fun m => ?_⟩
  · exact fun k ⟨h1, h⟩ => not_lt.mp fun hk =>
      (by decide : ∀ k < 3, 1 ≤ k → ¬ (2 : ℤ) ^ k ≡ 1 [ZMOD 7]) k hk h1 h
  · exact fun k ⟨h1, h⟩ => not_lt.mp fun hk =>
      (by decide : ∀ k < 2, 1 ≤ k → ¬ (10 : ℤ) ^ k ≡ 1 [ZMOD 11]) k hk h1 h
  · exact fun k ⟨h1, h⟩ => not_lt.mp fun hk =>
      (by decide : ∀ k < 4, 1 ≤ k → ¬ (3 : ℤ) ^ k ≡ 1 [ZMOD 10]) k hk h1 h
  · exact fun k ⟨h1, h⟩ => not_lt.mp fun hk =>
      (by decide : ∀ k < 6, 1 ≤ k → ¬ (2 : ℤ) ^ k ≡ 1 [ZMOD 9]) k hk h1 h
  · exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

/-- The integers from `1` to `m` that are coprime to `m`. -/
def coprimeUpTo (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).filter fun x => x.Coprime m

/-- Their number is `φ(m)`. -/
theorem card_coprimeUpTo (m : ℕ) : (coprimeUpTo m).card = m.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient m 1, coprimeUpTo]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.coprime_comm (m := x)]
  omega

/-- `what-powers-do/phi-values`: `42`, `100` and `24`. -/
theorem phi_values :
    -- the key
    ((coprimeUpTo 49).card = 42 ∧ (coprimeUpTo 101).card = 100 ∧ (coprimeUpTo 72).card = 24) ∧
    -- the explanation: what drops out
    ((Finset.Icc 1 49).filter (fun x => ¬ x.Coprime 49) = {7, 14, 21, 28, 35, 42, 49} ∧
      (Finset.Icc 1 49).filter (fun x => 7 ∣ x) = {7, 14, 21, 28, 35, 42, 49}) ∧
    (Nat.Prime 101 ∧ (Finset.Icc 1 101).filter (fun x => ¬ x.Coprime 101) = {101}) ∧
    (72 = 8 * 9 ∧ Nat.Coprime 8 9 ∧ (coprimeUpTo 72).card = (coprimeUpTo 8).card *
      (coprimeUpTo 9).card ∧ (coprimeUpTo 8).card = 4 ∧ (coprimeUpTo 9).card = 6) ∧
    -- the rule, for all coprime factors
    (∀ m n : ℕ, m.Coprime n →
      (coprimeUpTo (m * n)).card = (coprimeUpTo m).card * (coprimeUpTo n).card) := by
  refine ⟨by decide +kernel, by decide +kernel, ⟨by norm_num, by decide +kernel⟩,
    by decide +kernel, fun m n h => ?_⟩
  simp only [card_coprimeUpTo]
  exact Nat.totient_mul h

/-- `what-powers-do/last-digits`: the last digits of `2 ^ 2036` and `5 ^ 2026` are `6` and `5`, and
the last two digits of `3 ^ 2026` are `29`. Reducing the exponent `2036` modulo `10` would give the
wrong digit `4`. -/
theorem last_digits :
    -- the key
    (2 ^ 2036 % 10 = 6 ∧ 5 ^ 2026 % 10 = 5 ∧ 3 ^ 2026 % 100 = 29) ∧
    -- the powers of `2`
    ([1, 2, 3, 4].map (fun k => 2 ^ k % 10) = [2, 4, 8, 6] ∧
      (∀ k : ℕ, 1 ≤ k → 2 ^ (k + 4) % 10 = 2 ^ k % 10) ∧ 2036 = 509 * 4) ∧
    -- the exponent reduced modulo `10` gives the wrong digit
    (2036 = 203 * 10 + 6 ∧ 2 ^ 6 = 64 ∧ 64 % 10 = 4 ∧ ¬ 2 ^ 2036 ≡ 2 ^ 6 [MOD 10]) ∧
    -- the powers of `5`
    (∀ k : ℕ, 1 ≤ k → Odd (5 ^ k) ∧ 5 ∣ 5 ^ k ∧ 5 ^ k % 10 = 5) ∧
    -- the powers of `3`
    (Nat.Coprime 3 100 ∧ Nat.totient 100 = 40 ∧ 2026 = 50 * 40 + 26 ∧
      3 ^ 2026 ≡ 3 ^ 26 [MOD 100] ∧ 3 ^ 20 = (3 ^ 10) ^ 2 ∧ 3 ^ 10 = 59049 ∧
      59049 ^ 2 ≡ 49 ^ 2 [MOD 100] ∧ 49 ^ 2 = 2401 ∧ 2401 ≡ 1 [MOD 100] ∧
      3 ^ 26 ≡ 3 ^ 6 [MOD 100] ∧ 3 ^ 6 = 729) ∧
    -- the note of the pile: the base modulo `m`, and for a coprime base the exponent modulo `φ(m)`
    ((∀ m a b : ℤ, a ≡ b [ZMOD m] → ∀ k : ℕ, a ^ k ≡ b ^ k [ZMOD m]) ∧
      ∀ m : ℕ, ∀ a : ℤ, IsCoprime a m → ∀ i j : ℕ, i ≡ j [MOD m.totient] →
        a ^ i ≡ a ^ j [ZMOD m]) := by
  have two : ∀ k : ℕ, 1 ≤ k → 2 ^ (k + 4) % 10 = 2 ^ k % 10 := fun k hk => by
    have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    rw [pow_add]
    omega
  have five : ∀ k : ℕ, 1 ≤ k → Odd (5 ^ k) ∧ 5 ∣ 5 ^ k ∧ 5 ^ k % 10 = 5 := fun k hk => by
    have h1 : Odd (5 ^ k) := (by decide : Odd 5).pow
    have h2 : 5 ∣ 5 ^ k := dvd_pow_self 5 (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [Nat.odd_iff] at h1
    omega
  have steps : ∀ n q : ℕ, n = 4 + 4 * q → 2 ^ n % 10 = 6 := fun n q => by
    induction q generalizing n with
    | zero => rintro rfl; rfl
    | succ q ih =>
      intro h
      rw [show n = 4 + 4 * q + 4 by omega, two _ (by omega), ih _ rfl]
  have reduce : ∀ n q : ℕ, n = 20 * q + 26 → 3 ^ n ≡ 3 ^ 26 [MOD 100] := fun n q h => by
    have := ((by decide : 3 ^ 20 ≡ 1 [MOD 100]).pow q).mul_right (3 ^ 26)
    rwa [← pow_mul, ← pow_add, one_pow, one_mul, ← h] at this
  have three : 3 ^ 2026 ≡ 3 ^ 26 [MOD 100] := reduce 2026 100 (by norm_num)
  have small : 3 ^ 26 ≡ 3 ^ 6 [MOD 100] := by decide
  have key : 2 ^ 2036 % 10 = 6 := steps 2036 508 (by norm_num)
  refine ⟨⟨key, (five 2026 (by norm_num)).2.2, three.trans small⟩,
    ⟨by decide, two, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, fun h => by rw [Nat.ModEq, key] at h; omega⟩, five,
    ⟨by norm_num, by decide +kernel, by norm_num, three, by norm_num, by norm_num,
      by decide, by norm_num, by decide, small, by norm_num⟩,
    fun m a b h k => h.pow k, fun m a h i j hij => exchange (euler h) hij⟩

/-- Exponents that are congruent modulo `t` may be exchanged modulo `m`, for every base that is
coprime to `m`. -/
def Exchangeable (m t : ℕ) : Prop :=
  ∀ a : ℤ, IsCoprime a m → ∀ i j : ℕ, i ≡ j [MOD t] → a ^ i ≡ a ^ j [ZMOD m]

/-- It is enough that every coprime base has `a ^ t ≡ 1`. -/
theorem exchangeable_iff (m t : ℕ) :
    Exchangeable m t ↔ ∀ a : ℤ, IsCoprime a m → a ^ t ≡ 1 [ZMOD m] :=
  ⟨fun H a ha => by simpa using H a ha t 0 (by simp [Nat.ModEq]),
    fun H a ha _ _ hij => exchange (H a ha) hij⟩

/-- `what-powers-do/exponents-exchanged`: modulo `15` the sentence is true for `t = 8` and `t = 4`,
and false for `t = 15` and `t = 2`. -/
theorem exponents_exchanged :
    -- the key
    (¬ Exchangeable 15 15 ∧ Exchangeable 15 8 ∧ Exchangeable 15 4 ∧ ¬ Exchangeable 15 2) ∧
    -- the explanation and the notes
    (∀ t : ℕ, Exchangeable 15 t ↔ ∀ a : ℤ, IsCoprime a 15 → a ^ t ≡ 1 [ZMOD 15]) ∧
    Nat.totient 15 = 8 ∧
    (∀ a : ℤ, IsCoprime a 15 → a ^ 4 ≡ 1 [ZMOD 3] ∧ a ^ 4 ≡ 1 [ZMOD 5]) ∧
    (IsCoprime (2 : ℤ) 15 ∧ (2 : ℤ) ^ 15 = 32768 ∧ (32768 : ℤ) ≡ 8 [ZMOD 15] ∧
      ¬ (2 : ℤ) ^ 15 ≡ 1 [ZMOD 15] ∧ (2 : ℤ) ^ 2 = 4 ∧ ¬ (4 : ℤ) ≡ 1 [ZMOD 15]) := by
  have co : IsCoprime (2 : ℤ) 15 := ⟨-7, 1, by norm_num⟩
  have phi : Nat.totient 15 = 8 := by decide
  have four : ∀ a : ℤ, IsCoprime a 15 → a ^ 4 ≡ 1 [ZMOD 3] ∧ a ^ 4 ≡ 1 [ZMOD 5] := fun a h => by
    have h3 : IsCoprime a (3 : ℕ) := h.of_isCoprime_of_dvd_right ⟨5, by norm_num⟩
    have h5 : IsCoprime a (5 : ℕ) := h.of_isCoprime_of_dvd_right ⟨3, by norm_num⟩
    have e3 := (euler h3).pow 2
    have e5 := euler h5
    rw [show Nat.totient 3 = 2 by decide, ← pow_mul, one_pow] at e3
    rw [show Nat.totient 5 = 4 by decide] at e5
    exact ⟨e3, e5⟩
  refine ⟨⟨fun H => ?_, ?_, ?_, fun H => ?_⟩, exchangeable_iff 15, phi, four, co, by norm_num,
    by decide, by decide, by norm_num, by decide⟩
  · exact absurd ((exchangeable_iff 15 15).mp H 2 co) (by decide)
  · exact (exchangeable_iff 15 8).mpr fun a ha => phi ▸ euler ha
  · refine (exchangeable_iff 15 4).mpr fun a ha => ?_
    have := four a ha
    simp only [Int.ModEq] at *
    omega
  · exact absurd ((exchangeable_iff 15 2).mp H 2 co) (by decide)

/-- `what-powers-do/what-the-test-says`: for odd `n > 2` the first and the third sentence are always
true; the second and the fourth fail for `n = 341`. -/
theorem what_the_test_says :
    -- the key; for `n > 2`, composite is the same as not prime
    (∀ n : ℕ, 2 < n → Odd n → ¬ (2 : ℤ) ^ (n - 1) ≡ 1 [ZMOD n] →
      ∃ b c : ℕ, 1 < b ∧ 1 < c ∧ n = b * c) ∧
    (¬ ∀ n : ℕ, 2 < n → Odd n → (2 : ℤ) ^ (n - 1) ≡ 1 [ZMOD n] → n.Prime) ∧
    (∀ n : ℕ, 2 < n → Odd n → n.Prime → (2 : ℤ) ^ (n - 1) ≡ 1 [ZMOD n]) ∧
    (¬ ∀ n : ℕ, 2 < n → Odd n → (∃ b c : ℕ, 1 < b ∧ 1 < c ∧ n = b * c) →
      ¬ (2 : ℤ) ^ (n - 1) ≡ 1 [ZMOD n]) ∧
    -- the explanation and the notes
    (∀ n : ℕ, n.Prime → Odd n → ¬ n ∣ 2) ∧
    (341 = 11 * 31 ∧ ¬ Nat.Prime 341 ∧ (2 : ℤ) ^ 10 = 1024 ∧ (1024 : ℤ) ≡ 1 [ZMOD 341] ∧
      (2 : ℤ) ^ 340 ≡ 1 [ZMOD 341]) := by
  have nd : ∀ n : ℕ, n.Prime → Odd n → ¬ n ∣ 2 := fun n hp ho h => by
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h] at ho
    exact absurd ho (by decide)
  have fermat : ∀ n : ℕ, 2 < n → Odd n → n.Prime → (2 : ℤ) ^ (n - 1) ≡ 1 [ZMOD n] :=
    fun n _ ho hp => by
      have : IsCoprime (2 : ℤ) n :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr (nd n hp ho)).symm
      have := euler this
      rwa [Nat.totient_prime hp] at this
  have pass : (2 : ℤ) ^ 340 ≡ 1 [ZMOD 341] := by
    have := (show (2 : ℤ) ^ 10 ≡ 1 [ZMOD 341] by decide).pow 34
    rwa [← pow_mul, one_pow] at this
  have np : ¬ Nat.Prime 341 := by norm_num
  refine ⟨fun n hn ho h => ?_, fun H => np (H 341 (by norm_num) (by decide) pass), fermat,
    fun H => H 341 (by norm_num) (by decide) ⟨11, 31, by norm_num⟩ pass, nd, by norm_num, np,
    by norm_num, by decide, pass⟩
  have hp : ¬ n.Prime := fun hp => h (fermat n hn ho hp)
  obtain ⟨b, hb, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  obtain ⟨c, rfl⟩ := hb
  exact ⟨b, c, by omega, by nlinarith, rfl⟩

/-- `what-powers-do/factorials`: the remainders are `12`, `1` and `0`. -/
theorem factorials :
    -- the key
    (Nat.factorial 12 % 13 = 12 ∧ Nat.factorial 11 % 13 = 1 ∧ Nat.factorial 5 % 6 = 0) ∧
    -- the explanation: the theorem of Wilson
    (∀ p : ℕ, p.Prime → (Nat.factorial (p - 1) : ℤ) ≡ -1 [ZMOD p]) ∧
    (Nat.Prime 13 ∧ (-1 : ℤ) ≡ 12 [ZMOD 13] ∧ Nat.factorial 12 = 12 * Nat.factorial 11 ∧
      -(Nat.factorial 11 : ℤ) ≡ -1 [ZMOD 13]) ∧
    (¬ Nat.Prime 6 ∧ Nat.factorial 5 = 2 * 3 * (4 * 5) ∧ 6 ∣ Nat.factorial 5) := by
  refine ⟨by decide, fun p hp => ?_, ⟨by norm_num, by decide, by decide, by decide⟩, by norm_num,
    by decide, by decide⟩
  have := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

end Arche.Drills.Items.PowersReturn
