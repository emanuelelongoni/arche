import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# The second generator of the ideal `(2, 1 + √-5)`
-/

namespace Arche.Lessons.Next.N1Near.CompletePair

/-- The ring `ℤ[√-5]`. -/
abbrev R := ℤ√(-5)

/-- The number `u + v√-5`. -/
abbrev num (u v : ℤ) : R := ⟨u, v⟩

/-- The ideal `(2, 1 + √-5)`. -/
def I : Ideal R := Ideal.span {2, num 1 1}

theorem ext_num {z w : R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := Zsqrtd.ext h1 h2

/-! ## Part (a) -/

/-- Step 1. The elements of `I` are the numbers `u + v√-5` with `u ≡ v` modulo `2`. -/
theorem mem_I (z : R) : z ∈ I ↔ z.re ≡ z.im [ZMOD 2] := by
  rw [I, Ideal.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    -- `(u + v√-5)(1 + √-5) = (u - 5v) + (u + v)√-5`
    have h1 : (y * num 1 1).re = y.re - 5 * y.im := by simp [sub_eq_add_neg]
    have h2 : (y * num 1 1).im = y.re + y.im := by simp
    have h3 : (x * 2).re = 2 * x.re := by simp [mul_comm]
    have h4 : (x * 2).im = 2 * x.im := by simp [mul_comm]
    rw [Zsqrtd.re_add, Zsqrtd.im_add, h1, h2, h3, h4]
    exact Int.modEq_iff_dvd.mpr ⟨x.im - x.re + 3 * y.im, by ring⟩
  · intro h
    -- `u + v√-5 = (u - v) + v(1 + √-5)`
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨num m 0, num z.im 0, ext_num ?_ ?_⟩
    · simp; linarith
    · simp

/-- An ideal inside `I` that contains `2` and `1 + √-5` is `I`. -/
theorem eq_I {x y : R} (hx : x ∈ I) (hy : y ∈ I) (h2 : 2 ∈ Ideal.span {x, y})
    (h1 : num 1 1 ∈ Ideal.span {x, y}) : I = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [I, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h2, h1⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hx, hy⟩

theorem int_mem {n : ℤ} (h : Even n) : (n : R) ∈ I := by
  rw [mem_I]
  obtain ⟨m, rfl⟩ := h
  exact Int.modEq_iff_dvd.mpr ⟨-m, by simp; ring⟩

/-- Step 1. `I = (1000, 1 + √-5)`. -/
theorem thousand : I = Ideal.span {1000, num 1 1} := by
  have h0 : (1000 : R) ∈ Ideal.span {1000, num 1 1} := Ideal.subset_span (by simp)
  have h1 : num 1 1 ∈ Ideal.span {(1000 : R), num 1 1} := Ideal.subset_span (by simp)
  have h6 : (6 : R) ∈ Ideal.span {1000, num 1 1} := by
    have : (6 : R) = num 1 (-1) * num 1 1 := by decide
    exact this ▸ Ideal.mul_mem_left _ _ h1
  have h4 : (4 : R) ∈ Ideal.span {1000, num 1 1} := by
    have : (4 : R) = 1000 - 166 * 6 := by norm_num
    exact this ▸ sub_mem h0 (Ideal.mul_mem_left _ _ h6)
  have h2 : (2 : R) ∈ Ideal.span {1000, num 1 1} := by
    have : (2 : R) = 6 - 4 := by norm_num
    exact this ▸ sub_mem h6 h4
  exact eq_I (by exact_mod_cast int_mem (n := 1000) (by decide))
    ((mem_I _).mpr (Int.ModEq.refl 1)) h2 h1

/-! ## Part (b) -/

/-- `I` has no single generator: its norm would divide `4` and `6`, and `u² + 5v² = 2` has no
solution, while a unit is not in `I`. -/
theorem not_principal (g : R) : I ≠ Ideal.span {g} := by
  intro h
  have h2 : g ∣ 2 := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp))
  have h1 : g ∣ num 1 1 := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span (by simp))
  have hn (z : R) : z.norm = z.re * z.re + 5 * (z.im * z.im) := by rw [Zsqrtd.norm]; ring
  have n2 : g.norm ∣ 4 := by
    obtain ⟨k, hk⟩ := h2
    exact ⟨k.norm, by rw [← Zsqrtd.norm_mul, ← hk]; rfl⟩
  have n1 : g.norm ∣ 6 := by
    obtain ⟨k, hk⟩ := h1
    exact ⟨k.norm, by rw [← Zsqrtd.norm_mul, ← hk]; rfl⟩
  have n0 : g.norm ∣ 2 := by simpa using dvd_sub n1 n2
  have hle := Int.le_of_dvd (by norm_num) n0
  have hg : num g.re g.im ∈ I := h ▸ Ideal.mem_span_singleton_self g
  have hpar := (mem_I _).mp hg
  rw [hn] at hle n0
  have him : g.im = 0 := by
    by_contra h0
    have := mul_self_pos.mpr h0
    linarith [mul_self_nonneg g.re]
  have hre : g.re = 0 := by
    rw [him] at hle hpar
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hpar.symm
    simp only [sub_zero] at hm
    have : m * m ≤ 0 := by
      rw [hm] at hle
      have : 4 * (m * m) ≤ 2 := by linarith
      omega
    have : m = 0 := mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg m))
    simp [hm, this]
  rw [him, hre] at n0
  norm_num at n0

/-- Step 2. `(6, 1 + √-5) = (1 + √-5)`, as `6 = (1 - √-5)(1 + √-5)`. -/
theorem six_one : Ideal.span {6, num 1 1} = Ideal.span {num 1 1} :=
  Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨num 1 (-1), by decide⟩

/-- Step 2. `I = (6, 3 + √-5)`. -/
theorem six_three : I = Ideal.span {6, num 3 1} := by
  have h6 : (6 : R) ∈ Ideal.span {6, num 3 1} := Ideal.subset_span (by simp)
  have hb : num 3 1 ∈ Ideal.span {6, num 3 1} := Ideal.subset_span (by simp)
  have h14 : (14 : R) ∈ Ideal.span {6, num 3 1} := by
    have : (14 : R) = num 3 (-1) * num 3 1 := by decide
    exact this ▸ Ideal.mul_mem_left _ _ hb
  have h2 : (2 : R) ∈ Ideal.span {6, num 3 1} := by
    have : (2 : R) = 14 - 2 * 6 := by norm_num
    exact this ▸ sub_mem h14 (Ideal.mul_mem_left _ _ h6)
  have h1 : num 1 1 ∈ Ideal.span {6, num 3 1} := by
    have : num 1 1 = num 3 1 - 2 := by decide
    exact this ▸ sub_mem hb h2
  exact eq_I (by exact_mod_cast int_mem (n := 6) (by decide)) ((mem_I _).mpr (by decide)) h2 h1

/-! ## Part (c) -/

/-- Step 3. The Chinese remainder theorem gives an odd `k` that is `1` modulo `5` and `0` modulo
every other odd prime divisor of `n`. -/
theorem exists_k {n : ℤ} (hn : n ≠ 0) : ∃ k : ℤ, Odd k ∧ k ≡ 1 [ZMOD 5] ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → (p : ℤ) ∣ n → (p : ℤ) ∣ k := by
  set s := (n.natAbs.primeFactors.erase 2).erase 5 with hs
  have hcop : Nat.Coprime 10 (∏ p ∈ s, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    simp only [hs, Finset.mem_erase, Nat.mem_primeFactors] at hp
    have h2 := (Nat.coprime_primes Nat.prime_two hp.2.2.1).mpr (Ne.symm hp.2.1)
    have h5 := (Nat.coprime_primes Nat.prime_five hp.2.2.1).mpr (Ne.symm hp.1)
    exact Nat.Coprime.mul_left h2 h5
  obtain ⟨k, hk1, hk0⟩ := Nat.chineseRemainder hcop 1 0
  have h10 : k % 10 = 1 := hk1
  refine ⟨k, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.odd_iff.mpr (by omega)
  · change (k : ℤ) % 5 = 1 % 5
    omega
  · intro p hp h2 h5 hpn
    refine Int.natCast_dvd_natCast.mpr ((Finset.dvd_prod_of_mem _ ?_).trans
      ((Nat.modEq_zero_iff_dvd).mp hk0))
    simp only [hs, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨h5, h2, hp, Int.natCast_dvd.mp hpn, Int.natAbs_ne_zero.mpr hn⟩

/-- Step 3. `2` divides `k² + 5` exactly once and no odd prime divisor of `n` divides it, so the
greatest common divisor of `n` and `k² + 5` is `2`. -/
theorem gcd_two {n k : ℤ} (hn : Even n) (hk : Odd k) (h5 : k ≡ 1 [ZMOD 5])
    (hp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → (p : ℤ) ∣ n → (p : ℤ) ∣ k) :
    Int.gcd n (k ^ 2 + 5) = 2 := by
  -- `k² + 5 ≡ 6` modulo `8`
  have h8 : (k ^ 2 + 5) % 8 = 6 := by
    obtain ⟨m, rfl⟩ := hk
    obtain ⟨l, hl⟩ := Int.even_mul_succ_self m
    have : (2 * m + 1) ^ 2 + 5 = 8 * l + 6 := by linear_combination 4 * hl
    omega
  -- no odd prime divides both
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ n → ¬ (p : ℤ) ∣ k ^ 2 + 5 := by
    intro p hpp h2 hpn hpk
    by_cases h : p = 5
    · subst h
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h5.symm
      have h1 : ((5 : ℕ) : ℤ) ∣ 1 := by
        have : (1 : ℤ) = (k ^ 2 + 5) - 5 * (5 * m ^ 2 + 2 * m + 1) := by
          have : k = 1 + 5 * m := by linarith
          rw [this]; ring
        rw [this]
        exact dvd_sub hpk (Dvd.intro _ rfl)
      norm_num at h1
    · have h1 : (p : ℤ) ∣ 5 :=
        (dvd_add_right (dvd_pow (hp p hpp h2 h hpn) two_ne_zero)).mp hpk
      exact h ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_five).mp (by exact_mod_cast h1))
  obtain ⟨n', rfl⟩ := hn.two_dvd
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ k ^ 2 + 5 := by omega
  have hcop : Int.gcd n' q = 1 := by
    refine Nat.coprime_of_dvd fun p hpp h1 h2 => ?_
    have h1 := Int.natCast_dvd.mpr h1
    have h2 := Int.natCast_dvd.mpr h2
    by_cases h : p = 2
    · subst h
      push_cast at h2
      omega
    · exact hodd p hpp h (h1.mul_left 2) (hq ▸ h2.mul_left 2)
  rw [hq, Int.gcd_mul_left, hcop]
  rfl

/-- Step 3. `I = (n, k + √-5)`. -/
theorem pair {n k : ℤ} (hn : Even n) (hk : Odd k) (hg : Int.gcd n (k ^ 2 + 5) = 2) :
    I = Ideal.span {(n : R), num k 1} := by
  have h0 : (n : R) ∈ Ideal.span {(n : R), num k 1} := Ideal.subset_span (by simp)
  have hb : num k 1 ∈ Ideal.span {(n : R), num k 1} := Ideal.subset_span (by simp)
  have hN : ((k ^ 2 + 5 : ℤ) : R) ∈ Ideal.span {(n : R), num k 1} := by
    have : ((k ^ 2 + 5 : ℤ) : R) = num k (-1) * num k 1 :=
      ext_num (by rw [Zsqrtd.re_intCast]; simp; ring) (by rw [Zsqrtd.im_intCast]; simp)
    exact this ▸ Ideal.mul_mem_left _ _ hb
  have h2 : (2 : R) ∈ Ideal.span {(n : R), num k 1} := by
    have h := Int.gcd_eq_gcd_ab n (k ^ 2 + 5)
    rw [hg] at h
    have h' : (2 : R) = Int.gcdA n (k ^ 2 + 5) * n + Int.gcdB n (k ^ 2 + 5) * (k ^ 2 + 5 : ℤ) := by
      have := congrArg (Int.cast : ℤ → R) h
      push_cast at this ⊢
      rw [this]; ring
    exact h' ▸ add_mem (Ideal.mul_mem_left _ _ h0) (Ideal.mul_mem_left _ _ hN)
  have h1 : num 1 1 ∈ Ideal.span {(n : R), num k 1} := by
    obtain ⟨m, rfl⟩ := hk
    have : num 1 1 = num (2 * m + 1) 1 - (m : R) * 2 := ext_num (by simp; ring) (by simp)
    exact this ▸ sub_mem hb (Ideal.mul_mem_left _ _ h2)
  refine eq_I (int_mem hn) ((mem_I _).mpr ?_) h2 h1
  exact Int.odd_iff.mp hk

/-- Certifies `x.ring.near.complete-the-pair.solution`. The ideal `I = (2, 1 + √-5)` has no single
generator. (a) It consists of the `u + v√-5` with `u ≡ v` modulo `2`, and `I = (1000, 1 + √-5)`.
(b) `(6, 1 + √-5) = (1 + √-5) ≠ I`, and `I = (6, 3 + √-5)`. (c) For even `n ≠ 0` there is an odd `k`
that is `1` modulo `5` and `0` modulo every other odd prime divisor of `n`, and every such `k`
satisfies `I = (n, k + √-5)`. -/
theorem solution :
    (∀ g, I ≠ Ideal.span {g}) ∧
    ((∀ u v : ℤ, num u v ∈ I ↔ u ≡ v [ZMOD 2]) ∧ I = Ideal.span {1000, num 1 1}) ∧
    (Ideal.span {6, num 1 1} = Ideal.span {num 1 1} ∧ Ideal.span {6, num 1 1} ≠ I ∧
      I = Ideal.span {6, num 3 1}) ∧
    ∀ n : ℤ, n ≠ 0 → Even n →
      (∃ k : ℤ, Odd k ∧ k ≡ 1 [ZMOD 5] ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → (p : ℤ) ∣ n → (p : ℤ) ∣ k) ∧
      ∀ k : ℤ, Odd k → k ≡ 1 [ZMOD 5] →
        (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → (p : ℤ) ∣ n → (p : ℤ) ∣ k) →
        Int.gcd n (k ^ 2 + 5) = 2 ∧ I = Ideal.span {(n : R), num k 1} := by
  refine ⟨not_principal, ⟨fun u v => mem_I _, thousand⟩,
    ⟨six_one, fun h => not_principal _ (h.symm.trans six_one), six_three⟩, ?_⟩
  intro n h0 hn
  refine ⟨exists_k h0, fun k hk h5 hp => ?_⟩
  have hg := gcd_two hn hk h5 hp
  exact ⟨hg, pair hn hk hg⟩

end Arche.Lessons.Next.N1Near.CompletePair
