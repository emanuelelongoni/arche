import Mathlib
import Arche.Lessons.Next.N5Mutual.EulerForm

/-!
# Four primes decide for all, and why the modulus is `4a` and not `a`

The numbers `5`, `3` and `2` as squares modulo primes, each from Euler's form and one prime in each
pair of opposite classes, `nt.mutual.eg-four-primes`. Then the pair `7`, `13` for `a = 3`.
-/

namespace Arche.Lessons.Next.N5Mutual.Examples

/-- Two primes in equal or opposite classes modulo `4a` give the same answer for `a`. -/
lemma transfer {a p r : ℕ} (hp : p.Prime) (hr : r.Prime) (ha : 1 ≤ a) (hop : Odd p) (hor : Odd r)
    (hpa : ¬p ∣ a) (hra : ¬r ∣ a)
    (h : (r : ℤ) ≡ p [ZMOD 4 * a] ∨ (r : ℤ) ≡ -p [ZMOD 4 * a]) :
    IsSquare ((a : ℕ) : ZMod p) ↔ IsSquare ((a : ℕ) : ZMod r) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have e := EulerForm.eulerForm ha hop hor hpa hra h
  have x := legendreSym.eq_one_iff p (a := a) (by simpa [ZMod.natCast_eq_zero_iff] using hpa)
  have y := legendreSym.eq_one_iff r (a := a) (by simpa [ZMod.natCast_eq_zero_iff] using hra)
  rw [Int.cast_natCast] at x y
  rw [← x, ← y, e]

/-- A prime does not divide another one. -/
lemma not_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p ≠ r) : ¬p ∣ r :=
  fun d => h ((Nat.prime_dvd_prime_iff_eq hp hr).mp d)

/-- The number five. The primes `19`, `3`, `7`, `11` stand for `±1`, `±3`, `±7`, `±9` modulo `20`. -/
theorem five {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p ≠ 5) :
    (p % 20 = 1 ∨ p % 20 = 19 ∨ p % 20 = 3 ∨ p % 20 = 17 ∨ p % 20 = 7 ∨ p % 20 = 13 ∨
      p % 20 = 9 ∨ p % 20 = 11) ∧
    (IsSquare (5 : ZMod p) ↔ p % 20 = 1 ∨ p % 20 = 19 ∨ p % 20 = 9 ∨ p % 20 = 11) := by
  have o := Nat.odd_iff.mp ho
  have n5 : ¬5 ∣ p := not_dvd Nat.prime_five hp h5.symm
  have cls : p % 20 = 1 ∨ p % 20 = 19 ∨ p % 20 = 3 ∨ p % 20 = 17 ∨ p % 20 = 7 ∨ p % 20 = 13 ∨
      p % 20 = 9 ∨ p % 20 = 11 := by omega
  refine ⟨cls, ?_⟩
  have np : ¬p ∣ 5 := not_dvd hp Nat.prime_five h5
  have s19 : IsSquare ((5 : ℕ) : ZMod 19) := ⟨9, by decide⟩
  have s11 : IsSquare ((5 : ℕ) : ZMod 11) := ⟨4, by decide⟩
  have s3 : ¬IsSquare ((5 : ℕ) : ZMod 3) := by decide
  have s7 : ¬IsSquare ((5 : ℕ) : ZMod 7) := by decide
  have t (r : ℕ) (hr : r.Prime) (hor : Odd r) (hra : ¬r ∣ 5)
      (h : (r : ℤ) ≡ p [ZMOD 4 * (5 : ℕ)] ∨ (r : ℤ) ≡ -p [ZMOD 4 * (5 : ℕ)]) :=
    transfer hp hr (by norm_num) ho hor np hra h
  have cast : IsSquare (5 : ZMod p) ↔ IsSquare ((5 : ℕ) : ZMod p) := by norm_num
  rw [cast]
  have g : (p % 20 = 1 ∨ p % 20 = 19) ∨ (p % 20 = 3 ∨ p % 20 = 17) ∨
      (p % 20 = 7 ∨ p % 20 = 13) ∨ (p % 20 = 9 ∨ p % 20 = 11) := by omega
  rcases g with g | g | g | g
  · rw [t 19 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_true s19 (by omega)
  · rw [t 3 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_false s3 (by omega)
  · rw [t 7 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_false s7 (by omega)
  · rw [t 11 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_true s11 (by omega)

/-- Five is a square exactly modulo the odd primes that end in `1` or `9`. -/
theorem five_digit {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p ≠ 5) :
    IsSquare (5 : ZMod p) ↔ p % 10 = 1 ∨ p % 10 = 9 := by
  rw [(five hp ho h5).2]
  omega

/-- The number three. The primes `11` and `5` stand for `±1` and `±5` modulo `12`. -/
theorem three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    (p % 12 = 1 ∨ p % 12 = 11 ∨ p % 12 = 5 ∨ p % 12 = 7) ∧
    (IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have o := Nat.odd_iff.mp ho
  have n3 : ¬3 ∣ p := not_dvd Nat.prime_three hp (by omega)
  refine ⟨by omega, ?_⟩
  have np : ¬p ∣ 3 := not_dvd hp Nat.prime_three (by omega)
  have s11 : IsSquare ((3 : ℕ) : ZMod 11) := ⟨5, by decide⟩
  have s5 : ¬IsSquare ((3 : ℕ) : ZMod 5) := by decide
  have t (r : ℕ) (hr : r.Prime) (hor : Odd r) (hra : ¬r ∣ 3)
      (h : (r : ℤ) ≡ p [ZMOD 4 * (3 : ℕ)] ∨ (r : ℤ) ≡ -p [ZMOD 4 * (3 : ℕ)]) :=
    transfer hp hr (by norm_num) ho hor np hra h
  have cast : IsSquare (3 : ZMod p) ↔ IsSquare ((3 : ℕ) : ZMod p) := by norm_num
  rw [cast]
  have g : (p % 12 = 1 ∨ p % 12 = 11) ∨ (p % 12 = 5 ∨ p % 12 = 7) := by omega
  rcases g with g | g
  · rw [t 11 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_true s11 (by omega)
  · rw [t 5 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_false s5 (by omega)

/-- The number two. The primes `7` and `3` stand for `±1` and `±3` modulo `8`. -/
theorem two {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have o := Nat.odd_iff.mp ho
  have np : ¬p ∣ 2 := not_dvd hp Nat.prime_two (by rintro rfl; omega)
  have s7 : IsSquare ((2 : ℕ) : ZMod 7) := ⟨3, by decide⟩
  have s3 : ¬IsSquare ((2 : ℕ) : ZMod 3) := by decide
  have t (r : ℕ) (hr : r.Prime) (hor : Odd r) (hra : ¬r ∣ 2)
      (h : (r : ℤ) ≡ p [ZMOD 4 * (2 : ℕ)] ∨ (r : ℤ) ≡ -p [ZMOD 4 * (2 : ℕ)]) :=
    transfer hp hr (by norm_num) ho hor np hra h
  have cast : IsSquare (2 : ZMod p) ↔ IsSquare ((2 : ℕ) : ZMod p) := by norm_num
  rw [cast]
  have g : (p % 8 = 1 ∨ p % 8 = 7) ∨ (p % 8 = 3 ∨ p % 8 = 5) := by omega
  rcases g with g | g
  · rw [t 7 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_true s7 g
  · rw [t 3 (by norm_num) (by decide) (by norm_num) (by simp only [Int.ModEq]; omega)]
    exact iff_of_false s3 (by omega)

/-- `nt.mutual.eg-four-primes`: the three criteria, with the classes that occur and the numbers
that the example names. -/
theorem fourPrimes :
    (∀ p : ℕ, p.Prime → Odd p → p ≠ 5 →
      (p % 20 = 1 ∨ p % 20 = 19 ∨ p % 20 = 3 ∨ p % 20 = 17 ∨ p % 20 = 7 ∨ p % 20 = 13 ∨
        p % 20 = 9 ∨ p % 20 = 11) ∧
      (IsSquare (5 : ZMod p) ↔ p % 20 = 1 ∨ p % 20 = 19 ∨ p % 20 = 9 ∨ p % 20 = 11) ∧
      (IsSquare (5 : ZMod p) ↔ p % 10 = 1 ∨ p % 10 = 9)) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (p % 12 = 1 ∨ p % 12 = 11 ∨ p % 12 = 5 ∨ p % 12 = 7) ∧
      (IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11)) ∧
    (∀ p : ℕ, p.Prime → Odd p → (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7)) ∧
    (9 ^ 2 = 4 * 19 + 5 ∧ 4 ^ 2 = 11 + 5 ∧ 5 ^ 2 = 2 * 11 + 3 ∧ 3 ^ 2 = 7 + 2) ∧
    ((5 : ZMod 3) = 2 ∧ (∀ x : ZMod 3, x ≠ 0 ∧ IsSquare x ↔ x = 1) ∧
      (∀ x : ZMod 7, x ≠ 0 ∧ IsSquare x ↔ x = 1 ∨ x = 2 ∨ x = 4) ∧
      (∀ x : ZMod 5, x ≠ 0 ∧ IsSquare x ↔ x = 1 ∨ x = 4)) :=
  ⟨fun _ hp ho h => ⟨(five hp ho h).1, (five hp ho h).2, five_digit hp ho h⟩,
    fun _ hp h => three hp h, fun _ hp ho => two hp ho, by norm_num,
    by decide, by decide, by decide, by decide⟩

/-- `nt.mutual.false-smaller-modulus.witness`: the claim with the modulus `a` fails for `a = 3`,
`p = 7`, `q = 13`. These two are neither equal nor opposite modulo `12`. For `a = 5` it holds. -/
theorem smallerModulus :
    (¬∀ a p q : ℕ, 1 ≤ a → p.Prime → q.Prime → Odd p → Odd q → ¬p ∣ a → ¬q ∣ a →
      p ≡ q [MOD a] → (IsSquare (a : ZMod p) ↔ IsSquare (a : ZMod q))) ∧
    (7 % 3 = 1 ∧ 13 % 3 = 1) ∧
    ((∀ x : ZMod 7, x ≠ 0 ∧ IsSquare x ↔ x = 1 ∨ x = 2 ∨ x = 4) ∧ ¬IsSquare (3 : ZMod 7) ∧
      (4 : ZMod 13) ^ 2 = 3 ∧ IsSquare (3 : ZMod 13)) ∧
    (7 % 12 = 7 ∧ 13 % 12 = 1 ∧ ¬(13 : ℤ) ≡ 7 [ZMOD 4 * 3] ∧ ¬(13 : ℤ) ≡ -7 [ZMOD 4 * 3]) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → ¬p ∣ 5 → ¬q ∣ 5 → p ≡ q [MOD 5] →
      (IsSquare (5 : ZMod p) ↔ IsSquare (5 : ZMod q))) := by
  have n7 : ¬IsSquare (3 : ZMod 7) := by decide
  have s13 : IsSquare (3 : ZMod 13) := ⟨4, by decide⟩
  refine ⟨fun h => ?_, by decide, ⟨by decide, n7, by decide, s13⟩, by decide, ?_⟩
  · have := h 3 7 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      (by norm_num) (by norm_num) (by decide)
    exact n7 (this.mpr s13)
  · intro p q hp hq op oq np nq h
    rw [five_digit hp op (fun e => np (e ▸ dvd_rfl)), five_digit hq oq (fun e => nq (e ▸ dvd_rfl))]
    rw [Nat.odd_iff] at op oq
    rw [Nat.ModEq] at h
    omega

end Arche.Lessons.Next.N5Mutual.Examples
