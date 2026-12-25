import Arche.Lessons.Next.N1Gaussian.Arctangents

set_option autoImplicit false

namespace Arche.Drills.Items.NeverAgain

/-!
Certificates for the drills of
`library/drills/dev.ring.gauss.directions.never-again.yaml`.

`G` is the ring of the Gaussian integers, and `⟨a, b⟩` is `a + bi`. From the certificate of
`ring.gauss.directions` come `SameDir z w` (one number is a positive real number times the other),
`P1` (the prime numbers that are `1` modulo `4`), `NormChoice π` (`π p` is a Gaussian integer of norm
`p` for each such prime) and `product π e n`, the number `(1 + i)^e ∏ π_p^{n_p}`.
-/

open Arche.Gauss Complex Arche.Lessons.Next.N1Gaussian.Directions
open Arche.Lessons.Next.N1Gaussian.Arctangents (product_zpow)
open Arche.Lessons.First.W8Whole.GaussianTable (not_associated)

/-! ### Remainders instead of decimals -/

/-- Modulo `a² + b²` multiplication by `z = a + bi` multiplies the powers of `z` by `2a`. -/
theorem remainder (a b : ℤ) (n : ℕ) :
    (a ^ 2 + b ^ 2) ∣ ((⟨a, b⟩ : G) ^ (n + 1)).re - (2 * a) ^ n * a ∧
      (a ^ 2 + b ^ 2) ∣ ((⟨a, b⟩ : G) ^ (n + 1)).im - (2 * a) ^ n * b := by
  have sq : ∀ m : ℕ, (⟨a, b⟩ : G) ^ (m + 2) =
      ((2 * a : ℤ) : G) * ⟨a, b⟩ ^ (m + 1) - ((a ^ 2 + b ^ 2 : ℤ) : G) * ⟨a, b⟩ ^ m := fun m => by
    have : (⟨a, b⟩ : G) ^ 2 = ((2 * a : ℤ) : G) * ⟨a, b⟩ - ((a ^ 2 + b ^ 2 : ℤ) : G) := by
      rw [pow_two]; ext <;> simp [pow_two] <;> ring
    linear_combination (⟨a, b⟩ : G) ^ m * this
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    rw [show n + 1 + 1 = n + 2 from rfl, sq n]
    refine ⟨⟨2 * a * x - ((⟨a, b⟩ : G) ^ n).re, ?_⟩, ⟨2 * a * y - ((⟨a, b⟩ : G) ^ n).im, ?_⟩⟩
    · rw [Zsqrtd.re_sub, Zsqrtd.re_smul, Zsqrtd.re_smul]
      linear_combination 2 * a * hx
    · rw [Zsqrtd.im_sub, Zsqrtd.im_smul, Zsqrtd.im_smul]
      linear_combination 2 * a * hy

/-- Drill `dev.ring.gauss.directions.never-again/last-remainders`. First the three remainders. Then
the explanation: modulo `5` the odd powers of `2 + i` are `2 + i` and the even ones (from the second
on) `3 + 4i`; the imaginary part of `(3 + 2i)^n` is `2 · 6^(n-1)` modulo `13`, and never `0`. Last the
note, for every `z = a + bi`: `z² = 2a z - (a² + b²)`, and modulo `a² + b²` the power `z^(n+1)` is
`(2a)^n z`. -/
theorem last_remainders :
    (((⟨2, 1⟩ : G) ^ 1000).im % 5 = 4 ∧ ((⟨3, 2⟩ : G) ^ 2).im % 13 = 12 ∧
      ((⟨3, 2⟩ : G) ^ 3).im % 13 = 7) ∧
    (∀ k : ℕ, (((⟨2, 1⟩ : G) ^ (2 * k + 1)).re % 5 = 2 ∧ ((⟨2, 1⟩ : G) ^ (2 * k + 1)).im % 5 = 1) ∧
      (((⟨2, 1⟩ : G) ^ (2 * k + 2)).re % 5 = 3 ∧ ((⟨2, 1⟩ : G) ^ (2 * k + 2)).im % 5 = 4)) ∧
    (∀ n : ℕ, 1 ≤ n → ((⟨3, 2⟩ : G) ^ n).im ≡ 2 * 6 ^ (n - 1) [ZMOD 13] ∧
      ((⟨3, 2⟩ : G) ^ n).im % 13 ≠ 0) ∧
    (∀ a b : ℤ, (⟨a, b⟩ : G) ^ 2 = 2 * a * ⟨a, b⟩ - (a ^ 2 + b ^ 2)) ∧
    (∀ (a b : ℤ) (n : ℕ), (a ^ 2 + b ^ 2) ∣ ((⟨a, b⟩ : G) ^ (n + 1)).re - (2 * a) ^ n * a ∧
      (a ^ 2 + b ^ 2) ∣ ((⟨a, b⟩ : G) ^ (n + 1)).im - (2 * a) ^ n * b) := by
  have five : ∀ k : ℕ,
      (((⟨2, 1⟩ : G) ^ (2 * k + 1)).re % 5 = 2 ∧ ((⟨2, 1⟩ : G) ^ (2 * k + 1)).im % 5 = 1) ∧
      (((⟨2, 1⟩ : G) ^ (2 * k + 2)).re % 5 = 3 ∧ ((⟨2, 1⟩ : G) ^ (2 * k + 2)).im % 5 = 4) := by
    intro k
    have a := remainder 2 1 (2 * k)
    have b := remainder 2 1 (2 * k + 1)
    have p : (4 : ℤ) ^ (2 * k) % 5 = 1 := by
      have := (show (4 ^ 2 : ℤ) ≡ 1 [ZMOD 5] by decide).pow k
      rwa [one_pow, ← pow_mul] at this
    have q : (4 : ℤ) ^ (2 * k + 1) = 4 ^ (2 * k) * 4 := pow_succ _ _
    rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at b
    norm_num at a b
    omega
  refine ⟨⟨(five 499).2.2, by decide, by decide⟩, five, fun n hn => ?_, fun a b => ?_, remainder⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := (remainder 3 2 m).2
    norm_num at h
    have e : ((⟨3, 2⟩ : G) ^ (m + 1)).im ≡ 2 * 6 ^ m [ZMOD 13] :=
      (Int.modEq_iff_dvd.2 (by rwa [mul_comm] at h)).symm
    refine ⟨e, fun z => ?_⟩
    have d : (13 : ℤ) ∣ 2 * 6 ^ m := Int.dvd_of_emod_eq_zero (Eq.trans e.symm z)
    have p13 : Prime (13 : ℤ) := by norm_num
    rcases p13.dvd_or_dvd d with d | d
    · norm_num at d
    · have := p13.dvd_of_dvd_pow d
      norm_num at this
  · rw [pow_two]; ext <;> simp [pow_two] <;> ring

/-- Drill `dev.ring.gauss.directions.never-again/a-prime-on-the-diagonal`. Lines one, two and three
follow, for every `n ≥ 1`. Line four is false: `1 - i = -i (1 + i)`, so the two are different and
associated. Line five would follow from line four, for any two Gaussian primes. And
`(1 + i)^4 = -4`. Then the explanation: if a prime number `p` is a Gaussian prime times its mirror
image, these two are associated exactly for `p = 2`; and `2 + i` is a prime not associated to `2 - i`,
and no power of it is real. -/
theorem a_prime_on_the_diagonal :
    (∀ n : ℕ, 1 ≤ n →
      (((⟨1, 1⟩ : G) ^ n).im = 0 → (⟨1, 1⟩ : G) ^ n = star (⟨1, 1⟩ ^ n)) ∧
      ((⟨1, 1⟩ : G) ^ n = star (⟨1, 1⟩ ^ n) → (⟨1, 1⟩ : G) ^ n = ⟨1, -1⟩ ^ n) ∧
      ((⟨1, 1⟩ : G) ^ n = ⟨1, -1⟩ ^ n → (⟨1, 1⟩ : G) ∣ ⟨1, -1⟩ ^ n ∧ (⟨1, 1⟩ : G) ∣ ⟨1, -1⟩)) ∧
    (Prime (⟨1, 1⟩ : G) ∧ Prime (⟨1, -1⟩ : G) ∧ (⟨1, 1⟩ : G) ≠ ⟨1, -1⟩ ∧
      (⟨1, -1⟩ : G) = -⟨0, 1⟩ * ⟨1, 1⟩ ∧ Associated (⟨1, 1⟩ : G) ⟨1, -1⟩) ∧
    (∀ ρ σ : G, Prime ρ → Prime σ → ¬ Associated ρ σ → ¬ ρ ∣ σ) ∧
    (⟨1, 1⟩ : G) ^ 4 = -4 ∧
    (∀ (p : ℕ) (ρ : G), p.Prime → Prime ρ → (p : G) = ρ * star ρ →
      (Associated ρ (star ρ) ↔ p = 2)) ∧
    (Prime (⟨2, 1⟩ : G) ∧ ¬ Associated (⟨2, 1⟩ : G) ⟨2, -1⟩ ∧
      ∀ n : ℕ, 1 ≤ n → ((⟨2, 1⟩ : G) ^ n).im ≠ 0) := by
  have real : ∀ z : G, z.im = 0 → z = star z := fun z h => by ext <;> simp [h]
  have unit' : IsUnit (-⟨0, 1⟩ : G) := unit.mp (by decide)
  have e : (⟨1, -1⟩ : G) = -⟨0, 1⟩ * ⟨1, 1⟩ := by decide
  have as : Associated (⟨1, 1⟩ : G) ⟨1, -1⟩ := by
    rw [e]; exact (associated_unit_mul_left _ _ unit').symm
  have pr : Prime (⟨1, 1⟩ : G) := normPrime (by norm_num [show N ⟨1, 1⟩ = 2 by decide])
  have p2 : Prime (⟨2, 1⟩ : G) := normPrime (by norm_num [show N ⟨2, 1⟩ = 5 by decide])
  have na : ¬ Associated (⟨2, 1⟩ : G) ⟨2, -1⟩ :=
    not_associated (p := 5) (by norm_num) rfl p2 (by decide)
  refine ⟨fun n hn => ⟨real _, fun h => by rwa [star_pow] at h, fun h => ?_⟩,
    ⟨pr, as.prime pr, by decide, e, as⟩, fun ρ σ hρ hσ h d => h (hρ.associated_of_dvd hσ d),
    by decide, fun p ρ hp hρ h => ?_, p2, na, fun n hn h => ?_⟩
  · have d : (⟨1, 1⟩ : G) ∣ ⟨1, -1⟩ ^ n := h ▸ dvd_pow_self _ (by omega)
    exact ⟨d, pr.dvd_of_dvd_pow d⟩
  · have n : N ρ = p := by rw [← conjugate] at h; exact_mod_cast h.symm
    constructor
    · intro a
      rcases hp.eq_two_or_odd with h2 | h2
      · exact h2
      · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
        · exact absurd a (not_associated hp h4 hρ n)
        · have q := (integer hp).2 h4
          rw [h] at q
          exact absurd ((q.irreducible.isUnit_or_isUnit rfl).imp hρ.not_isUnit
            ((MulEquiv.prime_iff (starRingAut : RingAut G)).2 hρ).not_isUnit) (by simp)
    · rintro rfl
      refine (selfConjugate hρ).2 (.inr ?_)
      rw [normFormula] at n
      have a : ρ.re.natAbs ≤ 1 := by nlinarith
      have b : ρ.im.natAbs ≤ 1 := by nlinarith
      interval_cases ρ.re.natAbs <;> interval_cases ρ.im.natAbs <;> simp_all
  · have h := real _ h
    rw [star_pow] at h
    have d : (⟨2, 1⟩ : G) ∣ star ⟨2, 1⟩ := p2.dvd_of_dvd_pow (h ▸ dvd_pow_self _ (by omega))
    exact na (p2.associated_of_dvd (Arche.Lessons.First.W8Whole.GaussianTable.star_prime p2) d)

/-! ### Read off the exponents -/

/-- The prime numbers `5`, `13` and `17`. -/
def p5 : P1 := ⟨5, by norm_num⟩
/-- The prime numbers `5`, `13` and `17`. -/
def p13 : P1 := ⟨13, by norm_num⟩
/-- The prime numbers `5`, `13` and `17`. -/
def p17 : P1 := ⟨17, by norm_num⟩

/-- There is a choice of the `π_p` with `π_5 = 2 + i`, `π_13 = 3 + 2i` and `π_17 = 4 + i`. -/
theorem choice : ∃ π, NormChoice π ∧ π p5 = ⟨2, 1⟩ ∧ π p13 = ⟨3, 2⟩ ∧ π p17 = ⟨4, 1⟩ := by
  obtain ⟨π, hπ⟩ := directions_theorem.1
  refine ⟨fun p => if (p : ℕ) = 5 then ⟨2, 1⟩ else if (p : ℕ) = 13 then ⟨3, 2⟩ else
    if (p : ℕ) = 17 then ⟨4, 1⟩ else π p, fun p => ?_, by simp [p5], by simp [p13], by simp [p17]⟩
  dsimp only
  split_ifs with h h' h''
  · rw [h]; decide
  · rw [h']; decide
  · rw [h'']; decide
  · exact hπ p

section
variable {π : P1 → G} (hπ : NormChoice π)
include hπ

/-- One factor `π_p^k` and a power of `1 + i`. -/
theorem product_one (e : ℤ) (p : P1) (k : ℤ) :
    product π e (Finsupp.single p k) = (1 + I) ^ e * (π p : ℂ) ^ k := by
  have := product_add hπ e 0 0 (Finsupp.single p k)
  rwa [add_zero, zero_add, product_left, product_single] at this

/-- `(1 + i)^e` times the mirror image of `π_p`. -/
theorem mirror (e : ℤ) (p : P1) :
    SameDir ((1 + I) ^ e * (star (π p) : G)) (product π e (Finsupp.single p (-1))) := by
  rw [product_one hπ, zpow_neg_one, GaussianInt.toComplex_star]
  exact (SameDir.refl _).mul (conj_dir hπ p)

/-- The exponents with `0 ≤ e ≤ 7` are determined by the direction. -/
theorem exponents_iff {z : ℂ} {e₀ : ℤ} {n₀ : P1 →₀ ℤ} (h : SameDir z (product π e₀ n₀))
    (h0 : 0 ≤ e₀ ∧ e₀ ≤ 7) {e : ℤ} (he : 0 ≤ e ∧ e ≤ 7) (n : P1 →₀ ℤ) :
    SameDir z (product π e n) ↔ e = e₀ ∧ n = n₀ := by
  constructor
  · intro h'
    obtain ⟨a, b⟩ := (same_iff hπ).1 (h'.symm.trans h)
    exact ⟨by omega, a⟩
  · rintro ⟨rfl, rfl⟩
    exact h

variable (h5 : π p5 = ⟨2, 1⟩)
include h5

omit hπ in
theorem dir_2_1 : SameDir (2 + I) (product π 0 (Finsupp.single p5 1)) :=
  .of_eq (by rw [product_single, zpow_one, h5]; simp [GaussianInt.toComplex_def])

theorem mirror5 (e : ℤ) :
    SameDir ((1 + I) ^ e * (2 - I)) (product π e (Finsupp.single p5 (-1))) := by
  have := mirror hπ e p5
  rw [h5] at this
  simpa [GaussianInt.toComplex_def, ← sub_eq_add_neg] using this

theorem dir_3_1 : SameDir (3 + I) (product π 1 (Finsupp.single p5 (-1))) :=
  (SameDir.of_eq (by rw [zpow_one]; linear_combination I_sq)).trans (mirror5 hπ h5 1)

theorem dir_1_2 : SameDir (1 + 2 * I) (product π 2 (Finsupp.single p5 (-1))) :=
  .trans ⟨1 / 2, by norm_num, by
    rw [show (1 + I : ℂ) ^ (2 : ℤ) = 2 * I by exact_mod_cast sq_one_add_I]
    push_cast; linear_combination I_sq⟩ (mirror5 hπ h5 2)

theorem dir_7_1 : SameDir (7 + I) (product π 7 (Finsupp.single p5 2)) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  have e7 : (1 + I : ℂ) ^ (7 : ℤ) = 8 - 8 * I := by
    calc (1 + I : ℂ) ^ (7 : ℤ) = (1 + I) ^ 4 * (1 + I) ^ 2 * (1 + I) := by norm_cast; ring
      _ = _ := by rw [four_one_add_I, sq_one_add_I]; linear_combination -8 * I_sq
  have e2 : ((⟨2, 1⟩ : G) : ℂ) ^ (2 : ℤ) = 3 + 4 * I := by
    rw [GaussianInt.toComplex_def]; norm_cast; push_cast; linear_combination I_sq
  rw [product_one hπ, h5, e7, e2]
  push_cast; linear_combination 4 * I_sq

theorem dir_8_1 (h13 : π p13 = ⟨3, 2⟩) :
    SameDir (8 + I) (product π 0 (Finsupp.single p5 (-1) + Finsupp.single p13 1)) := by
  have := product_add hπ 0 0 (Finsupp.single p5 (-1)) (Finsupp.single p13 1)
  rw [add_zero] at this
  rw [this]
  have b : SameDir (3 + 2 * I) (product π 0 (Finsupp.single p13 1)) :=
    .of_eq (by rw [product_single, zpow_one, h13]; simp [GaussianInt.toComplex_def])
  refine (SameDir.of_eq ?_).trans ((mirror5 hπ h5 0).mul b)
  rw [zpow_zero]; linear_combination 2 * I_sq
end

/-- Drill `dev.ring.gauss.directions.never-again/find-the-exponents`. For every choice of the `π_p` with
`π_5 = 2 + i` and `π_13 = 3 + 2i` (there is one), and for `e` from `0` to `7`: `1 + 2i` has `e = 2` and
`n_5 = -1`, `8 + i` has `e = 0`, `n_5 = -1` and `n_13 = 1`, and `7 + i` has `e = 7` and `n_5 = 2`; all
other exponents are `0`, and no other exponents give these directions. Then the norms and the
factorisations of the explanation. -/
theorem find_the_exponents :
    (∃ π, NormChoice π ∧ π p5 = ⟨2, 1⟩ ∧ π p13 = ⟨3, 2⟩) ∧
    (∀ π, NormChoice π → π p5 = ⟨2, 1⟩ → π p13 = ⟨3, 2⟩ → ∀ (e : ℤ) (n : P1 →₀ ℤ), 0 ≤ e ∧ e ≤ 7 →
      (SameDir (1 + 2 * I) (product π e n) ↔ e = 2 ∧ n = Finsupp.single p5 (-1)) ∧
      (SameDir (8 + I) (product π e n) ↔
        e = 0 ∧ n = Finsupp.single p5 (-1) + Finsupp.single p13 1) ∧
      (SameDir (7 + I) (product π e n) ↔ e = 7 ∧ n = Finsupp.single p5 2)) ∧
    ((⟨1, 2⟩ : G) = ⟨0, 1⟩ * ⟨2, -1⟩ ∧ SameDir I ((1 + I) ^ 2)) ∧
    ((⟨8, 1⟩ : G).norm = 65 ∧ (⟨8, 1⟩ : G) = ⟨2, -1⟩ * ⟨3, 2⟩) ∧
    ((⟨7, 1⟩ : G).norm = 50 ∧ (⟨2, 1⟩ : G) ^ 2 = ⟨3, 4⟩ ∧ (⟨1, -1⟩ : G) * ⟨3, 4⟩ = ⟨7, 1⟩ ∧
      SameDir (1 - I) ((1 + I) ^ 7)) := by
  obtain ⟨π, hπ, h5, h13, -⟩ := choice
  refine ⟨⟨π, hπ, h5, h13⟩, fun π hπ h5 h13 e n he =>
    ⟨exponents_iff hπ (dir_1_2 hπ h5) (by norm_num) he n,
      exponents_iff hπ (dir_8_1 hπ h5 h13) (by norm_num) he n,
      exponents_iff hπ (dir_7_1 hπ h5) (by norm_num) he n⟩,
    ⟨by decide, 1 / 2, by norm_num, ?_⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide,
    1 / 8, by norm_num, ?_⟩
  · rw [sq_one_add_I]; push_cast; ring
  · rw [show (1 + I : ℂ) ^ 7 = (1 + I) ^ 4 * (1 + I) ^ 2 * (1 + I) by ring, four_one_add_I,
      sq_one_add_I]
    push_cast; linear_combination I_sq

/-- If one turns `n` times by the angle of `z`, one looks in the direction of `z ^ n`. For some
`n ≥ 1` this is the first direction, the one of the positive real numbers. -/
def Closes (z : ℂ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ SameDir (z ^ n) 1

/-- `m` turns by the angle of `z` and `n` turns by the angle of `w` lead back to the first direction
together, for some integers `m`, `n` that are not both `0`. -/
def Related (z w : ℂ) : Prop := ∃ m n : ℤ, ¬ (m = 0 ∧ n = 0) ∧ SameDir (z ^ m * w ^ n) 1

/-- The angle of `a + bi` closes exactly on the axes and on the diagonals. -/
theorem closes_axis (a b : ℤ) (h : ¬ (a = 0 ∧ b = 0)) :
    Closes (a + b * I) ↔ a = 0 ∨ b = 0 ∨ a = b ∨ a = -b := by
  obtain ⟨π, hπ⟩ := directions_theorem.1
  have h0 : (a + b * I : ℂ) ≠ 0 := fun e =>
    h ⟨by simpa using congrArg re e, by simpa using congrArg im e⟩
  rw [← abs_eq_abs, ← part_c hπ a b h, step6 h0, Closes]

/-- An angle closes exactly if all exponents `n_p` are `0`. -/
theorem closes_exponents {π : P1 → G} (hπ : NormChoice π) {z : ℂ} {e : ℤ} {n : P1 →₀ ℤ}
    (h : SameDir z (product π e n)) : Closes z ↔ n = 0 := by
  have pw : ∀ m : ℕ, SameDir (z ^ m) 1 ↔ (m : ℤ) • n = 0 ∧ 8 ∣ (m : ℤ) * e := fun m => by
    rw [← step4 hπ, product_pow hπ]
    exact ⟨(h.pow m).symm.trans, (h.pow m).trans⟩
  constructor
  · rintro ⟨m, hm, hd⟩
    exact (smul_eq_zero.1 ((pw m).1 hd).1).resolve_left (by omega)
  · rintro rfl
    exact ⟨8, by norm_num, (pw 8).2 ⟨smul_zero _, dvd_mul_right _ _⟩⟩

/-- Two angles are related exactly if their families of exponents `n_p` are. -/
theorem related_exponents {π : P1 → G} (hπ : NormChoice π) {z w : ℂ} {e f : ℤ} {n n' : P1 →₀ ℤ}
    (hz : SameDir z (product π e n)) (hw : SameDir w (product π f n')) :
    Related z w ↔ ∃ k l : ℤ, ¬ (k = 0 ∧ l = 0) ∧ k • n + l • n' = 0 := by
  have d : ∀ k l : ℤ, SameDir (z ^ k * w ^ l) 1 ↔ k • n + l • n' = 0 ∧ 8 ∣ k * e + l * f :=
    fun k l => by
      rw [← step4 hπ, product_add hπ, product_zpow hπ, product_zpow hπ]
      have := (hz.zpow k).mul (hw.zpow l)
      exact ⟨this.symm.trans, this.trans⟩
  constructor
  · rintro ⟨k, l, h, hd⟩
    exact ⟨k, l, h, ((d k l).1 hd).1⟩
  · rintro ⟨k, l, h, hd⟩
    refine ⟨8 * k, 8 * l, by omega, (d _ _).2 ⟨?_, ⟨k * e + l * f, by ring⟩⟩⟩
    rw [mul_smul, mul_smul, ← smul_add, hd, smul_zero]

/-- Drill `dev.ring.gauss.directions.never-again/which-turns-close`. The six options: yes for `3 - 3i`,
`(1 + 2i)(2 + i)` and `(3 + i)(2 + i)`, no for the others. Then the reasons, in general: the angle of
`a + bi` closes exactly if the number is on an axis or on a diagonal, and exactly if all exponents
`n_p` are `0`. Last the products of the explanation, and the exponents of `3 + 4i` and `7 + i`. -/
theorem which_turns_close :
    (Closes (3 - 3 * I) ∧ ¬ Closes (3 + 4 * I) ∧ Closes ((1 + 2 * I) * (2 + I)) ∧
      ¬ Closes (1000 + I) ∧ ¬ Closes (7 + I) ∧ Closes ((3 + I) * (2 + I))) ∧
    (∀ a b : ℤ, ¬ (a = 0 ∧ b = 0) → (Closes (a + b * I) ↔ a = 0 ∨ b = 0 ∨ a = b ∨ a = -b)) ∧
    (∀ π, NormChoice π → ∀ (z : ℂ) (e : ℤ) (n : P1 →₀ ℤ), SameDir z (product π e n) →
      (Closes z ↔ n = 0)) ∧
    ((1 + 2 * I) * (2 + I) = 5 * I ∧ (3 + I) * (2 + I) = 5 + 5 * I ∧ 3 + 4 * I = (2 + I) ^ 2) ∧
    (∀ π, NormChoice π → π p5 = ⟨2, 1⟩ →
      SameDir (3 + 4 * I) (product π 0 (Finsupp.single p5 2)) ∧
      SameDir (7 + I) (product π 7 (Finsupp.single p5 2))) := by
  have e1 : (1 + 2 * I) * (2 + I) = 5 * I := by linear_combination 2 * I_sq
  have e2 : (3 + I) * (2 + I) = 5 + 5 * I := by linear_combination I_sq
  have e3 : 3 + 4 * I = (2 + I) ^ 2 := by linear_combination -I_sq
  have at' : ∀ (z : ℂ) (a b : ℤ), z = a + b * I → ¬ (a = 0 ∧ b = 0) →
      (Closes z ↔ a = 0 ∨ b = 0 ∨ a = b ∨ a = -b) := fun z a b hz h => hz ▸ closes_axis a b h
  refine ⟨⟨(at' _ 3 (-3) (by push_cast; ring) (by decide)).2 (by decide),
    fun h => absurd ((at' _ 3 4 (by push_cast; ring) (by decide)).1 h) (by decide),
    (at' _ 0 5 (by rw [e1]; push_cast; ring) (by decide)).2 (by decide),
    fun h => absurd ((at' _ 1000 1 (by push_cast; ring) (by decide)).1 h) (by decide),
    fun h => absurd ((at' _ 7 1 (by push_cast; ring) (by decide)).1 h) (by decide),
    (at' _ 5 5 (by rw [e2]; push_cast; ring) (by decide)).2 (by decide)⟩,
    closes_axis, fun π hπ z e n h => closes_exponents hπ h, ⟨e1, e2, e3⟩,
    fun π hπ h5 => ⟨?_, dir_7_1 hπ h5⟩⟩
  refine .of_eq ?_
  rw [product_single, h5, e3, GaussianInt.toComplex_def]
  norm_cast
  simp

/-- Drill `dev.ring.gauss.directions.never-again/related-angles`. The six options: `2 + i` is related to
`3 + i` and to `7 + i`, and `5 + i` to `3 + 2i`; the other three pairs are not related. Then the reasons:
in general only the exponents `n_p` matter; the exponents of all the numbers, for every choice of the
`π_p` with `π_5 = 2 + i`, `π_13 = 3 + 2i` and `π_17 = 4 + i`; the norms; and an example with eighths of
a turn. -/
theorem related_angles :
    (Related (2 + I) (3 + I) ∧ ¬ Related (2 + I) (3 + 2 * I) ∧ Related (2 + I) (7 + I) ∧
      Related (5 + I) (3 + 2 * I) ∧ ¬ Related (4 + I) (3 + I) ∧ ¬ Related (8 + I) (2 + I)) ∧
    (∀ π, NormChoice π → ∀ (z w : ℂ) (e f : ℤ) (n n' : P1 →₀ ℤ), SameDir z (product π e n) →
      SameDir w (product π f n') →
      (Related z w ↔ ∃ k l : ℤ, ¬ (k = 0 ∧ l = 0) ∧ k • n + l • n' = 0)) ∧
    (∀ π, NormChoice π → π p5 = ⟨2, 1⟩ → π p13 = ⟨3, 2⟩ → π p17 = ⟨4, 1⟩ →
      SameDir (2 + I) (product π 0 (Finsupp.single p5 1)) ∧
      SameDir (3 + I) (product π 1 (Finsupp.single p5 (-1))) ∧
      SameDir (7 + I) (product π 7 (Finsupp.single p5 2)) ∧
      SameDir (3 + 2 * I) (product π 0 (Finsupp.single p13 1)) ∧
      SameDir (5 + I) (product π 1 (Finsupp.single p13 (-1))) ∧
      SameDir (4 + I) (product π 0 (Finsupp.single p17 1)) ∧
      SameDir (8 + I) (product π 0 (Finsupp.single p5 (-1) + Finsupp.single p13 1))) ∧
    ((⟨5, 1⟩ : G).norm = 2 * 13 ∧ (⟨4, 1⟩ : G).norm = 17 ∧ (⟨3, 1⟩ : G).norm = 10) ∧
    (¬ SameDir ((2 + I) * (3 + I)) 1 ∧ SameDir ((2 + I) ^ 8 * (3 + I) ^ 8) 1) := by
  have table : ∀ π, NormChoice π → π p5 = ⟨2, 1⟩ → π p13 = ⟨3, 2⟩ → π p17 = ⟨4, 1⟩ →
      SameDir (2 + I) (product π 0 (Finsupp.single p5 1)) ∧
      SameDir (3 + I) (product π 1 (Finsupp.single p5 (-1))) ∧
      SameDir (7 + I) (product π 7 (Finsupp.single p5 2)) ∧
      SameDir (3 + 2 * I) (product π 0 (Finsupp.single p13 1)) ∧
      SameDir (5 + I) (product π 1 (Finsupp.single p13 (-1))) ∧
      SameDir (4 + I) (product π 0 (Finsupp.single p17 1)) ∧
      SameDir (8 + I) (product π 0 (Finsupp.single p5 (-1) + Finsupp.single p13 1)) := by
    intro π hπ h5 h13 h17
    refine ⟨dir_2_1 h5, dir_3_1 hπ h5, dir_7_1 hπ h5, .of_eq ?_, ?_, .of_eq ?_,
      dir_8_1 hπ h5 h13⟩
    · rw [product_single, zpow_one, h13]; simp [GaussianInt.toComplex_def]
    · have := mirror hπ 1 p13
      rw [h13] at this
      refine (SameDir.of_eq ?_).trans this
      simp [GaussianInt.toComplex_def]; linear_combination 2 * I_sq
    · rw [product_single, zpow_one, h17]; simp [GaussianInt.toComplex_def]
  obtain ⟨π, hπ, h5, h13, h17⟩ := choice
  obtain ⟨d2, d3, d7, d32, d5, d4, d8⟩ := table π hπ h5 h13 h17
  have n1 : p5 ≠ p13 := by decide
  have n2 : p5 ≠ p17 := by decide
  have mul5 : (2 + I) * (3 + I) = 5 * (1 + I) := by linear_combination I_sq
  refine ⟨⟨(related_exponents hπ d2 d3).2 ⟨1, 1, by decide, by simp⟩, ?_,
    (related_exponents hπ d2 d7).2 ⟨2, -1, by decide, by simp⟩,
    (related_exponents hπ d5 d32).2 ⟨1, 1, by decide, by simp⟩, ?_, ?_⟩,
    fun π hπ z w e f n n' => related_exponents hπ, table, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · rw [related_exponents hπ d2 d32]
    rintro ⟨k, l, h, e⟩
    have x := DFunLike.congr_fun e p5
    have y := DFunLike.congr_fun e p13
    simp [n1, n1.symm] at x y
    exact h ⟨x, y⟩
  · rw [related_exponents hπ d4 d3]
    rintro ⟨k, l, h, e⟩
    have x := DFunLike.congr_fun e p5
    have y := DFunLike.congr_fun e p17
    simp [n2, n2.symm] at x y
    exact h ⟨y, x⟩
  · rw [related_exponents hπ d8 d2]
    rintro ⟨k, l, h, e⟩
    have x := DFunLike.congr_fun e p5
    have y := DFunLike.congr_fun e p13
    simp [n1, n1.symm] at x y
    subst y
    exact h ⟨rfl, by simpa using x⟩
  · rw [mul5]
    rintro ⟨t, -, h⟩
    have := congrArg im h
    simp at this
  · rw [← mul_pow, mul5, mul_pow, eight_one_add_I]
    exact ⟨5 ^ 8 * 16, by norm_num, by push_cast; ring⟩

/-! ### Multiply triangles -/

/-- The distance of a Gaussian integer from `0` is the whole number `d` exactly if its norm is `d²`. -/
theorem distance_iff (z : G) (d : ℕ) : ‖(z : ℂ)‖ = d ↔ z.norm = (d : ℤ) ^ 2 := by
  have h : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
    rw [← normSq_eq_norm_sq, GaussianInt.intCast_real_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg d), h]
  exact_mod_cast Iff.rfl

/-- The Gaussian integer `z = a + bi` is a right triangle with the short sides `x` and `y`, in this
order of size, and the longest side `d`: `{|a|, |b|} = {x, y}`, and `d` is the distance from `0`. -/
def IsTriangle (z : G) (x y d : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y < d ∧ (z.re.natAbs = x ∧ z.im.natAbs = y ∨ z.re.natAbs = y ∧ z.im.natAbs = x) ∧
    ‖(z : ℂ)‖ = d ∧ x ^ 2 + y ^ 2 = d ^ 2

/-- Drill `dev.ring.gauss.directions.never-again/multiply-triangles`. The factors are triangles; the
three products are the triangles `36, 77, 85` and `119, 120, 169` and `44, 117, 125`. Distances are
multiplied, for all Gaussian integers. -/
theorem multiply_triangles :
    (IsTriangle ⟨3, 4⟩ 3 4 5 ∧ IsTriangle ⟨8, 15⟩ 8 15 17 ∧ IsTriangle ⟨5, 12⟩ 5 12 13) ∧
    ((⟨3, 4⟩ : G) * ⟨8, 15⟩ = ⟨-36, 77⟩ ∧ IsTriangle (⟨3, 4⟩ * ⟨8, 15⟩) 36 77 85) ∧
    ((⟨5, 12⟩ : G) ^ 2 = ⟨-119, 120⟩ ∧ IsTriangle (⟨5, 12⟩ ^ 2) 119 120 169) ∧
    ((⟨3, 4⟩ : G) ^ 3 = ⟨-117, 44⟩ ∧ IsTriangle (⟨3, 4⟩ ^ 3) 44 117 125 ∧ 125 = 5 ^ 3) ∧
    (∀ z w : G, ‖((z * w : G) : ℂ)‖ = ‖(z : ℂ)‖ * ‖(w : ℂ)‖) := by
  have e1 : (⟨3, 4⟩ : G) * ⟨8, 15⟩ = ⟨-36, 77⟩ := by decide
  have e2 : (⟨5, 12⟩ : G) ^ 2 = ⟨-119, 120⟩ := by decide
  have e3 : (⟨3, 4⟩ : G) ^ 3 = ⟨-117, 44⟩ := by decide
  rw [e1, e2, e3]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_, by norm_num⟩, fun z w => by
    rw [map_mul, norm_mul]⟩
  all_goals
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
    rw [distance_iff]
    norm_num [Zsqrtd.norm]

/-- The distance from `0` is a whole number. -/
def WholeDistance (z : G) : Prop := ∃ d : ℕ, ‖(z : ℂ)‖ = d

/-- The distance is whole exactly if the norm is a square. -/
theorem whole_iff (z : G) : WholeDistance z ↔ IsSquare z.norm := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨d, by rw [(distance_iff z d).1 h, sq]⟩
  · rintro ⟨d, h⟩
    exact ⟨d.natAbs, (distance_iff _ _).2 (by rw [h, Int.natAbs_sq, sq])⟩

/-- Drill `dev.ring.gauss.directions.never-again/whole-distance`. The six options: yes for `8 + 6i`,
`3(1 + 2i)²` and `(1 + i)²(2 + i)⁴`, no for the others. Then the reasons: the distance is whole exactly
if the norm is a square, norms are multiplied, and the six norms. -/
theorem whole_distance :
    (WholeDistance ⟨8, 6⟩ ∧ ¬ WholeDistance ⟨7, 1⟩ ∧ WholeDistance (3 * ⟨1, 2⟩ ^ 2) ∧
      ¬ WholeDistance (⟨2, 1⟩ * ⟨3, 2⟩) ∧ WholeDistance (⟨1, 1⟩ ^ 2 * ⟨2, 1⟩ ^ 4) ∧
      ¬ WholeDistance (⟨2, 1⟩ ^ 3 * ⟨3, 2⟩)) ∧
    (∀ z : G, ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ)) ∧
    (∀ z : G, WholeDistance z ↔ IsSquare z.norm) ∧
    (∀ z w : G, (z * w).norm = z.norm * w.norm) ∧
    ((⟨8, 6⟩ : G).norm = 100 ∧ (⟨7, 1⟩ : G).norm = 2 * 25 ∧ (3 * ⟨1, 2⟩ ^ 2 : G).norm = 9 * 25 ∧
      (⟨2, 1⟩ * ⟨3, 2⟩ : G).norm = 5 * 13 ∧ (⟨1, 1⟩ ^ 2 * ⟨2, 1⟩ ^ 4 : G).norm = 4 * 5 ^ 4 ∧
      (⟨2, 1⟩ ^ 3 * ⟨3, 2⟩ : G).norm = 5 ^ 3 * 13) := by
  have n1 : (⟨8, 6⟩ : G).norm = 100 := by decide
  have n2 : (⟨7, 1⟩ : G).norm = 2 * 25 := by decide
  have n3 : (3 * ⟨1, 2⟩ ^ 2 : G).norm = 9 * 25 := by decide
  have n4 : (⟨2, 1⟩ * ⟨3, 2⟩ : G).norm = 5 * 13 := by decide
  have n5 : (⟨1, 1⟩ ^ 2 * ⟨2, 1⟩ ^ 4 : G).norm = 4 * 5 ^ 4 := by decide
  have n6 : (⟨2, 1⟩ ^ 3 * ⟨3, 2⟩ : G).norm = 5 ^ 3 * 13 := by decide
  refine ⟨?_, fun z => by rw [← normSq_eq_norm_sq, GaussianInt.intCast_real_norm], whole_iff,
    Zsqrtd.norm_mul, n1, n2, n3, n4, n5, n6⟩
  simp only [whole_iff, n1, n2, n3, n4, n5, n6]
  exact ⟨⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨50, by norm_num⟩,
    by norm_num⟩

end Arche.Drills.Items.NeverAgain
