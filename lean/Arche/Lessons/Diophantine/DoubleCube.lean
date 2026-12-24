import Arche.Lessons.Diophantine.CubeForm
import Arche.Lessons.Diophantine.Shared

namespace Arche.Lessons.Diophantine.DoubleCube
open Shared CubeForm

/-- A solution with `x ≠ ±y` whose last number is smaller than `n` in absolute value. -/
def Smaller (n : ℤ) : Prop :=
  ∃ α β γ : ℤ, α ≠ β ∧ α ≠ -β ∧ α ^ 3 + β ^ 3 = 2 * γ ^ 3 ∧ |γ| < |n|

lemma abs_le_of_dvd {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) : |a| ≤ |b| :=
  Int.le_of_dvd (abs_pos.mpr hb) ((abs_dvd_abs a b).mpr h)

/-- Step 2: the case `3 ∤ p`. -/
lemma firstCase {p q z : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q)) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3) (h3 : ¬ (3 : ℤ) ∣ p) : Smaller z := by
  obtain ⟨⟨u, hu⟩, s, hs⟩ := cubes2 (coprime_form hc h3) h
  obtain ⟨a, b, ea, eb, cab, pab⟩ := cubeForm hc (parity ho) ⟨s, hs⟩
  have a3 : ¬ (3 : ℤ) ∣ a := fun k => h3 (by rw [ea, mul_assoc]; exact k.mul_right _)
  obtain ⟨c1, c2, c3, -, -⟩ := pairs_a cab (odd_of_parity pab) a3
  obtain ⟨⟨γ, hγ⟩, ⟨α, hα⟩, β, hβ⟩ := cubes3 c1 c2 c3 (ea.symm.trans hu)
  have u0 : u ≠ 0 := by rintro rfl; apply hp; simpa using hu
  have b0 : b ≠ 0 := by rintro rfl; apply hq; simpa using eb
  have a0 : a ≠ 0 := by rintro rfl; apply hp; simpa using ea
  refine ⟨α, β, γ, ?_, ?_, by rw [← hα, ← hβ, ← hγ]; ring, ?_⟩
  · rintro rfl; apply b0; linarith
  · rintro rfl
    have : (-β) ^ 3 = -β ^ 3 := by ring
    apply a0; linarith
  · refine lt_of_le_of_lt (abs_le_of_dvd ?_ u0) (smaller u0 (one_lt_form hq) (by rw [← h, hu]))
    rw [← Int.pow_dvd_pow_iff (n := 3) (by norm_num), ← hγ, ← hu, ea, mul_assoc]
    exact dvd_mul_right _ _

/-- Step 3: the case `3 ∣ p`. -/
lemma secondCase {p q z : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q)) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3) (h3 : (3 : ℤ) ∣ p) : Smaller z := by
  obtain ⟨r, rfl⟩ := h3
  have q3 : ¬ (3 : ℤ) ∣ q := fun k =>
    Int.prime_three.not_isUnit (hc.isUnit_of_dvd' (dvd_mul_right _ _) k)
  have cqr : IsCoprime q r := hc.of_mul_left_right.symm
  have oqr : Odd (q + r) := by
    have : q + r = (3 * r + q) + 2 * (-r) := by ring
    rw [this]; exact ho.add_even (even_two_mul _)
  have h' : 9 * r * (q ^ 2 + 3 * r ^ 2) = z ^ 3 := by rw [← h]; ring
  have cop : IsCoprime (9 * r) (q ^ 2 + 3 * r ^ 2) := by
    have c3 : IsCoprime 3 (q ^ 2 + 3 * r ^ 2) :=
      ((three_coprime q3).pow_right (n := 2)).add_mul_left_right (r ^ 2)
    have cr : IsCoprime r (q ^ 2 + 3 * r ^ 2) := by
      convert (cqr.symm.pow_right (n := 2)).add_mul_left_right (3 * r) using 1; ring
    have := (c3.mul_left c3).mul_left cr
    norm_num at this; exact this
  obtain ⟨⟨u, hu⟩, s, hs⟩ := cubes2 cop h'
  obtain ⟨a, b, eq, er, cab, pab⟩ := cubeForm cqr (parity oqr) ⟨s, hs⟩
  obtain ⟨c1, c2, c3, -⟩ := pairs_b cab (odd_of_parity pab)
  have u3 : (3 : ℤ) ∣ u := Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * r, by rw [← hu]; ring⟩
  obtain ⟨t, rfl⟩ := u3
  have prod : b * (a - b) * (a + b) = t ^ 3 := by rw [er] at hu; linarith
  obtain ⟨⟨γ, hγ⟩, ⟨α, hα⟩, β, hβ⟩ := cubes3 c1 c2 c3 prod
  have r0 : r ≠ 0 := by rintro rfl; simp at hp
  have t0 : 3 * t ≠ 0 := by intro e; rw [e] at hu; apply r0; linarith
  have b0 : b ≠ 0 := by rintro rfl; apply r0; simpa using er
  have a0 : a ≠ 0 := by rintro rfl; apply hq; simpa using eq
  have neg : (-α) ^ 3 = -α ^ 3 := by ring
  refine ⟨β, -α, γ, ?_, ?_, by rw [neg, ← hα, ← hβ, ← hγ]; ring, ?_⟩
  · rintro rfl; apply a0; linarith
  · rw [neg_neg]; rintro rfl; apply b0; linarith
  · refine lt_of_le_of_lt (abs_le_of_dvd (Dvd.dvd.mul_left ?_ 3) t0)
      (smaller t0 (one_lt_form r0) (by rw [← h', hu]))
    rw [← Int.pow_dvd_pow_iff (n := 3) (by norm_num), ← hγ, ← prod, mul_assoc]
    exact dvd_mul_right _ _

/-- The rest of Step 1 for coprime `x`, `y`, followed by the two cases. -/
lemma descend {x y z : ℤ} (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) (h1 : x ≠ y) (h2 : x ≠ -y)
    (hc : IsCoprime x y) : Smaller z := by
  have par : Even x ↔ Even y := by
    have : Even (x ^ 3 + y ^ 3) := by rw [h]; exact even_two_mul _
    simpa [Int.even_add, Int.even_pow] using this
  have ox : Odd x := by
    by_contra k
    rw [Int.not_odd_iff_even] at k
    exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' k.two_dvd (par.mp k).two_dvd)
  have oy : Odd y := by
    rw [← Int.not_even_iff_odd, ← par, Int.not_even_iff_odd]; exact ox
  obtain ⟨p, q, rfl, rfl, cpq, opq⟩ := halves hc ox oy
  have e : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3 := by linarith
  have p0 : p ≠ 0 := by rintro rfl; apply h2; ring
  have q0 : q ≠ 0 := by rintro rfl; apply h1; ring
  by_cases h3 : (3 : ℤ) ∣ p
  · exact secondCase cpq opq p0 q0 e h3
  · exact firstCase cpq opq p0 q0 e h3

/-- Step 1 for a common prime divisor of `x` and `y`: it divides `z` and is removed. -/
lemma remove {x y z ℓ : ℤ} (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) (h1 : x ≠ y) (h2 : x ≠ -y)
    (hz : z ≠ 0) (hℓ : Prime ℓ) (a : ℓ ∣ x) (b : ℓ ∣ y) : Smaller z := by
  have two : 1 < |ℓ| := by
    have a := Int.one_le_abs hℓ.ne_zero
    have : |ℓ| ≠ 1 := fun e => hℓ.not_isUnit (Int.isUnit_iff_abs_eq.mpr e)
    omega
  have c : ℓ ∣ z := by
    by_contra k
    have cop : IsCoprime (ℓ ^ 3) (z ^ 3) := (hℓ.coprime_iff_not_dvd.mpr k).pow
    have d : ℓ ^ 3 ∣ 2 * z ^ 3 := by
      rw [← h]; exact dvd_add (pow_dvd_pow_of_dvd a 3) (pow_dvd_pow_of_dvd b 3)
    have := abs_le_of_dvd (cop.dvd_of_dvd_mul_right d) (by norm_num)
    rw [abs_pow] at this
    have : 2 ^ 3 ≤ |ℓ| ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
    norm_num at *; omega
  obtain ⟨x, rfl⟩ := a
  obtain ⟨y, rfl⟩ := b
  obtain ⟨z, rfl⟩ := c
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact h1 rfl
  · rintro rfl; apply h2; ring
  · apply mul_left_cancel₀ (pow_ne_zero 3 hℓ.ne_zero); linear_combination h
  · have pos : 0 < |z| := abs_pos.mpr (right_ne_zero_of_mul hz)
    rw [abs_mul]; nlinarith

lemma step {x y z : ℤ} (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) (h1 : x ≠ y) (h2 : x ≠ -y) :
    Smaller z := by
  have hz : z ≠ 0 := by
    rintro rfl
    apply h2
    apply Odd.pow_injective (by decide : Odd 3)
    show x ^ 3 = (-y) ^ 3
    linear_combination h
  by_cases hc : IsCoprime x y
  · exact descend h h1 h2 hc
  · have : ∃ ℓ, Prime ℓ ∧ ℓ ∣ x ∧ ℓ ∣ y := by
      by_contra k
      push Not at k
      exact hc (isCoprime_of_prime_dvd (fun e => h1 (e.1.trans e.2.symm)) k)
    obtain ⟨ℓ, p, a, b⟩ := this
    exact remove h h1 h2 hz p a b

/-- nt.diophantine.double-cube.proof -/
theorem doubleCube (x y z : ℤ) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) : x = y ∨ x = -y := by
  by_contra k
  push Not at k
  obtain ⟨h1, h2⟩ := k
  induction hn : z.natAbs using Nat.strong_induction_on generalizing x y z with
  | _ n ih =>
    obtain ⟨α, β, γ, a, b, e, lt⟩ := step h h1 h2
    exact ih _ (by
      rw [← hn]; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at lt; exact_mod_cast lt)
      α β γ e a b rfl

end Arche.Lessons.Diophantine.DoubleCube
