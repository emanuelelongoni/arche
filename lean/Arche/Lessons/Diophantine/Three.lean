import Arche.Lessons.Diophantine.CubeForm
import Arche.Lessons.Diophantine.Shared

namespace Arche.Lessons.Diophantine.Three
open Shared CubeForm

/-- A solution whose product is smaller than `n` in absolute value. -/
def Smaller (n : ℤ) : Prop :=
  ∃ α β γ : ℤ, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ α ^ 3 + β ^ 3 = γ ^ 3 ∧ |α * β * γ| < |n|

/-- Step 2: the case `3 ∤ p`. -/
lemma firstCase {p q z : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q)) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : z ^ 3 = 2 * p * (p ^ 2 + 3 * q ^ 2)) (h3 : ¬ (3 : ℤ) ∣ p) : Smaller z := by
  have cop : IsCoprime (2 * p) (p ^ 2 + 3 * q ^ 2) :=
    (two_coprime (odd_form ho)).mul_left (coprime_form hc h3)
  obtain ⟨⟨u, hu⟩, s, hs⟩ := cubes2 cop h.symm
  obtain ⟨a, b, ea, -, cab, pab⟩ := cubeForm hc (parity ho) ⟨s, hs⟩
  have a3 : ¬ (3 : ℤ) ∣ a := fun k => h3 (by rw [ea, mul_assoc]; exact k.mul_right _)
  obtain ⟨c1, c2, c3, o1, o2⟩ := pairs_a cab (odd_of_parity pab) a3
  have prod : 2 * a * (a - 3 * b) * (a + 3 * b) = u ^ 3 := by rw [← hu, ea]; ring
  obtain ⟨⟨γ, hγ⟩, ⟨α, hα⟩, β, hβ⟩ := cubes3 ((two_coprime o1).mul_left c1)
    ((two_coprime o2).mul_left c2) c3 prod
  have cube : (α * β * γ) ^ 3 = 2 * p := by
    rw [hu, ← prod, hα, hβ, hγ]; ring
  have ne : α * β * γ ≠ 0 := by
    intro e; rw [e] at cube; apply hp; linarith
  refine ⟨α, β, γ, ?_, ?_, ?_, by rw [← hα, ← hβ, ← hγ]; ring,
    smaller ne (one_lt_form hq) (by rw [cube, h])⟩ <;> rintro rfl <;> simp at ne

/-- Step 3: the case `3 ∣ p`. -/
lemma secondCase {p q z : ℤ} (hc : IsCoprime p q) (ho : Odd (p + q)) (hp : p ≠ 0)
    (h : z ^ 3 = 2 * p * (p ^ 2 + 3 * q ^ 2)) (h3 : (3 : ℤ) ∣ p) : Smaller z := by
  obtain ⟨r, rfl⟩ := h3
  have q3 : ¬ (3 : ℤ) ∣ q := fun k =>
    Int.prime_three.not_isUnit (hc.isUnit_of_dvd' (dvd_mul_right _ _) k)
  have cqr : IsCoprime q r := hc.of_mul_left_right.symm
  have oqr : Odd (q + r) := by
    have : q + r = (3 * r + q) + 2 * (-r) := by ring
    rw [this]; exact ho.add_even (even_two_mul _)
  have h' : z ^ 3 = 18 * r * (q ^ 2 + 3 * r ^ 2) := by rw [h]; ring
  have cop : IsCoprime (18 * r) (q ^ 2 + 3 * r ^ 2) := by
    have c3 : IsCoprime 3 (q ^ 2 + 3 * r ^ 2) := by
      convert ((three_coprime q3).pow_right (n := 2)).add_mul_left_right (r ^ 2) using 1
    have cr : IsCoprime r (q ^ 2 + 3 * r ^ 2) := by
      convert (cqr.symm.pow_right (n := 2)).add_mul_left_right (3 * r) using 1; ring
    have := ((two_coprime (odd_form oqr)).mul_left (c3.mul_left c3)).mul_left cr
    norm_num at this; exact this
  obtain ⟨⟨u, hu⟩, s, hs⟩ := cubes2 cop h'.symm
  obtain ⟨a, b, -, er, cab, pab⟩ := cubeForm cqr (parity oqr) ⟨s, hs⟩
  have oab := odd_of_parity pab
  obtain ⟨c1, c2, c3, o1⟩ := pairs_b cab oab
  have u3 : (3 : ℤ) ∣ u := Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨6 * r, by rw [← hu]; ring⟩
  obtain ⟨t, rfl⟩ := u3
  have prod : 2 * b * (a - b) * (a + b) = t ^ 3 := by rw [er] at hu; linarith
  obtain ⟨⟨γ, hγ⟩, ⟨α, hα⟩, β, hβ⟩ := cubes3 ((two_coprime o1).mul_left c1)
    ((two_coprime oab).mul_left c2) c3 prod
  have cube : (α * γ * β) ^ 3 = t ^ 3 := by rw [← prod, hα, hβ, hγ]; ring
  have r0 : r ≠ 0 := by rintro rfl; simp at hp
  have t0 : t ≠ 0 := by rintro rfl; apply r0; linarith
  have ne : α * γ * β ≠ 0 := by
    intro e; rw [e] at cube; exact t0 (by simpa using cube.symm)
  have small : |3 * t| < |z| :=
    smaller (by simpa using t0) (one_lt_form r0) (by rw [← hu, h'])
  have eqt : α * γ * β = t := (Odd.pow_injective (by decide : Odd 3)) cube
  refine ⟨α, γ, β, ?_, ?_, ?_, by rw [← hα, ← hβ, ← hγ]; ring, ?_⟩
  iterate 3 rintro rfl; simp at ne
  rw [eqt]
  rw [abs_mul] at small
  norm_num at small
  linarith [abs_nonneg t]

/-- The end of Step 1, for an even `z`, followed by the two cases. -/
lemma descend {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 3 + y ^ 3 = z ^ 3)
    (hc : IsCoprime x y) (ev : Even z) : Smaller (x * y * z) := by
  have par : Even x ↔ Even y := by
    have : Even (x ^ 3 + y ^ 3) := by rw [h]; exact ev.pow_of_ne_zero (by norm_num)
    simpa [Int.even_add, Int.even_pow] using this
  have ox : Odd x := by
    by_contra k
    rw [Int.not_odd_iff_even] at k
    exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' k.two_dvd (par.mp k).two_dvd)
  have oy : Odd y := by
    rw [← Int.not_even_iff_odd, ← par, Int.not_even_iff_odd]; exact ox
  obtain ⟨p, q, rfl, rfl, cpq, opq⟩ := halves hc ox oy
  have e : z ^ 3 = 2 * p * (p ^ 2 + 3 * q ^ 2) := by rw [← h]; ring
  have p0 : p ≠ 0 := by
    rintro rfl; apply hz; simpa using e
  have q0 : q ≠ 0 := by
    rintro rfl
    have u : IsUnit p := by simpa [isCoprime_zero_right] using cpq
    obtain ⟨k, rfl⟩ := ev
    rcases Int.isUnit_iff.mp u with rfl | rfl <;> ring_nf at e <;> omega
  have : Smaller z := by
    by_cases h3 : (3 : ℤ) ∣ p
    · exact secondCase cpq opq p0 e h3
    · exact firstCase cpq opq p0 q0 e h3
  obtain ⟨α, β, γ, a0, b0, c0, s, lt⟩ := this
  refine ⟨α, β, γ, a0, b0, c0, s, lt.trans_le ?_⟩
  rw [abs_mul ((p + q) * (p - q))]
  have : 1 ≤ |(p + q) * (p - q)| := Int.one_le_abs (mul_ne_zero hx hy)
  nlinarith [abs_nonneg z]

/-- Step 1 for a prime that divides two of the numbers: it divides the third and is removed. -/
lemma remove {x y z ℓ : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 3 + y ^ 3 = z ^ 3)
    (hℓ : Prime ℓ) (h1 : ℓ ∣ x) (h2 : ℓ ∣ y) : Smaller (x * y * z) := by
  have h3 : ℓ ∣ z := hℓ.dvd_of_dvd_pow (n := 3) (by
    rw [← h]; exact dvd_add (dvd_pow h1 (by norm_num)) (dvd_pow h2 (by norm_num)))
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, rfl⟩ := h2
  obtain ⟨z, rfl⟩ := h3
  have x0 := right_ne_zero_of_mul hx
  have y0 := right_ne_zero_of_mul hy
  have z0 := right_ne_zero_of_mul hz
  refine ⟨x, y, z, x0, y0, z0, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hℓ.ne_zero); linear_combination h
  · have two : 1 < |ℓ| := by
      have a := Int.one_le_abs hℓ.ne_zero
      have : |ℓ| ≠ 1 := fun e => hℓ.not_isUnit (Int.isUnit_iff_abs_eq.mpr e)
      omega
    have pos : 0 < |x * y * z| := abs_pos.mpr (mul_ne_zero (mul_ne_zero x0 y0) z0)
    have e : ℓ * x * (ℓ * y) * (ℓ * z) = ℓ ^ 3 * (x * y * z) := by ring
    rw [e, abs_mul (ℓ ^ 3), abs_pow]
    have : 1 < |ℓ| ^ 3 := one_lt_pow₀ two (by norm_num)
    nlinarith

/-- Every solution leads to a smaller one. -/
lemma step {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 3 + y ^ 3 = z ^ 3) :
    Smaller (x * y * z) := by
  by_cases hc : IsCoprime x y
  · rcases Int.even_or_odd z with ez | oz
    · exact descend hx hy hz h hc ez
    -- one of `x`, `y` is even: move terms and change signs
    have cz {u v : ℤ} (e : u ^ 3 + v ^ 3 = z ^ 3) (c : IsCoprime u v) : IsCoprime z v := by
      have : IsCoprime (u ^ 3 + v ^ 3) v := by
        convert (c.pow_left (m := 3)).add_mul_left_left (v ^ 2) using 1; ring
      rw [e] at this
      exact (IsCoprime.pow_left_iff (by norm_num)).mp this
    have par : Even x ∨ Even y := by
      by_contra k
      push Not at k
      have : Even (x ^ 3 + y ^ 3) :=
        k.1.pow.add_odd k.2.pow
      rw [h] at this
      exact Int.not_even_iff_odd.mpr oz.pow this
    rcases par with e | e
    · have := descend hz (neg_ne_zero.mpr hy) hx (by linear_combination -h) (cz h hc).neg_right e
      have k : |z * -y * x| = |x * y * z| := by rw [← abs_neg]; congr 1; ring
      simpa only [Smaller, k] using this
    · have := descend hz (neg_ne_zero.mpr hx) hy (by linear_combination -h)
        (cz (by linear_combination h) hc.symm).neg_right e
      have k : |z * -x * y| = |x * y * z| := by rw [← abs_neg]; congr 1; ring
      simpa only [Smaller, k] using this
  · have : ∃ ℓ, Prime ℓ ∧ ℓ ∣ x ∧ ℓ ∣ y := by
      by_contra k
      push Not at k
      exact hc (isCoprime_of_prime_dvd (fun e => hx e.1) k)
    obtain ⟨ℓ, p, a, b⟩ := this
    exact remove hx hy hz h p a b

/-- nt.diophantine.three.proof -/
theorem three : ¬ ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3 := by
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  induction hn : (x * y * z).natAbs using Nat.strong_induction_on generalizing x y z with
  | _ n ih =>
    obtain ⟨α, β, γ, a, b, c, e, lt⟩ := step hx hy hz h
    exact ih _ (by rw [← hn]; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at lt; exact_mod_cast lt) α β γ a b c e rfl

end Arche.Lessons.Diophantine.Three
