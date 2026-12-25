import Arche.Developments.NoNumberToDivide.Claim3

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the problem
"Shy primes".

`R` is the ring of all `a + b s` with `s ^ 2 = -5`. The number of cosets of an ideal `I` is
`Nat.card (R ⧸ I)`; this is `0` if there are infinitely many, so an ideal with a prime number of
cosets has finitely many.
-/

open Ideal Claim1
open Arche.Lessons.QuadraticIdeals.Five hiding R

/-- `n = x ^ 2 + 5 y ^ 2` for some integers `x` and `y`. -/
def Form (n : ℕ) : Prop := ∃ x y : ℤ, (n : ℤ) = x ^ 2 + 5 * y ^ 2

theorem norm_span (z : R) : (absNorm (span {z}) : ℤ) = z.re ^ 2 + 5 * z.im ^ 2 := by
  rw [absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]
  have e : QuadraticAlgebra.norm z = z.re ^ 2 + 5 * z.im ^ 2 := by
    simp [QuadraticAlgebra.norm_def]; ring
  rw [e]
  exact Int.natAbs_of_nonneg (by positivity)

/-- An ideal with `n` cosets that consists of the multiples of one number: `n` has the form. -/
theorem form_of_principal {I : Ideal R} (h : Submodule.IsPrincipal I) : Form (absNorm I) := by
  obtain ⟨z, rfl⟩ := h.principal
  exact ⟨z.re, z.im, norm_span z⟩

theorem product (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (fp : ¬ Form p) (fq : ¬ Form q)
    (I J : Ideal R) (hI : absNorm I = p) (hJ : absNorm J = q) : Form (p * q) := by
  let I' : NZ := ⟨I, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (hI ▸ hp)⟩
  let J' : NZ := ⟨J, absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (hJ ▸ hq)⟩
  have cI : cl I' = cl t := (classes.2 _).resolve_left
    fun h => fp (hI ▸ form_of_principal ((principalClass I').mp h))
  have cJ : cl J' = cl t := (classes.2 _).resolve_left
    fun h => fq (hJ ▸ form_of_principal ((principalClass J').mp h))
  have c : cl (I' * J') = 1 := by rw [map_mul, cI, cJ, orderTwo.1]
  have := form_of_principal ((principalClass _).mp c)
  change Form (absNorm (I * J)) at this
  rwa [map_mul, hI, hJ] at this

theorem not_form (p : ℕ) (hp : p ∈ [2, 3, 7, 23, 43, 47]) : ¬ Form p := by
  rintro ⟨x, y, h⟩
  have le : p ≤ 47 := (by decide : ∀ q ∈ [2, 3, 7, 23, 43, 47], q ≤ 47) p hp
  have le' : (p : ℤ) ≤ 47 := by exact_mod_cast le
  have x1 : x ≤ 6 := by nlinarith [sq_nonneg y]
  have x2 : -6 ≤ x := by nlinarith [sq_nonneg y]
  have y1 : y ≤ 3 := by nlinarith [sq_nonneg x]
  have y2 : -3 ≤ y := by nlinarith [sq_nonneg x]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  interval_cases y <;> interval_cases x <;> omega

/-- The claim `m7`. -/
theorem certificate :
    -- the products
    ((3 * 7 : ℤ) = 4 ^ 2 + 5 * 1 ^ 2 ∧ (3 * 23 : ℤ) = 8 ^ 2 + 5 * 1 ^ 2 ∧
      (7 * 23 : ℤ) = 6 ^ 2 + 5 * 5 ^ 2 ∧ (3 * 43 : ℤ) = 2 ^ 2 + 5 * 5 ^ 2 ∧
      (3 * 47 : ℤ) = 4 ^ 2 + 5 * 5 ^ 2 ∧ (7 * 43 : ℤ) = 16 ^ 2 + 5 * 3 ^ 2 ∧
      (6 : ℤ) = 1 + 5 ∧ (14 : ℤ) = 3 ^ 2 + 5 ∧ (46 : ℤ) = 1 + 5 * 3 ^ 2) ∧
    -- six primes that are not of the form
    (∀ p ∈ ([2, 3, 7, 23, 43, 47] : List ℕ), p.Prime ∧ ¬ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∧
    -- two primes, equal or not, that are not of the form and are numbers of cosets of ideals
    (∀ p q : ℕ, p.Prime → q.Prime →
      (¬ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) → (¬ ∃ x y : ℤ, (q : ℤ) = x ^ 2 + 5 * y ^ 2) →
      (∃ I : Ideal R, Nat.card (R ⧸ I) = p) → (∃ J : Ideal R, Nat.card (R ⧸ J) = q) →
      ∃ x y : ℤ, (p : ℤ) * q = x ^ 2 + 5 * y ^ 2) ∧
    -- ideals with 2, 3, 7 and 23 cosets
    (∀ p ∈ ([2, 3, 7, 23] : List ℕ), ∃ I : Ideal R, Nat.card (R ⧸ I) = p) := by
  refine ⟨by norm_num, fun p hp => ⟨?_, not_form p hp⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro p q hp hq fp fq ⟨I, hI⟩ ⟨J, hJ⟩
    obtain ⟨x, y, h⟩ := product p q hp.ne_zero hq.ne_zero fp fq I J
      ((absNorm_apply I).trans hI) ((absNorm_apply J).trans hJ)
    exact ⟨x, y, by rw [← h, Nat.cast_mul]⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨_, Claim3.card_ideal 2 1 (by decide)⟩
    · exact ⟨_, Claim3.card_ideal 3 1 (by decide)⟩
    · exact ⟨_, Claim3.card_ideal 7 3 (by decide)⟩
    · exact ⟨_, Claim3.card_ideal 23 8 (by decide)⟩

end Arche.Developments.NoNumberToDivide.Claim7
