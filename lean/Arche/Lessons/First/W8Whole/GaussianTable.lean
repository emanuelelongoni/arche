import Arche.Lessons.Rings.GaussianAxes

/-! # What becomes of a prime number among the Gaussian integers -/

namespace Arche.Lessons.First.W8Whole.GaussianTable
open Arche.Gauss Zsqrtd

/-- Two Gaussian integers are associated if one is `1`, `-1`, `i` or `-i` times the other. -/
theorem associated_iff (z w : G) : Associated z w ↔ w = z ∨ w = -z ∨ w = i * z ∨ w = -i * z := by
  have eq := Arche.PrincipalTests.gaussianClass z.re z.im w
  unfold Arche.PrincipalTests.J at eq
  rw [Ideal.span_singleton_eq_span_singleton] at eq
  rw [show z = ⟨z.re, z.im⟩ from rfl, eq]
  simp [Zsqrtd.ext_iff, i]

theorem star_prime {z : G} (h : Prime z) : Prime (star z) :=
  (MulEquiv.prime_iff (starRingAut : RingAut G)).mpr h

theorem norm_associated {z w : G} (h : Associated z w) : N z = N w := by
  obtain ⟨u, rfl⟩ := h
  rw [normMul, unit.mpr u.isUnit, mul_one]

/-- Step 1. -/
theorem step1 {p : ℕ} (hp : p.Prime) (h : p % 4 = 3) : Prime (p : G) := (integer hp).mpr h

/-- Step 2, the second half: a Gaussian prime whose norm is a prime number `p ≡ 1` is not associated
to its conjugate, since otherwise its norm would be `q ^ 2` or `2`. -/
theorem not_associated {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) {z : G} (hz : Prime z)
    (n : N z = p) : ¬ Associated z (star z) := by
  intro a
  rcases (selfConjugate hz).mp a with ⟨q, -, -, hq⟩ | ⟨x, y⟩
  · have e := norm_associated hq
    rw [normCast, n] at e
    exact hp.prime.irreducible.not_isSquare ⟨q, by rw [← e, sq]⟩
  · rw [normFormula, x, y] at n
    omega

/-- Step 2. -/
theorem step2 {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ z : G, Prime z ∧ (p : G) = z * star z ∧ N z = p ∧ ¬ Associated z (star z) := by
  have np : ¬ Prime (p : G) := fun a => by have := (integer hp).mp a; omega
  obtain ⟨z, hz, n, e⟩ := (alternatives hp).resolve_left np
  exact ⟨z, hz, e, n, not_associated hp h hz n⟩

/-- Step 3. -/
theorem step3 : (2 : G) = -i * (1 + i) ^ 2 ∧ (1 + i) ^ 2 = 2 * i ∧ N (1 + i) = 2 ∧
    Prime (1 + i : G) := by
  have n : N (1 + i) = 2 := by decide
  exact ⟨by decide, by decide, n, normPrime (by rw [n]; exact Nat.prime_two)⟩

/-- The list of part (d), for a choice of one factor `π p` for each `p ≡ 1` modulo `4`. -/
def InList (π : ℕ → G) (z : G) : Prop :=
  z = 1 + i ∨ (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ z = p) ∨
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (z = π p ∨ z = star (π p))

/-- The choices: `p = π π̄` with a Gaussian prime `π`. -/
def Choice (π : ℕ → G) : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → Prime (π p) ∧ (p : G) = π p * star (π p)

theorem norm_of_factor {p : ℕ} {z : G} (e : (p : G) = z * star z) : N z = p := by
  rw [← conjugate] at e
  exact_mod_cast e.symm

theorem mod_cases {p : ℕ} (hp : p.Prime) : p = 2 ∨ p % 4 = 3 ∨ p % 4 = 1 := by
  rcases hp.eq_two_or_odd with h | h <;> omega

section
variable {π : ℕ → G} (hπ : Choice π)
include hπ

/-- The members of the list are Gaussian primes. -/
theorem inList_prime {z : G} (h : InList π z) : Prime z := by
  rcases h with rfl | ⟨p, hp, h, rfl⟩ | ⟨p, hp, h, rfl | rfl⟩
  · exact step3.2.2.2
  · exact step1 hp h
  · exact (hπ p hp h).1
  · exact star_prime (hπ p hp h).1

/-- Step 4, first half: `ρ` divides a member of the list, and so is associated to it. -/
theorem step4_exists {ρ : G} (hρ : Prime ρ) {p : ℕ} (hp : p.Prime) (d : ρ ∣ (p : G)) :
    ∃ z, InList π z ∧ z ∣ (p : G) ∧ Associated ρ z := by
  obtain ⟨z, hz, zp, dz⟩ : ∃ z, InList π z ∧ z ∣ (p : G) ∧ ρ ∣ z := by
    rcases mod_cases hp with rfl | h | h
    · have e : ((2 : ℕ) : G) = -i * (1 + i) ^ 2 := by exact_mod_cast step3.1
      rw [e] at d ⊢
      have nu : ¬ ρ ∣ -i := fun a =>
        hρ.not_isUnit (isUnit_of_dvd_unit a (unit.mp (by decide)))
      exact ⟨1 + i, .inl rfl, (dvd_pow_self _ two_ne_zero).mul_left _,
        hρ.dvd_of_dvd_pow ((hρ.dvd_or_dvd d).resolve_left nu)⟩
    · exact ⟨p, .inr (.inl ⟨p, hp, h, rfl⟩), dvd_rfl, d⟩
    · have e := (hπ p hp h).2
      rw [e] at d ⊢
      rcases hρ.dvd_or_dvd d with d | d
      · exact ⟨_, .inr (.inr ⟨p, hp, h, .inl rfl⟩), dvd_mul_right _ _, d⟩
      · exact ⟨_, .inr (.inr ⟨p, hp, h, .inr rfl⟩), dvd_mul_left _ _, d⟩
  refine ⟨z, hz, zp, ?_⟩
  obtain ⟨ε, rfl⟩ := dz
  have u := ((inList_prime hπ hz).irreducible.isUnit_or_isUnit rfl).resolve_left hρ.not_isUnit
  exact (associated_mul_unit_right ρ ε u)

/-- Each member of the list with the prime number that it divides. -/
theorem below {z : G} (h : InList π z) : ∃ p : ℕ, p.Prime ∧ z ∣ (p : G) ∧
    (p = 2 ∧ z = 1 + i ∨ p % 4 = 3 ∧ z = p ∨ p % 4 = 1 ∧ (z = π p ∨ z = star (π p))) := by
  rcases h with rfl | ⟨p, hp, h, rfl⟩ | ⟨p, hp, h, a⟩
  · exact ⟨2, Nat.prime_two, ⟨1 - i, by decide⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨p, hp, dvd_rfl, .inr (.inl ⟨h, rfl⟩)⟩
  · refine ⟨p, hp, ?_, .inr (.inr ⟨h, a⟩)⟩
    rw [(hπ p hp h).2]
    rcases a with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _

/-- Step 4, second half: two different members of the list are not associated. -/
theorem step4_unique {z w : G} (hz : InList π z) (hw : InList π w) (a : Associated z w) :
    z = w := by
  obtain ⟨p, hp, dz, cz⟩ := below hπ hz
  obtain ⟨q, hq, dw, cw⟩ := below hπ hw
  obtain rfl : p = q := (onePrime (inList_prime hπ hz)).unique ⟨hp, dz⟩ ⟨hq, a.dvd.trans dw⟩
  rcases cz with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, cz⟩ <;> rcases cw with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', cw⟩ <;>
    try first | rfl | omega
  have no := not_associated hp h (hπ p hp h).1 (norm_of_factor (hπ p hp h).2)
  rcases cz with rfl | rfl <;> rcases cw with rfl | rfl
  · rfl
  · exact absurd a no
  · exact absurd a.symm no
  · rfl

/-- Step 4. -/
theorem step4 {ρ : G} (hρ : Prime ρ) : ∃! z, InList π z ∧ Associated ρ z := by
  obtain ⟨p, ⟨hp, d⟩, -⟩ := onePrime hρ
  obtain ⟨z, hz, -, a⟩ := step4_exists hπ hρ hp d
  exact ⟨z, ⟨hz, a⟩, fun w hw => step4_unique hπ hw.1 hz (hw.2.symm.trans a)⟩
end

/-- The Gaussian primes over `p = z z̄` are `z` and `z̄`, up to units. -/
theorem primes_over {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) {z ρ : G} (hz : Prime z)
    (e : (p : G) = z * star z) (hρ : Prime ρ) (d : ρ ∣ (p : G)) :
    Associated ρ z ∨ Associated ρ (star z) := by
  classical
  choose! π hπ using fun p (hp : p.Prime) (h : p % 4 = 1) => step2 hp h
  -- the choice in which `z` stands at the place `p`
  have ch : Choice (Function.update π p z) := by
    intro q hq hq'
    by_cases eq : q = p
    · subst eq; simpa using ⟨hz, e⟩
    · simpa [eq] using ⟨(hπ q hq hq').1, (hπ q hq hq').2.1⟩
  obtain ⟨w, hw, wp, a⟩ := step4_exists ch hρ hp d
  obtain ⟨q, hq, wq, c⟩ := below ch hw
  obtain rfl : p = q := (onePrime (inList_prime ch hw)).unique ⟨hp, wp⟩ ⟨hq, wq⟩
  rcases c with ⟨rfl, -⟩ | ⟨h', -⟩ | ⟨-, c⟩
  · omega
  · omega
  · rw [Function.update_self] at c
    exact c.imp (fun c => by rwa [c] at a) (fun c => by rwa [c] at a)

/-- Step 5. -/
theorem step5 {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) {x y u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (e : p = x ^ 2 + y ^ 2) (e' : p = u ^ 2 + v ^ 2) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  let z : G := ⟨x, y⟩
  let w : G := ⟨u, v⟩
  have nz : N z = p := by simp [normFormula, z, e]
  have nw : N w = p := by simp [normFormula, w, e']
  have hz : Prime z := normPrime (nz ▸ hp)
  have hw : Prime w := normPrime (nw ▸ hp)
  have fz : (p : G) = z * star z := by rw [← conjugate, nz]
  have fw : (p : G) = w * star w := by rw [← conjugate, nw]
  have key := primes_over hp h hz fz hw (fw ▸ dvd_mul_right _ _)
  rcases key with a | a <;> rcases (associated_iff _ _).mp a.symm with a | a | a | a <;>
    simp [Zsqrtd.ext_iff, z, w, i] at a <;> omega

/-- nt.whole.gaussian-table.proof: the parts (a) to (d), what associated means, and the sentence on
sums of two squares. -/
theorem gaussian_table :
    (∀ p : ℕ, p.Prime → p % 4 = 3 → Prime (p : G)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ z : G, Prime z ∧ (p : G) = z * star z ∧
      ¬ Associated z (star z) ∧ (p : ℤ) = z.re ^ 2 + z.im ^ 2) ∧
    ((2 : G) = -i * (1 + i) ^ 2 ∧ Prime (1 + i : G)) ∧
    (∀ π : ℕ → G, Choice π → (∀ z, InList π z → Prime z) ∧
      ∀ ρ : G, Prime ρ → ∃! z, InList π z ∧ Associated ρ z) ∧
    (∀ z w : G, Associated z w ↔ w = z ∨ w = -z ∨ w = i * z ∨ w = -i * z) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + y ^ 2) ∧
      ∀ x y u v : ℕ, 0 < x → 0 < y → 0 < u → 0 < v → p = x ^ 2 + y ^ 2 → p = u ^ 2 + v ^ 2 →
        (u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  refine ⟨fun _ => step1, fun p hp h => ?_, ⟨step3.1, step3.2.2.2⟩,
    fun π hπ => ⟨fun z => inList_prime hπ, fun ρ => step4 hπ⟩, associated_iff,
    fun p hp h => ⟨?_, fun x y u v _ _ hu hv => step5 hp h hu hv⟩⟩
  · obtain ⟨z, hz, e, n, no⟩ := step2 hp h
    refine ⟨z, hz, e, no, ?_⟩
    rw [← n, normFormula]; push_cast; simp
  · obtain ⟨z, -, -, n, -⟩ := step2 hp h
    rw [normFormula] at n
    refine ⟨_, _, Nat.pos_of_ne_zero fun a => ?_, Nat.pos_of_ne_zero fun a => ?_, n.symm⟩ <;>
      rw [a] at n <;> refine hp.prime.irreducible.not_isSquare ?_
    · exact ⟨z.im.natAbs, by rw [← n]; ring⟩
    · exact ⟨z.re.natAbs, by rw [← n]; ring⟩

end Arche.Lessons.First.W8Whole.GaussianTable
