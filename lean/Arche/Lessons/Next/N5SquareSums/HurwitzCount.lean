import Arche.Lessons.Next.N5SquareSums.FourSquaresByPairing
import Arche.Lessons.Quaternions.HurwitzFourSquares
import Mathlib

/-! The number of Hurwitz quaternions with a given norm. -/

namespace Arche.Lessons.Next.N5SquareSums.HurwitzCount

open Quaternion FourSquaresByPairing

noncomputable section

/-- The Hurwitz quaternions: all four coordinates are integers, or all are halves of odd integers. -/
def Hur (x : ℍ) : Prop :=
  (∃ a b c d : ℤ, x = ⟨a, b, c, d⟩) ∨
  ∃ a b c d : ℤ, (Odd a ∧ Odd b ∧ Odd c ∧ Odd d) ∧ x = ⟨a/2, b/2, c/2, d/2⟩

/-- The description by the basis `(1+i+j+k)/2, i, j, k`. -/
lemma hur_iff (x : ℍ) : Hur x ↔ Quaternions.HurwitzFourSquares.H x := by
  constructor
  · rintro (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, rfl⟩)
    · exact Quaternions.HurwitzFourSquares.integral a b c d
    · obtain ⟨s, hs⟩ := (hb.sub_odd ha).two_dvd
      obtain ⟨t, ht⟩ := (hc.sub_odd ha).two_dvd
      obtain ⟨r, hr⟩ := (hd.sub_odd ha).two_dvd
      obtain rfl : b = a + 2*s := by omega
      obtain rfl : c = a + 2*t := by omega
      obtain rfl : d = a + 2*r := by omega
      refine ⟨a, s, t, r, ?_⟩
      ext <;> push_cast <;> ring
  · rintro ⟨a, b, c, d, rfl⟩
    rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
    · refine Or.inl ⟨k, k+b, k+c, k+d, ?_⟩
      ext <;> push_cast <;> ring
    · refine Or.inr ⟨2*k+1, 2*k+1+2*b, 2*k+1+2*c, 2*k+1+2*d, ⟨⟨k, rfl⟩, ⟨k+b, by ring⟩,
        ⟨k+c, by ring⟩, ⟨k+d, by ring⟩⟩, ?_⟩
      ext <;> push_cast <;> ring

/-- `𝓗` is a ring; the products are what is needed here. -/
lemma hur_mul {x y : ℍ} (hx : Hur x) (hy : Hur y) : Hur (x*y) :=
  (hur_iff _).mpr (Quaternions.HurwitzFourSquares.mulH ((hur_iff _).mp hx) ((hur_iff _).mp hy))

lemma hur_star {x : ℍ} (hx : Hur x) : Hur (star x) :=
  (hur_iff _).mpr (Quaternions.HurwitzFourSquares.starH ((hur_iff _).mp hx))

lemma hur_one : Hur 1 := Or.inl ⟨1, 0, 0, 0, by ext <;> simp⟩

/-- The elements of `𝓗` with the norm `n`. -/
abbrev Norm (n : ℕ) : Type := {q : ℍ // Hur q ∧ normSq q = n}

/-- Half of a quadruple with the sum `4n`. -/
def half (n : ℕ) (v : Quads (4*n)) : Norm n :=
  ⟨⟨v.1.1/2, v.1.2.1/2, v.1.2.2.1/2, v.1.2.2.2/2⟩, by
    have h := v.2
    push_cast at h
    constructor
    · -- a sum of four squares that is divisible by `4` has `0` or `4` odd terms
      have a := sq_mod v.1.1
      have b := sq_mod v.1.2.1
      have c := sq_mod v.1.2.2.1
      have d := sq_mod v.1.2.2.2
      have : (v.1.1 % 2 = 1 ∧ v.1.2.1 % 2 = 1 ∧ v.1.2.2.1 % 2 = 1 ∧ v.1.2.2.2 % 2 = 1) ∨
          (v.1.1 % 2 = 0 ∧ v.1.2.1 % 2 = 0 ∧ v.1.2.2.1 % 2 = 0 ∧ v.1.2.2.2 % 2 = 0) := by omega
      rcases this with o | e
      · exact Or.inr ⟨_, _, _, _, by simpa only [Int.odd_iff] using o, rfl⟩
      · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero e.1
        obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero e.2.1
        obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero e.2.2.1
        obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero e.2.2.2
        refine Or.inl ⟨a, b, c, d, ?_⟩
        rw [ha, hb, hc, hd]
        ext <;> push_cast <;> ring
    · have h' : (v.1.1:ℝ)^2 + (v.1.2.1:ℝ)^2 + (v.1.2.2.1:ℝ)^2 + (v.1.2.2.2:ℝ)^2 = 4*n := by
        exact_mod_cast h
      rw [normSq_def']
      dsimp only
      linarith⟩

/-- Step 1. Doubling: the elements of the norm `n` correspond to the quadruples with the sum `4n`. -/
theorem doubling (n : ℕ) : Function.Bijective (half n) := by
  constructor
  · intro v w h
    have h := congrArg Subtype.val h
    have a := congrArg QuaternionAlgebra.re h
    have b := congrArg QuaternionAlgebra.imI h
    have c := congrArg QuaternionAlgebra.imJ h
    have d := congrArg QuaternionAlgebra.imK h
    simp only [half] at a b c d
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> apply Int.cast_injective (α := ℝ) <;>
      linarith
  · rintro ⟨q, hq, hn⟩
    -- the coordinates of `2q` are integers
    have int : ∃ a b c d : ℤ, q = ⟨a/2, b/2, c/2, d/2⟩ := by
      rcases hq with ⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, -, rfl⟩
      · refine ⟨2*a, 2*b, 2*c, 2*d, ?_⟩
        ext <;> push_cast <;> ring
      · exact ⟨a, b, c, d, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := int
    refine ⟨⟨(a, b, c, d), ?_⟩, Subtype.ext rfl⟩
    rw [normSq_def'] at hn
    dsimp only at hn
    have : (a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 + (d:ℝ)^2 = 4*n := by linarith
    push_cast
    exact_mod_cast this

/-- Step 2. `r₄(4n) = 24σ(u)`. -/
theorem number {n u : ℕ} (hn : 1 ≤ n) (hu : IsGreatest {d | d ∣ n ∧ Odd d} u) :
    r4 (4*n) = 24 * ∑ d ∈ u.divisors, d := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have e : u = m := le_antisymm
    (Nat.le_of_dvd hm.pos
      ((Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hu.1.2)).dvd_mul_left.mp hu.1.1))
    (hu.2 ⟨dvd_mul_left _ _, hm⟩)
  subst e
  rw [(fourSquares _ (by omega)).2, show 4*(2^k*u) = 2^(k+1+1)*u by ring,
    divisors_even (Nat.odd_iff.mp hm)]
  ring

/-- (a) There are `24σ(u)` elements of the norm `n`. -/
theorem count {n u : ℕ} (hn : 1 ≤ n) (hu : IsGreatest {d | d ∣ n ∧ Odd d} u) :
    Nat.card (Norm n) = 24 * ∑ d ∈ u.divisors, d := by
  rw [← number hn hu]
  exact (Nat.card_congr (Equiv.ofBijective _ (doubling n))).symm

/-- An inverse of `ε` with `N(ε) = 1` is its conjugate. -/
lemma star_mul_self' {ε : ℍ} (h : normSq ε = 1) : star ε * ε = 1 := by
  rw [Quaternion.star_mul_self, h, coe_one]

/-- Being left associated, on `𝓗`, is an equivalence relation. -/
def leftAssociated : Setoid {q : ℍ // Hur q} where
  r δ δ' := ∃ ε, Hur ε ∧ normSq ε = 1 ∧ δ'.1 = ε * δ.1
  iseqv :=
    { refl := fun δ => ⟨1, hur_one, by simp, by simp⟩
      symm := by
        rintro δ δ' ⟨ε, h, n, e⟩
        exact ⟨star ε, hur_star h, by rw [normSq_star, n],
          by rw [e, ← mul_assoc, star_mul_self' n, one_mul]⟩
      trans := by
        rintro a b c ⟨ε, h, n, e⟩ ⟨ε', h', n', e'⟩
        exact ⟨ε'*ε, hur_mul h' h, by rw [map_mul, n, n', one_mul],
          by rw [e', e, mul_assoc]⟩ }

/-- The classes of left associated elements with the norm `n`. -/
def Classes (n : ℕ) : Set (Quotient leftAssociated) :=
  {c | ∃ δ : {q : ℍ // Hur q}, Quotient.mk leftAssociated δ = c ∧ normSq δ.1 = n}

lemma norm_class {δ δ' : {q : ℍ // Hur q}} (h : leftAssociated.r δ δ') :
    normSq δ'.1 = normSq δ.1 := by
  obtain ⟨ε, -, n, e⟩ := h
  rw [e, map_mul, n, one_mul]

lemma out_norm {n : ℕ} (c : Classes n) : normSq c.1.out.1 = n := by
  obtain ⟨c, δ, rfl, h⟩ := c
  exact (norm_class (Quotient.exact (Quotient.out_eq (Quotient.mk leftAssociated δ)))).symm.trans h

/-- The products `εδ`, where `δ` runs through representatives of the classes. -/
def product (n : ℕ) (x : Norm 1 × Classes n) : Norm n :=
  ⟨x.1.1 * x.2.1.out.1, hur_mul x.1.2.1 x.2.1.out.2, by
    rw [map_mul, x.1.2.2, out_norm, Nat.cast_one, one_mul]⟩

/-- Step 3. If `δ ≠ 0`, the products `εδ` are different, and they are the whole class. -/
theorem product_bijective {n : ℕ} (hn : 1 ≤ n) : Function.Bijective (product n) := by
  constructor
  · rintro ⟨ε, c⟩ ⟨ε', c'⟩ h
    have h : ε.1 * c.1.out.1 = ε'.1 * c'.1.out.1 := congrArg Subtype.val h
    have cc : c = c' := by
      apply Subtype.ext
      have one (ε : Norm 1) : normSq ε.1 = 1 := by simpa using ε.2.2
      have a : leftAssociated.r c.1.out ⟨ε.1*c.1.out.1, hur_mul ε.2.1 c.1.out.2⟩ :=
        ⟨ε.1, ε.2.1, one ε, rfl⟩
      have b : leftAssociated.r c'.1.out ⟨ε.1*c.1.out.1, hur_mul ε.2.1 c.1.out.2⟩ :=
        ⟨ε'.1, ε'.2.1, one ε', h⟩
      rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]
      exact Quotient.sound (leftAssociated.trans a (leftAssociated.symm b))
    subst cc
    have ne : c.1.out.1 ≠ 0 := by
      intro z
      have := out_norm c
      rw [z, map_zero] at this
      have : n = 0 := by exact_mod_cast this.symm
      omega
    rw [Prod.mk.injEq]
    exact ⟨Subtype.ext (mul_right_cancel₀ ne h), rfl⟩
  · rintro ⟨δ, hδ, h⟩
    let c : Classes n := ⟨Quotient.mk leftAssociated ⟨δ, hδ⟩, ⟨δ, hδ⟩, rfl, h⟩
    obtain ⟨ε, a, b, e⟩ := Quotient.exact (Quotient.out_eq c.1)
    exact ⟨(⟨ε, a, by simpa using b⟩, c), Subtype.ext e.symm⟩

/-- x.nt.counting-squares.hurwitz-count.solution. (a) If `u` is the largest odd divisor of `n ≥ 1`,
then `𝓗` has exactly `24σ(u)` elements with the norm `n`. (b) For an odd prime `p` there are `p + 1`
classes of left associated elements with the norm `p`. -/
theorem hurwitzCount :
    (∀ n u : ℕ, 1 ≤ n → IsGreatest {d | d ∣ n ∧ Odd d} u →
      Nat.card {q : ℍ // Hur q ∧ normSq q = n} = 24 * ∑ d ∈ u.divisors, d) ∧
    (∀ p : ℕ, p.Prime → Odd p → (Classes p).ncard = p + 1) := by
  refine ⟨fun n u hn hu => count hn hu, fun p hp odd => ?_⟩
  have h1 : Nat.card (Norm 1) = 24 := by
    rw [count le_rfl (u := 1) ⟨⟨dvd_rfl, odd_one⟩, fun d hd => Nat.le_of_dvd one_pos hd.1⟩]
    decide
  have h2 : Nat.card (Norm p) = 24*(p+1) := by
    rw [count hp.one_lt.le (u := p) ⟨⟨dvd_rfl, odd⟩, fun d hd => Nat.le_of_dvd hp.pos hd.1⟩,
      hp.sum_divisors]
  have := Nat.card_congr (Equiv.ofBijective _ (product_bijective hp.one_lt.le))
  rw [Nat.card_prod, h1, h2, Nat.card_coe_set_eq] at this
  omega

end

end Arche.Lessons.Next.N5SquareSums.HurwitzCount
