import Arche.Developments.ThreeBooks.Claim2

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim3

open Arche.Lessons.RealLine.Unique (Complete Laws unique)

/-!
Certificate for the claim `m3` of `dev.set.numbers.unique.three-books`, stated in the sections "The
dictionary" and "Nobody mentioned the order". That there is exactly one bijection that respects sums
and products (`Laws`), and that it keeps the order, is the certificate of `ana.line.unique`. Here it
is shown that this bijection is the dictionary of the page.
-/

universe u v

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Type v} [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- The fractions below `x`, taken in `L`. -/
def Below (L : Type v) [Field L] (x : K) : Set L := {y | ∃ r : ℚ, (r : K) < x ∧ y = r}

/-- `φ x` is the supremum in `L` of the fractions below `x`. -/
def Dictionary (φ : K → L) : Prop := ∀ x, IsLUB (Below L x) (φ x)

theorem dense (hK : Complete K) {x y : K} (h : x < y) : ∃ r : ℚ, x < r ∧ (r : K) < y := by
  have : Archimedean K := archimedean_iff_nat_lt.2 (Claim2.large hK)
  exact exists_rat_btwn h

/-- A number is known by the fractions below it. -/
theorem ext_below (hK : Complete K) {x y : K} (h : ∀ r : ℚ, (r : K) < x ↔ (r : K) < y) : x = y := by
  rcases lt_trichotomy x y with l | e | l
  · obtain ⟨r, h1, h2⟩ := dense hK l
    exact absurd ((h r).2 h2) h1.asymm
  · exact e
  · obtain ⟨r, h1, h2⟩ := dense hK l
    exact absurd ((h r).1 h2) h1.asymm

/-- The line of the page from which everything else is read off. -/
theorem same_below (hK : Complete K) {φ : K → L} (hφ : Dictionary φ) (x : K) (r : ℚ) :
    (r : K) < x ↔ (r : L) < φ x := by
  constructor
  · intro h
    obtain ⟨r', h1, h2⟩ := dense hK h
    exact (Rat.cast_lt.2 (Rat.cast_lt.1 h1)).trans_le ((hφ x).1 ⟨r', h2, rfl⟩)
  · intro h
    by_contra! hr
    refine h.not_ge ((hφ x).2 ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact Rat.cast_le.2 (Rat.cast_le.1 (hs.le.trans hr))

theorem dictionary_exists (hK : Complete K) (hL : Complete L) : ∃ φ : K → L, Dictionary φ := by
  have h (x : K) : ∃ s, IsLUB (Below L x) s := by
    obtain ⟨q, -, hq⟩ := dense hK (sub_one_lt x)
    obtain ⟨r, hr, -⟩ := dense hK (lt_add_one x)
    refine hL _ ⟨q, q, hq, rfl⟩ ⟨r, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Rat.cast_le.2 (Rat.cast_le.1 (hs.trans hr).le)
  choose φ hφ using h
  exact ⟨φ, hφ⟩

/-- Every bijection that respects sums and products is the dictionary: it keeps the order and leaves
the fractions as they are, so `θ x` has the same fractions below it as `x`. -/
theorem laws_eq (hK : Complete K) (hL : Complete L) {φ θ : K → L} (hφ : Dictionary φ)
    (hθ : Laws θ) : θ = φ := by
  have mono := (unique hK hL).2 θ hθ
  let e : K ≃+* L := ⟨Equiv.ofBijective θ hθ.1, hθ.2.2, hθ.2.1⟩
  have fixQ (r : ℚ) : θ r = r := map_ratCast e r
  funext x
  refine ext_below hL fun r => ?_
  rw [← same_below hK hφ, ← fixQ r, mono.lt_iff_lt]

theorem sum_below (hK : Complete K) (x y : K) (r : ℚ) :
    (r : K) < x + y ↔ ∃ s t : ℚ, r = s + t ∧ (s : K) < x ∧ (t : K) < y := by
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := dense hK (sub_lt_iff_lt_add.2 h)
    exact ⟨s, r - s, by ring, h2, by push_cast; linarith⟩
  · rintro ⟨s, t, rfl, hs, ht⟩
    push_cast
    exact add_lt_add hs ht

theorem prod_below (hK : Complete K) {x y : K} (hy : 0 < y) {r : ℚ} (hr : 0 < r) :
    (r : K) < x * y ↔ ∃ s t : ℚ, r = s * t ∧ 0 < s ∧ 0 < t ∧ (s : K) < x ∧ (t : K) < y := by
  have hr' : (0 : K) < r := Rat.cast_pos.2 hr
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := dense hK ((div_lt_iff₀ hy).2 h)
    have sp : (0 : K) < s := (div_pos hr' hy).trans h1
    have sq : 0 < s := Rat.cast_pos.1 sp
    refine ⟨s, r / s, by field_simp, sq, div_pos hr sq, h2, ?_⟩
    rw [Rat.cast_div, div_lt_iff₀ sp, mul_comm]
    exact (div_lt_iff₀ hy).1 h1
  · rintro ⟨s, t, rfl, hs, ht, h1, h2⟩
    push_cast
    exact mul_lt_mul'' h1 h2 (Rat.cast_pos.2 hs).le (Rat.cast_pos.2 ht).le

theorem pos_iff_sq (hK : Complete K) (x : K) : 0 < x ↔ ∃ z : K, z ≠ 0 ∧ x = z ^ 2 := by
  constructor
  · intro h
    obtain ⟨z, ⟨-, hz⟩, -⟩ := Claim2.root hK x h.le
    exact ⟨z, by rintro rfl; simp [← hz] at h, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact sq_pos_of_ne_zero hz

/-- The claim `m3`. -/
theorem certificate (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : Type v) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    -- in both every nonempty set with an upper bound has a least upper bound
    (hK : ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s)
    (hL : ∀ S : Set L, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    -- between two elements there is a fraction, and an element is known by the fractions below it
    (∀ x y : K, x < y → ∃ r : ℚ, x < r ∧ (r : K) < y) ∧
    (∀ x y : K, (∀ r : ℚ, (r : K) < x ↔ (r : K) < y) → x = y) ∧
    -- the suprema `φ x` of the fractions below `x` exist in `L`, and for them:
    (∃ φ : K → L, ∀ x, IsLUB {y : L | ∃ r : ℚ, (r : K) < x ∧ y = r} (φ x)) ∧
    (∀ φ : K → L, (∀ x, IsLUB {y : L | ∃ r : ℚ, (r : K) < x ∧ y = r} (φ x)) →
      (∀ (x : K) (r : ℚ), (r : K) < x ↔ (r : L) < φ x) ∧
      Function.Bijective φ ∧
      (∀ x y, x < y ↔ φ x < φ y) ∧
      (∀ x y, φ (x + y) = φ x + φ y) ∧
      (∀ x y, φ (x * y) = φ x * φ y) ∧
      -- every bijection that respects sums and products is `φ`; the order is not mentioned
      ∀ θ : K → L, Function.Bijective θ → (∀ x y, θ (x + y) = θ x + θ y) →
        (∀ x y, θ (x * y) = θ x * θ y) → θ = φ) ∧
    -- the fractions below a sum, and the positive fractions below a product of positive elements
    (∀ (x y : K) (r : ℚ), (r : K) < x + y ↔ ∃ s t : ℚ, r = s + t ∧ (s : K) < x ∧ (t : K) < y) ∧
    (∀ (x y : K) (r : ℚ), 0 < x → 0 < y → 0 < r →
      ((r : K) < x * y ↔ ∃ s t : ℚ, r = s * t ∧ 0 < s ∧ 0 < t ∧ (s : K) < x ∧ (t : K) < y)) ∧
    -- positive means to be the square of something that is not `0`
    ∀ x : K, 0 < x ↔ ∃ z : K, z ≠ 0 ∧ x = z ^ 2 := by
  refine ⟨fun x y => dense hK, fun x y => ext_below hK, dictionary_exists hK hL, fun φ hφ => ?_,
    sum_below hK, fun x y r _ hy hr => prod_below hK hy hr, pos_iff_sq hK⟩
  obtain ⟨⟨f, hf, -⟩, mono⟩ := unique hK hL
  obtain rfl : f = φ := laws_eq hK hL hφ hf
  exact ⟨same_below hK hφ, hf.1, fun x y => (mono f hf).lt_iff_lt.symm, hf.2.1, hf.2.2,
    fun θ h1 h2 h3 => laws_eq hK hL hφ ⟨h1, h2, h3⟩⟩

end Arche.Developments.ThreeBooks.Claim3
