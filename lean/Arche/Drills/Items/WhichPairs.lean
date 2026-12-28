import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichPairs

/-!
Certificates for the drills of `library/drills/dev.ring.factoring.quartic.which-pairs.yaml`.

`SplitsOver f` is the word *splits* of the drills: `f` is a product of two polynomials of positive
degree with coefficients in the field `K`.
-/

open Polynomial

/-! ### Splitting, and quartics without a term of degree three -/

/-- `f` is a product of two polynomials of positive degree with coefficients in `K`. -/
def SplitsOver {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∃ g h : K[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ f = g * h

/-- Over a field, irreducible means: of positive degree and not a product of two polynomials of
positive degree. -/
theorem irreducible_iff_not_splitsOver {K : Type*} [Field K] (f : K[X]) :
    Irreducible f ↔ 0 < f.natDegree ∧ ¬ SplitsOver f := by
  constructor
  · intro hf
    refine ⟨hf.natDegree_pos, ?_⟩
    rintro ⟨g, h, hg, hh, rfl⟩
    rcases hf.isUnit_or_isUnit rfl with hu | hu
    · exact hg.ne' (natDegree_eq_zero_of_isUnit hu)
    · exact hh.ne' (natDegree_eq_zero_of_isUnit hu)
  · rintro ⟨hd, hn⟩
    have h0 : f ≠ 0 := by
      rintro rfl
      simp at hd
    refine ⟨fun hu => hd.ne' (natDegree_eq_zero_of_isUnit hu), ?_⟩
    intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hgh, zero_mul])
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hgh, mul_zero])
    by_contra hu
    rw [not_or] at hu
    refine hn ⟨g, h, ?_, ?_, hgh⟩
    · by_contra hc
      exact hu.1 (isUnit_iff_degree_eq_zero.2
        (by rw [degree_eq_natDegree hg0, Nat.eq_zero_of_not_pos hc]; rfl))
    · by_contra hc
      exact hu.2 (isUnit_iff_degree_eq_zero.2
        (by rw [degree_eq_natDegree hh0, Nat.eq_zero_of_not_pos hc]; rfl))

/-- A polynomial of degree `2` or `3` without a root in the field does not split. -/
theorem not_splitsOver_of_no_root {K : Type*} [Field K] {f : K[X]}
    (hd : f.natDegree = 2 ∨ f.natDegree = 3) (hr : ∀ x : K, f.eval x ≠ 0) : ¬ SplitsOver f := by
  have h0 : f ≠ 0 := by
    rintro rfl
    simp at hd
  refine ((irreducible_iff_not_splitsOver f).1 ?_).2
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  simp [h0, hr]

/-- A polynomial with leading coefficient `1` and degree `2` is `X ^ 2 + u X + v`. -/
theorem monic_two {K : Type*} [Field K] {g : K[X]} (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have h2 : g.coeff 2 = 1 := by
    rw [← hd]
    exact hg
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2, map_one]
  ring

/-- Comparing coefficients: if `X ^ 4 + p X ^ 2 + q X + r` is a product of two polynomials of
positive degree with leading coefficient `1`, it has a root, or the factors are `X ^ 2 + u X + v`
and `X ^ 2 - u X + w` with `v + w - u ^ 2 = p`, `u (w - v) = q` and `v w = r`. -/
theorem monic_factors {K : Type*} [Field K] {p q r : K} {g h : K[X]} (hg : g.Monic)
    (hh : h.Monic) (hdg : 0 < g.natDegree) (hdh : 0 < h.natDegree)
    (e : X ^ 4 + C p * X ^ 2 + C q * X + C r = g * h) :
    (∃ t : K, t ^ 4 + p * t ^ 2 + q * t + r = 0) ∨
      ∃ u v w : K, g = X ^ 2 + C u * X + C v ∧ h = X ^ 2 - C u * X + C w ∧
        v + w - u ^ 2 = p ∧ u * (w - v) = q ∧ v * w = r := by
  have hd : (X ^ 4 + C p * X ^ 2 + C q * X + C r : K[X]).natDegree = 4 := by compute_degree!
  rw [e, hg.natDegree_mul hh] at hd
  have root : ∀ k : K[X], k.natDegree = 1 → k ∣ g * h →
      ∃ t : K, t ^ 4 + p * t ^ 2 + q * t + r = 0 := by
    intro k hk hdvd
    have hk' : k.degree = 1 := by
      rw [degree_eq_natDegree (by rintro rfl; simp at hk), hk]
      rfl
    obtain ⟨t, ht⟩ := exists_root_of_degree_eq_one hk'
    refine ⟨t, ?_⟩
    have := ht.dvd hdvd
    rw [← e] at this
    simpa [IsRoot] using this
  by_cases h1 : g.natDegree = 1
  · exact Or.inl (root g h1 (dvd_mul_right _ _))
  by_cases h2 : h.natDegree = 1
  · exact Or.inl (root h h2 (dvd_mul_left _ _))
  right
  have eg := monic_two hg (by omega)
  have eh := monic_two hh (by omega)
  generalize g.coeff 1 = u at eg
  generalize g.coeff 0 = v at eg
  generalize h.coeff 1 = u' at eh
  generalize h.coeff 0 = w at eh
  have e' : (X ^ 4 + C p * X ^ 2 + C q * X + C r : K[X]) =
      X ^ 4 + C (u + u') * X ^ 3 + C (v + w + u * u') * X ^ 2 + C (u * w + u' * v) * X
        + C (v * w) := by
    rw [e, eg, eh]
    simp only [map_add, map_mul]
    ring
  have coeffs : ∀ a b c d : K, (X ^ 4 + C p * X ^ 2 + C q * X + C r : K[X]) =
      X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d → 0 = a ∧ p = b ∧ q = c ∧ r = d := by
    intro a b c d hk
    have c3 := congrArg (fun k : K[X] => k.coeff 3) hk
    have c2 := congrArg (fun k : K[X] => k.coeff 2) hk
    have c1 := congrArg (fun k : K[X] => k.coeff 1) hk
    have c0 := congrArg (fun k : K[X] => k.coeff 0) hk
    simp [coeff_X, coeff_C, coeff_X_pow] at c3 c2 c1 c0
    exact ⟨c3, c2, c1, c0⟩
  obtain ⟨c3, c2, c1, c0⟩ := coeffs _ _ _ _ e'
  have hu : u' = -u := by linear_combination -c3
  subst hu
  refine ⟨u, v, w, eg, ?_, ?_, ?_, c0.symm⟩
  · rw [eh, map_neg]
    ring
  · linear_combination -c2
  · linear_combination -c1

/-- The same without the condition on the leading coefficients, and with the converse. -/
theorem splitsOver_quartic {K : Type*} [Field K] (p q r : K) :
    SplitsOver (X ^ 4 + C p * X ^ 2 + C q * X + C r) ↔
      (∃ t : K, t ^ 4 + p * t ^ 2 + q * t + r = 0) ∨
        ∃ u v w : K, v + w - u ^ 2 = p ∧ u * (w - v) = q ∧ v * w = r := by
  constructor
  · rintro ⟨g, h, hg, hh, e⟩
    have hm : (X ^ 4 + C p * X ^ 2 + C q * X + C r : K[X]).Monic := by monicity!
    have hab : g.leadingCoeff * h.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← e]
      exact hm
    have hg0 : g.leadingCoeff ≠ 0 := left_ne_zero_of_mul_eq_one hab
    have hh0 : h.leadingCoeff ≠ 0 := right_ne_zero_of_mul_eq_one hab
    have hab' : (C g.leadingCoeff * C h.leadingCoeff : K[X]) = 1 := by
      rw [← C_mul, hab, C_1]
    have mg : (C h.leadingCoeff * g).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm, hab]
    have mh : (C g.leadingCoeff * h).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hab]
    rcases monic_factors mg mh (by rwa [natDegree_C_mul hh0]) (by rwa [natDegree_C_mul hg0])
      (by rw [e]; linear_combination (-g * h) * hab') with h1 | ⟨u, v, w, -, -, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨u, v, w, h1⟩
  · rintro (⟨t, ht⟩ | ⟨u, v, w, rfl, rfl, rfl⟩)
    · refine ⟨X - C t, X ^ 3 + C t * X ^ 2 + C (t ^ 2 + p) * X + C (t ^ 3 + p * t + q),
        by simp, ?_, ?_⟩
      · rw [show (X ^ 3 + C t * X ^ 2 + C (t ^ 2 + p) * X + C (t ^ 3 + p * t + q) :
          K[X]).natDegree = 3 by compute_degree!]
        norm_num
      · have hr : r = -(t ^ 4 + p * t ^ 2 + q * t) := by linear_combination ht
        rw [hr]
        simp only [map_add, map_mul, map_neg, map_pow]
        ring
    · refine ⟨X ^ 2 + C u * X + C v, X ^ 2 - C u * X + C w, ?_, ?_, ?_⟩
      · rw [show (X ^ 2 + C u * X + C v : K[X]).natDegree = 2 by compute_degree!]
        norm_num
      · rw [show (X ^ 2 - C u * X + C w : K[X]).natDegree = 2 by compute_degree!]
        norm_num
      · simp only [map_add, map_mul, map_sub, map_pow]
        ring

/-- Over every field `K`, `X ^ 4 + c` splits exactly if `c = -s ^ 2` or `c = 4 b ^ 4` for some
`s` or `b` in `K`. -/
theorem splitsOver_iff {K : Type*} [Field K] (c : K) :
    SplitsOver (X ^ 4 + C c) ↔ (∃ s : K, c = -s ^ 2) ∨ ∃ b : K, c = 4 * b ^ 4 := by
  have e : (X ^ 4 + C c : K[X]) = X ^ 4 + C 0 * X ^ 2 + C 0 * X + C c := by simp
  rw [e, splitsOver_quartic]
  constructor
  · rintro (⟨t, ht⟩ | ⟨u, v, w, h2, h1, h0⟩)
    · exact Or.inl ⟨t ^ 2, by linear_combination ht⟩
    · rcases mul_eq_zero.1 h1 with hu | hu
      · subst hu
        exact Or.inl ⟨v, by linear_combination -h0 + v * h2⟩
      · have hw : w = v := by linear_combination hu
        subst hw
        have h2' : 2 * w = u ^ 2 := by linear_combination h2
        by_cases hu0 : u = 0
        · subst hu0
          exact Or.inl ⟨w, by linear_combination -h0 + w * h2'⟩
        · have h20 : (2 : K) ≠ 0 := by
            intro h
            rw [h, zero_mul] at h2'
            exact hu0 (pow_eq_zero_iff two_ne_zero |>.1 h2'.symm)
          refine Or.inr ⟨u / 2, ?_⟩
          have hw : w = u ^ 2 / 2 := by
            field_simp
            linear_combination h2'
          rw [← h0, hw]
          field_simp
          ring
  · rintro (⟨s, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inr ⟨0, -s, s, by ring, by ring, by ring⟩
    · exact Or.inr ⟨-(2 * b), 2 * b ^ 2, 2 * b ^ 2, by ring, by ring, by ring⟩

/-- Over every field `K`, `X ^ 4 + 1` splits exactly if `-1`, `2` or `-2` is a square in `K`. -/
theorem splitsOver_one_iff {K : Type*} [Field K] :
    SplitsOver (X ^ 4 + 1 : K[X]) ↔ IsSquare (-1 : K) ∨ IsSquare (2 : K) ∨ IsSquare (-2 : K) := by
  rw [← C_1, splitsOver_iff]
  constructor
  · rintro (⟨s, hs⟩ | ⟨b, hb⟩)
    · exact Or.inl ⟨s, by linear_combination -hs⟩
    · -- `(2 b ^ 2 - 1) (2 b ^ 2 + 1) = 0`, and `b` is not zero
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp at hb
      have h : (2 * b ^ 2 - 1) * (2 * b ^ 2 + 1) = 0 := by linear_combination -hb
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inr (Or.inl ⟨2 * b, by linear_combination -2 * h⟩)
      · exact Or.inr (Or.inr ⟨2 * b, by linear_combination -2 * h⟩)
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩)
    · exact Or.inl ⟨s, by linear_combination -hs⟩
    · by_cases h2 : (2 : K) = 0
      · exact Or.inl ⟨1, by linear_combination h2⟩
      · refine Or.inr ⟨s / 2, ?_⟩
        field_simp
        linear_combination 4 * (2 + s * s) * hs
    · by_cases h2 : (2 : K) = 0
      · exact Or.inl ⟨1, by linear_combination h2⟩
      · refine Or.inr ⟨s / 2, ?_⟩
        field_simp
        linear_combination 4 * (-2 + s * s) * hs

/-! ### The fields of the numbers `x + y √d` -/

/-- The field `ℚ(√d)`: all numbers `x + y s` with rational `x` and `y`, where `s` is a square root
of the rational number `d` in a field `L` that contains the rational numbers. -/
def quad {L : Type*} [Field L] [CharZero L] (s : L) (d : ℚ) (hs : s ^ 2 = d) : Subfield L where
  carrier := {z | ∃ x y : ℚ, z = x + y * s}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x * x' + d * (y * y'), x * y' + y * x', by
      push_cast; linear_combination (y * y' : L) * hs⟩
  inv_mem' := by
    rintro _ ⟨x, y, rfl⟩
    change ∃ x' y' : ℚ, _
    by_cases h0 : (x + y * s : L) = 0
    · exact ⟨0, 0, by rw [h0]; simp⟩
    by_cases hn : x ^ 2 - d * y ^ 2 = 0
    · have hn' : (x ^ 2 - d * y ^ 2 : L) = 0 := by exact_mod_cast hn
      have h : (x + y * s : L) * (x - y * s) = 0 := by
        linear_combination hn' - (y : L) ^ 2 * hs
      have h' := (mul_eq_zero.1 h).resolve_left h0
      refine ⟨(2 * x)⁻¹, 0, ?_⟩
      rw [show (x + y * s : L) = 2 * x by linear_combination -h']
      push_cast
      ring
    · have hn' : (x ^ 2 - d * y ^ 2 : L) ≠ 0 := by exact_mod_cast hn
      refine ⟨x / (x ^ 2 - d * y ^ 2), -y / (x ^ 2 - d * y ^ 2), ?_⟩
      push_cast
      refine inv_eq_of_mul_eq_one_right ?_
      rw [show (x + y * s : L) * (x / (x ^ 2 - d * y ^ 2) + -y / (x ^ 2 - d * y ^ 2) * s) =
        (x ^ 2 - y ^ 2 * s ^ 2) / (x ^ 2 - d * y ^ 2) by ring, div_eq_one_iff_eq hn']
      linear_combination -(y : L) ^ 2 * hs

/-- A square root `s` of `d` lies in `ℚ(√d)`. -/
theorem self_mem_quad {L : Type*} [Field L] [CharZero L] (s : L) (d : ℚ) (hs : s ^ 2 = d) :
    s ∈ quad s d hs := ⟨0, 1, by simp⟩

/-- If `d` is not a square in `ℚ`, a rational number `n` that is a square in `ℚ(√d)` is a square
in `ℚ`, or `d n` is one. -/
theorem isSquare_of_quad {L : Type*} [Field L] [CharZero L] (s : L) (d : ℚ) (hs : s ^ 2 = d)
    (hd : ¬ IsSquare d) (n : ℚ) (h : ∃ z ∈ quad s d hs, z ^ 2 = n) :
    IsSquare n ∨ IsSquare (d * n) := by
  obtain ⟨_, ⟨x, y, rfl⟩, h⟩ := h
  have h1 : (x ^ 2 + d * y ^ 2 + 2 * x * y * s : L) = n := by
    linear_combination h - (y : L) ^ 2 * hs
  by_cases hxy : x * y = 0
  · have hxy' : (x * y : L) = 0 := by exact_mod_cast hxy
    have h2 : (x ^ 2 + d * y ^ 2 : L) = n := by linear_combination h1 - 2 * s * hxy'
    have h3 : x ^ 2 + d * y ^ 2 = n := by exact_mod_cast h2
    rcases mul_eq_zero.1 hxy with rfl | rfl
    · exact Or.inr ⟨d * y, by linear_combination -d * h3⟩
    · exact Or.inl ⟨x, by linear_combination -h3⟩
  · exfalso
    refine hd ⟨(n - x ^ 2 - d * y ^ 2) / (2 * (x * y)), ?_⟩
    have hxy' : (x * y : L) ≠ 0 := by exact_mod_cast hxy
    have h2 : s = ((n - x ^ 2 - d * y ^ 2) / (2 * (x * y)) : L) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hxy')]
      linear_combination h1
    have h3 : (d : L) = ((n - x ^ 2 - d * y ^ 2) / (2 * (x * y)) : L) *
        ((n - x ^ 2 - d * y ^ 2) / (2 * (x * y)) : L) := by
      rw [← h2, ← hs, sq]
    exact_mod_cast h3

/-! ### Group the roots -/

/-- `two-equal-ends`: for whole numbers `a, b, c, d > 0` the two equations hold exactly for `a = 4`,
`b = 8`, `c = 6`, `d = 18`. The right side is `(X ^ 2 + b) ^ 2 - a ^ 2 X ^ 2`. -/
theorem two_equal_ends :
    (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      (((X ^ 4 + 64 : ℤ[X]) = (X ^ 2 - C (a : ℤ) * X + C (b : ℤ)) *
            (X ^ 2 + C (a : ℤ) * X + C (b : ℤ)) ∧
          (X ^ 4 + 324 : ℤ[X]) = (X ^ 2 - C (c : ℤ) * X + C (d : ℤ)) *
            (X ^ 2 + C (c : ℤ) * X + C (d : ℤ))) ↔
        a = 4 ∧ b = 8 ∧ c = 6 ∧ d = 18)) ∧
    ∀ a b : ℤ, ((X ^ 2 - C a * X + C b) * (X ^ 2 + C a * X + C b) : ℤ[X]) =
      (X ^ 2 + C b) ^ 2 - C a ^ 2 * X ^ 2 := by
  refine ⟨fun a b c d ha hb hc hd => ⟨?_, ?_⟩, fun a b => by ring⟩
  · rintro ⟨h, h'⟩
    have e0 := congrArg (eval 0) h
    have e1 := congrArg (eval 1) h
    have e0' := congrArg (eval 0) h'
    have e1' := congrArg (eval 1) h'
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_ofNat] at e0 e1 e0' e1'
    have hb' : (b : ℤ) = 8 := by nlinarith
    have hd' : (d : ℤ) = 18 := by nlinarith
    rw [hb'] at e1
    rw [hd'] at e1'
    have ha' : (a : ℤ) = 4 := by nlinarith
    have hc' : (c : ℤ) = 6 := by nlinarith
    exact ⟨by exact_mod_cast ha', by exact_mod_cast hb', by exact_mod_cast hc',
      by exact_mod_cast hd'⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    constructor
    · simp only [Nat.cast_ofNat, C_ofNat]
      ring
    · simp only [Nat.cast_ofNat, C_ofNat]
      ring

/-- The product of the factors `X - r`, one for each number `r` in the list, has rational
coefficients. -/
def HasRationalProduct (l : List ℂ) : Prop :=
  ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = (l.map fun r => X - C r).prod

/-- `which-groups`: the roots of `(X ^ 2 + 1)(X ^ 2 - 2)` are the four different numbers `i`, `-i`,
`√2` and `-√2`. The product of the `X - r` has rational coefficients for `i, -i`, for `√2, -√2` and
for all four. It does not for `i, √2`, where the coefficient at `X` is `-(i + √2)`, and not for
`i, -i, √2`, where the sum is `√2`. -/
theorem which_groups :
    ({z : ℂ | (z ^ 2 + 1) * (z ^ 2 - 2) = 0} =
      {Complex.I, -Complex.I, ((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)}) ∧
    ([Complex.I, -Complex.I, ((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)].Nodup) ∧
    HasRationalProduct [Complex.I, -Complex.I] ∧
    HasRationalProduct [((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)] ∧
    ¬ HasRationalProduct [Complex.I, ((√2 : ℝ) : ℂ)] ∧
    ¬ HasRationalProduct [Complex.I, -Complex.I, ((√2 : ℝ) : ℂ)] ∧
    HasRationalProduct [Complex.I, -Complex.I, ((√2 : ℝ) : ℂ), -((√2 : ℝ) : ℂ)] ∧
    (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 + 1 ∧
    (X - C ((√2 : ℝ) : ℂ)) * (X - C (-((√2 : ℝ) : ℂ))) = X ^ 2 - 2 ∧
    ((X - C Complex.I) * (X - C ((√2 : ℝ) : ℂ))).coeff 1 = -(Complex.I + (√2 : ℝ)) ∧
    (¬ ∃ q : ℚ, Complex.I + (√2 : ℝ) = q) ∧
    Complex.I + -Complex.I + (√2 : ℝ) = (√2 : ℝ) ∧ (¬ ∃ q : ℚ, ((√2 : ℝ) : ℂ) = q) := by
  have hI := Complex.I_sq
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have p2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have n1 : ¬ ∃ q : ℚ, Complex.I + (√2 : ℝ) = q := by
    rintro ⟨q, hq⟩
    simpa using congrArg Complex.im hq
  have n2 : ¬ ∃ q : ℚ, ((√2 : ℝ) : ℂ) = q := by
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by exact_mod_cast hq.symm⟩
  have e1 : (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 + 1 := by
    have : (C Complex.I ^ 2 : ℂ[X]) = -1 := by rw [← C_pow, hI, C_neg, C_1]
    rw [C_neg]
    linear_combination -this
  have e2 : (X - C ((√2 : ℝ) : ℂ)) * (X - C (-((√2 : ℝ) : ℂ))) = X ^ 2 - 2 := by
    have : (C ((√2 : ℝ) : ℂ) ^ 2 : ℂ[X]) = 2 := by rw [← C_pow, hs, C_ofNat]
    rw [C_neg]
    linear_combination -this
  have m1 : ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = X ^ 2 + 1 := by simp
  have m2 : ((X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ ℂ)) = X ^ 2 - 2 := by simp
  have k1 : ((X - C Complex.I) * (X - C ((√2 : ℝ) : ℂ))).coeff 1 = -(Complex.I + (√2 : ℝ)) := by
    rw [show (X - C Complex.I) * (X - C ((√2 : ℝ) : ℂ)) =
      X ^ 2 + C (-(Complex.I + (√2 : ℝ))) * X + C (Complex.I * (√2 : ℝ)) by
        simp only [map_add, map_mul, map_neg]
        ring]
    generalize -(Complex.I + (√2 : ℝ)) = a
    generalize Complex.I * (√2 : ℝ) = b
    simp [coeff_X_pow, coeff_C]
  refine ⟨?_, ?_, ⟨X ^ 2 + 1, by simpa [m1] using e1.symm⟩,
    ⟨X ^ 2 - 2, by simpa [m2] using e2.symm⟩, ?_, ?_,
    ⟨(X ^ 2 + 1) * (X ^ 2 - 2), ?_⟩, e1, e2, k1, n1, by ring, n2⟩
  · ext z
    change (z ^ 2 + 1) * (z ^ 2 - 2) = 0 ↔ z = _ ∨ z = _ ∨ z = _ ∨ z = _
    rw [show (z ^ 2 + 1) * (z ^ 2 - 2) = (z - Complex.I) * ((z - -Complex.I) *
      ((z - (√2 : ℝ)) * (z - -((√2 : ℝ) : ℂ)))) by
        linear_combination (z ^ 2 - ((√2 : ℝ) : ℂ) ^ 2) * hI + (z ^ 2 + 1) * hs,
      mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [sub_eq_zero]
  · have p3 : ¬ (√2 : ℝ) = -√2 := by
      intro h
      exact p2 (by linarith)
    simp [Complex.ext_iff, p2, p3]
    norm_num
  · rintro ⟨p, hp⟩
    refine n1 ⟨-p.coeff 1, ?_⟩
    have := congrArg (fun k : ℂ[X] => k.coeff 1) hp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, coeff_map,
      k1] at this
    push_cast
    rw [← neg_eq_iff_eq_neg, ← this]
    simp
  · rintro ⟨p, hp⟩
    refine n2 ⟨-p.coeff 2, ?_⟩
    have := congrArg (fun k : ℂ[X] => k.coeff 2) hp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, coeff_map] at this
    rw [← mul_assoc, e1, show (X ^ 2 + 1) * (X - C ((√2 : ℝ) : ℂ)) =
      X ^ 3 + C (-((√2 : ℝ) : ℂ)) * X ^ 2 + X + C (-((√2 : ℝ) : ℂ)) by
        rw [C_neg]
        ring] at this
    generalize hc : -((√2 : ℝ) : ℂ) = c at this
    simp [coeff_X_pow, coeff_X] at this
    push_cast
    rw [← neg_eq_iff_eq_neg, hc, ← this]
  · rw [Polynomial.map_mul, m1, m2, ← e1, ← e2]
    simp [mul_assoc]

/-- `split-over-rationals`: `X ^ 4 + 4`, `X ^ 4 - 4` and `X ^ 3 - X ^ 2 + X - 1` split over the
rational numbers, with the factors of the explanation. `X ^ 2 - 2`, `X ^ 3 - 2` and `X ^ 4 + 1` do
not split. The first two have no rational root. For two different roots of `X ^ 4 + 1` in the complex
numbers the sum and the product are never both rational. -/
theorem split_over_rationals :
    ¬ SplitsOver (X ^ 2 - 2 : ℚ[X]) ∧ ¬ SplitsOver (X ^ 3 - 2 : ℚ[X]) ∧
    SplitsOver (X ^ 4 + 4 : ℚ[X]) ∧ SplitsOver (X ^ 4 - 4 : ℚ[X]) ∧
    ¬ SplitsOver (X ^ 4 + 1 : ℚ[X]) ∧ SplitsOver (X ^ 3 - X ^ 2 + X - 1 : ℚ[X]) ∧
    (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) ∧
    (X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) ∧
    (X ^ 3 - X ^ 2 + X - 1 : ℚ[X]) = (X - 1) * (X ^ 2 + 1) ∧
    (∀ x : ℚ, x ^ 2 - 2 ≠ 0) ∧ (∀ x : ℚ, x ^ 3 - 2 ≠ 0) ∧
    ({z : ℂ | z ^ 4 + 1 = 0} = {(1 + Complex.I) / (√2 : ℝ), (1 - Complex.I) / (√2 : ℝ),
      (-1 + Complex.I) / (√2 : ℝ), (-1 - Complex.I) / (√2 : ℝ)}) ∧
    (∀ r s : ℂ, r ^ 4 + 1 = 0 → s ^ 4 + 1 = 0 → r ≠ s →
      ¬ ((∃ a : ℚ, r + s = a) ∧ ∃ b : ℚ, r * s = b)) := by
  have r2 : ∀ x : ℚ, x ^ 2 - 2 ≠ 0 := by
    intro x hx
    have : ¬ IsSquare (2 : ℚ) := by norm_num
    exact this ⟨x, by linear_combination -hx⟩
  have r3 : ∀ x : ℚ, x ^ 3 - 2 ≠ 0 := by
    intro x hx
    have hx' : (x : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by
      have : x ^ 3 = 2 := by linear_combination hx
      exact_mod_cast this
    refine irrational_nrt_of_notint_nrt 3 2 hx' ?_ (by norm_num) ⟨x, rfl⟩
    rintro ⟨y, hy⟩
    rw [hy] at hx'
    have h : y ^ 3 = 2 := by exact_mod_cast hx'
    have h1 : 1 < y := by
      by_contra hc
      nlinarith [sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]
    nlinarith [sq_nonneg y, sq_nonneg (y - 1)]
  have e4 : (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by ring
  have e4' : (X ^ 4 - 4 : ℚ[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) := by ring
  have e3 : (X ^ 3 - X ^ 2 + X - 1 : ℚ[X]) = (X - 1) * (X ^ 2 + 1) := by ring
  refine ⟨?_, ?_, ⟨_, _, ?_, ?_, e4⟩, ⟨_, _, ?_, ?_, e4'⟩, ?_, ⟨_, _, ?_, ?_, e3⟩, e4, e4', e3,
    r2, r3, ?_, ?_⟩
  · exact not_splitsOver_of_no_root (Or.inl (by compute_degree!)) (by simpa using r2)
  · exact not_splitsOver_of_no_root (Or.inr (by compute_degree!)) (by simpa using r3)
  · rw [show (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 by compute_degree!]; norm_num
  · rw [show (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 by compute_degree!]; norm_num
  · rw [show (X ^ 2 - 2 : ℚ[X]).natDegree = 2 by compute_degree!]; norm_num
  · rw [show (X ^ 2 + 2 : ℚ[X]).natDegree = 2 by compute_degree!]; norm_num
  · rw [splitsOver_one_iff]
    norm_num
  · rw [show (X - 1 : ℚ[X]).natDegree = 1 by compute_degree!]; norm_num
  · rw [show (X ^ 2 + 1 : ℚ[X]).natDegree = 2 by compute_degree!]; norm_num
  · have hI := Complex.I_sq
    have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
      intro h
      rw [h] at hs
      norm_num at hs
    ext z
    change z ^ 4 + 1 = 0 ↔ z = _ ∨ z = _ ∨ z = _ ∨ z = _
    simp only [eq_div_iff hs0]
    have e : 4 * (z ^ 4 + 1) = (z * (√2 : ℝ) - (1 + Complex.I)) * ((z * (√2 : ℝ) - (1 - Complex.I)) *
        ((z * (√2 : ℝ) - (-1 + Complex.I)) * (z * (√2 : ℝ) - (-1 - Complex.I)))) := by
      linear_combination (2 * (z * (√2 : ℝ)) ^ 2 - Complex.I ^ 2 + 3) * hI -
        z ^ 4 * (((√2 : ℝ) : ℂ) ^ 2 + 2) * hs
    have e' : z ^ 4 + 1 = 0 ↔ 4 * (z ^ 4 + 1) = 0 := by simp
    rw [e', e, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [sub_eq_zero]
  · rintro r s hr hs hne ⟨⟨a, ha⟩, b, hb⟩
    have hrs : r - s ≠ 0 := sub_ne_zero.2 hne
    -- `X ^ 4 + 1` leaves no remainder on division by `X ^ 2 - a X + b`
    have h1 : (a ^ 3 - 2 * a * b : ℂ) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left hrs
      rw [← ha, ← hb]
      linear_combination hr - hs
    have h2 : (a ^ 2 * b - b ^ 2 - 1 : ℂ) = 0 := by
      have : (a ^ 2 * b - b ^ 2 - 1 : ℂ) = (a ^ 3 - 2 * a * b) * r - (r ^ 4 + 1) := by
        rw [← ha, ← hb]
        ring
      rw [this, h1, hr]
      ring
    have h1' : a * (a ^ 2 - 2 * b) = 0 := by
      have : a ^ 3 - 2 * a * b = 0 := by exact_mod_cast h1
      linear_combination this
    have h2' : a ^ 2 * b - b ^ 2 - 1 = 0 := by exact_mod_cast h2
    rcases mul_eq_zero.1 h1' with h | h
    · subst h
      nlinarith [sq_nonneg b]
    · have hb1 : (b - 1) * (b + 1) = 0 := by linear_combination h2' - b * h
      rcases mul_eq_zero.1 hb1 with hb1 | hb1
      · exact r2 a (by linear_combination h + 2 * hb1)
      · nlinarith [sq_nonneg a]

/-! ### Another field, another answer -/

/-- The remainders modulo `5` form a field. -/
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `which-constants`: over the field with `5` elements `X ^ 4 + c` splits for `c = 1` and `c = 4`
and not for `c = 2` and `c = 3`. Also the two factorisations of the explanation, the squares, the
values of `b ^ 4`, and the rule over every field. -/
theorem which_constants :
    (SplitsOver (X ^ 4 + C 1 : (ZMod 5)[X]) ∧ ¬ SplitsOver (X ^ 4 + C 2 : (ZMod 5)[X]) ∧
      ¬ SplitsOver (X ^ 4 + C 3 : (ZMod 5)[X]) ∧ SplitsOver (X ^ 4 + C 4 : (ZMod 5)[X])) ∧
    ((X ^ 4 + 1 : (ZMod 5)[X]) = X ^ 4 - 4 ∧
      (X ^ 4 + 1 : (ZMod 5)[X]) = (X ^ 2 - 2) * (X ^ 2 + 2)) ∧
    ((X ^ 4 + 4 : (ZMod 5)[X]) = X ^ 4 - 1 ∧
      (X ^ 4 + 4 : (ZMod 5)[X]) = (X ^ 2 - 1) * (X ^ 2 + 1)) ∧
    (∀ x : ZMod 5, IsSquare x ↔ x = 0 ∨ x = 1 ∨ x = 4) ∧
    ((-2 : ZMod 5) = 3 ∧ (-3 : ZMod 5) = 2) ∧
    (∀ b : ZMod 5, (b ^ 4 = 0 ∨ b ^ 4 = 1) ∧ (4 * b ^ 4 = 0 ∨ 4 * b ^ 4 = 4)) ∧
    (∀ (K : Type*) [Field K] (c : K), SplitsOver (X ^ 4 + C c) ↔
      IsSquare (-c) ∨ ∃ b : K, c = 4 * b ^ 4) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  refine ⟨?_, ⟨by linear_combination h5, by linear_combination h5⟩,
    ⟨by linear_combination h5, by linear_combination h5⟩, by decide, by decide, by decide, ?_⟩
  · simp only [splitsOver_iff]
    decide
  · intro K _ c
    rw [splitsOver_iff]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨s, rfl⟩
      exact ⟨s, by ring⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by linear_combination -hs⟩

/-- `which-fields`: `X ^ 4 + 1` splits over `ℚ(√2)`, over `ℚ(√-1)`, over the real and over the
complex numbers. It does not split over `ℚ` and not over `ℚ(√3)`. Here `s` is any complex number
with `s ^ 2 = d`, and `quad s d _` is the field of the numbers `x + y s` with rational `x` and `y`.
Also: the two factorisations of the explanation over every field, the rule over every field, and
that none of `-1`, `2`, `-2` is a square in `ℚ` or in `ℚ(√3)`. -/
theorem which_fields :
    ¬ SplitsOver (X ^ 4 + 1 : ℚ[X]) ∧
    (∀ (s : ℂ) (hs : s ^ 2 = ((2 : ℚ) : ℂ)), SplitsOver (X ^ 4 + 1 : (quad s 2 hs)[X])) ∧
    (∀ (s : ℂ) (hs : s ^ 2 = ((-1 : ℚ) : ℂ)), SplitsOver (X ^ 4 + 1 : (quad s (-1) hs)[X])) ∧
    SplitsOver (X ^ 4 + 1 : ℝ[X]) ∧
    (∀ (s : ℂ) (hs : s ^ 2 = ((3 : ℚ) : ℂ)), ¬ SplitsOver (X ^ 4 + 1 : (quad s 3 hs)[X])) ∧
    SplitsOver (X ^ 4 + 1 : ℂ[X]) ∧
    (∀ (K : Type*) [Field K],
      (∀ s : K, s ^ 2 = 2 → (X ^ 4 + 1 : K[X]) = (X ^ 2 - C s * X + 1) * (X ^ 2 + C s * X + 1)) ∧
      (∀ i : K, i ^ 2 = -1 → (X ^ 4 + 1 : K[X]) = (X ^ 2 - C i) * (X ^ 2 + C i)) ∧
      (SplitsOver (X ^ 4 + 1 : K[X]) ↔
        IsSquare (-1 : K) ∨ IsSquare (2 : K) ∨ IsSquare (-2 : K))) ∧
    (¬ IsSquare (-1 : ℚ) ∧ ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-2 : ℚ)) ∧
    (∀ (s : ℂ) (hs : s ^ 2 = ((3 : ℚ) : ℂ)), ¬ IsSquare (-1 : quad s 3 hs) ∧
      ¬ IsSquare (2 : quad s 3 hs) ∧ ¬ IsSquare (-2 : quad s 3 hs)) := by
  have q : ¬ IsSquare (-1 : ℚ) ∧ ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (-2 : ℚ) := by norm_num
  have q3 : ∀ (s : ℂ) (hs : s ^ 2 = ((3 : ℚ) : ℂ)), ¬ IsSquare (-1 : quad s 3 hs) ∧
      ¬ IsSquare (2 : quad s 3 hs) ∧ ¬ IsSquare (-2 : quad s 3 hs) := by
    intro s hs
    have h3 : ¬ IsSquare (3 : ℚ) := by norm_num
    refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨z, hz⟩
    · have hz' : (z : ℂ) * z = -1 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad s 3 hs h3 (-1) ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this
    · have hz' : (z : ℂ) * z = 2 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad s 3 hs h3 2 ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this
    · have hz' : (z : ℂ) * z = -2 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad s 3 hs h3 (-2) ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, q, q3⟩
  · rw [splitsOver_one_iff]
    tauto
  · intro s hs
    refine splitsOver_one_iff.2 (Or.inr (Or.inl ⟨⟨s, self_mem_quad _ _ _⟩, Subtype.ext ?_⟩))
    change (2 : ℂ) = s * s
    rw [← sq, hs]
    norm_num
  · intro s hs
    refine splitsOver_one_iff.2 (Or.inl ⟨⟨s, self_mem_quad _ _ _⟩, Subtype.ext ?_⟩)
    change (-1 : ℂ) = s * s
    rw [← sq, hs]
    norm_num
  · exact splitsOver_one_iff.2 (Or.inr (Or.inl ⟨√2, (Real.mul_self_sqrt (by norm_num)).symm⟩))
  · intro s hs
    rw [splitsOver_one_iff]
    have := q3 s hs
    tauto
  · exact splitsOver_one_iff.2 (Or.inl ⟨Complex.I, Complex.I_mul_I.symm⟩)
  · intro K _
    refine ⟨?_, ?_, splitsOver_one_iff⟩
    · intro s hs
      have : (C s ^ 2 : K[X]) = 2 := by rw [← C_pow, hs, C_ofNat]
      linear_combination X ^ 2 * this
    · intro i hi
      have : (C i ^ 2 : K[X]) = -1 := by rw [← C_pow, hi, C_neg, C_1]
      linear_combination this

/-- `f` has no root in the field `K`. -/
def NoRoot {K : Type*} [Field K] (f : K[X]) : Prop := ∀ x : K, f.eval x ≠ 0

/-- `no-root-and-split`: over the field with two elements `X ^ 4 + X ^ 2 + 1` and
`X ^ 5 + X ^ 4 + 1` have no root and split. `X ^ 4 + X + 1`, `X ^ 2 + X + 1` and `X ^ 3 + X + 1` have
no root and do not split. `X ^ 4 + 1` splits and has the root `1`. Also the two factorisations of the
explanation, the root test in degree `2` and `3`, and that `X ^ 2 + X + 1` is the only polynomial of
degree `2` without a root and has another square than `X ^ 4 + X + 1`. -/
theorem no_root_and_split :
    (NoRoot (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) ∧ SplitsOver (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X])) ∧
    (NoRoot (X ^ 4 + X + 1 : (ZMod 2)[X]) ∧ ¬ SplitsOver (X ^ 4 + X + 1 : (ZMod 2)[X])) ∧
    (NoRoot (X ^ 2 + X + 1 : (ZMod 2)[X]) ∧ ¬ SplitsOver (X ^ 2 + X + 1 : (ZMod 2)[X])) ∧
    (NoRoot (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧ ¬ SplitsOver (X ^ 3 + X + 1 : (ZMod 2)[X])) ∧
    ((X ^ 4 + 1 : (ZMod 2)[X]).eval 1 = 0 ∧ ¬ NoRoot (X ^ 4 + 1 : (ZMod 2)[X]) ∧
      SplitsOver (X ^ 4 + 1 : (ZMod 2)[X])) ∧
    (NoRoot (X ^ 5 + X ^ 4 + 1 : (ZMod 2)[X]) ∧ SplitsOver (X ^ 5 + X ^ 4 + 1 : (ZMod 2)[X])) ∧
    ((X ^ 2 + X + 1) ^ 2 = (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      (X ^ 2 + X + 1) * (X ^ 3 + X + 1) = (X ^ 5 + X ^ 4 + 1 : (ZMod 2)[X])) ∧
    (∀ (K : Type*) [Field K] (f : K[X]), f.natDegree = 2 ∨ f.natDegree = 3 → NoRoot f →
      ¬ SplitsOver f) ∧
    (∀ g : (ZMod 2)[X], g.natDegree = 2 → NoRoot g → g = X ^ 2 + X + 1) ∧
    (X ^ 2 + X + 1) ^ 2 ≠ (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have d2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have d3 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  have e1 : (X ^ 2 + X + 1) ^ 2 = (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) := by
    linear_combination (X ^ 3 + X ^ 2 + X) * h2
  have e2 : (X ^ 2 + X + 1) * (X ^ 3 + X + 1) = (X ^ 5 + X ^ 4 + 1 : (ZMod 2)[X]) := by
    linear_combination (X ^ 3 + X ^ 2 + X) * h2
  have n1 : NoRoot (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) := by
    simp only [NoRoot, eval_add, eval_pow, eval_X, eval_one]; decide
  have n2 : NoRoot (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
    simp only [NoRoot, eval_add, eval_pow, eval_X, eval_one]; decide
  have n3 : NoRoot (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
    simp only [NoRoot, eval_add, eval_pow, eval_X, eval_one]; decide
  have n4 : NoRoot (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
    simp only [NoRoot, eval_add, eval_pow, eval_X, eval_one]; decide
  have n6 : NoRoot (X ^ 5 + X ^ 4 + 1 : (ZMod 2)[X]) := by
    simp only [NoRoot, eval_add, eval_pow, eval_X, eval_one]; decide
  have r5 : (X ^ 4 + 1 : (ZMod 2)[X]).eval 1 = 0 := by
    simp only [eval_add, eval_pow, eval_X, eval_one]; decide
  refine ⟨⟨n1, _, _, ?_, ?_, e1.symm.trans (sq _)⟩, ⟨n2, ?_⟩,
    ⟨n3, not_splitsOver_of_no_root (Or.inl d2) n3⟩, ⟨n4, not_splitsOver_of_no_root (Or.inr d3) n4⟩,
    ⟨r5, fun h => h 1 r5, ?_⟩, ⟨n6, _, _, ?_, ?_, e2.symm⟩, ⟨e1, e2⟩,
    fun K _ f hf hr => not_splitsOver_of_no_root hf hr, ?_, ?_⟩
  · omega
  · omega
  · have e : (X ^ 4 + X + 1 : (ZMod 2)[X]) = X ^ 4 + C 0 * X ^ 2 + C 1 * X + C 1 := by simp
    rw [e, splitsOver_quartic]
    decide
  · rw [splitsOver_one_iff]
    decide
  · omega
  · omega
  · intro g hg hr
    have hm : g.Monic := by
      have h0 : g.leadingCoeff ≠ 0 := by
        rw [Ne, leadingCoeff_eq_zero]
        rintro rfl
        simp at hg
      revert h0
      rw [Monic]
      generalize g.leadingCoeff = a
      revert a
      decide
    have e := monic_two hm hg
    generalize g.coeff 1 = u at e
    generalize g.coeff 0 = v at e
    have h0 := hr 0
    have h1 := hr 1
    rw [e] at h0 h1
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0 h1
    have key : ∀ u v : ZMod 2, 0 ^ 2 + u * 0 + v ≠ 0 → 1 ^ 2 + u * 1 + v ≠ 0 → u = 1 ∧ v = 1 := by
      decide
    obtain ⟨rfl, rfl⟩ := key u v h0 h1
    rw [e, C_1, one_mul]
  · rw [e1]
    intro h
    have := congrArg (fun k : (ZMod 2)[X] => k.coeff 1) h
    simp [coeff_X, coeff_one] at this

end Arche.Drills.Items.WhichPairs
