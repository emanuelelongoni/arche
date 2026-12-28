import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim8

open Polynomial

/-!
Certificate for the claim `m8` of `dev.ring.factoring.quartic.which-pairs`, stated in the problem
"Four roots on a line".
-/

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

/-- Over a field in which `2` is not `0`, `X ^ 4 - 10 X ^ 2 + 1` splits exactly if `2`, `3` or `6`
is a square: each of them belongs to one way to join the roots to pairs. -/
theorem splitsOver_ten_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    SplitsOver (X ^ 4 - 10 * X ^ 2 + 1 : K[X]) ↔
      IsSquare (2 : K) ∨ IsSquare (3 : K) ∨ IsSquare (6 : K) := by
  have e : (X ^ 4 - 10 * X ^ 2 + 1 : K[X]) = X ^ 4 + C (-10) * X ^ 2 + C 0 * X + C 1 := by
    rw [C_neg, C_ofNat, C_0, C_1]
    ring
  rw [e, splitsOver_quartic]
  constructor
  · rintro (⟨t, ht⟩ | ⟨u, v, w, h, h1, h0⟩)
    · refine Or.inr (Or.inr ⟨(t ^ 2 - 5) / 2, ?_⟩)
      field_simp
      linear_combination -ht
    · rcases mul_eq_zero.1 h1 with hu | hu
      · subst hu
        refine Or.inr (Or.inr ⟨(v + 5) / 2, ?_⟩)
        field_simp
        linear_combination h0 - v * h
      · obtain rfl : w = v := by linear_combination hu
        have hw : (w - 1) * (w + 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.1 hw with hw | hw
        · refine Or.inr (Or.inl ⟨u / 2, ?_⟩)
          field_simp
          linear_combination h - 2 * hw
        · refine Or.inl ⟨u / 2, ?_⟩
          field_simp
          linear_combination h - 2 * hw
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩)
    · exact Or.inr ⟨2 * s, -1, -1, by linear_combination 4 * hs, by ring, by ring⟩
    · exact Or.inr ⟨2 * s, 1, 1, by linear_combination 4 * hs, by ring, by ring⟩
    · exact Or.inr ⟨0, -5 - 2 * s, -5 + 2 * s, by ring, by ring, by linear_combination 4 * hs⟩

/-- `X ^ 4 - 10 X ^ 2 + 1` is irreducible over a field if it does not split there. -/
theorem irreducible_ten {K : Type*} [Field K] (h : ¬ SplitsOver (X ^ 4 - 10 * X ^ 2 + 1 : K[X])) :
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : K[X]) := by
  rw [irreducible_iff_not_splitsOver]
  refine ⟨?_, h⟩
  rw [show (X ^ 4 - 10 * X ^ 2 + 1 : K[X]).natDegree = 4 by compute_degree!]
  norm_num

/-- The square of `√2` is `2`. -/
theorem sq_two : √2 ^ 2 = ((2 : ℚ) : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The square of `√3` is `3`. -/
theorem sq_three : √3 ^ 2 = ((3 : ℚ) : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The square of `√5` is `5`. -/
theorem sq_five : √5 ^ 2 = ((5 : ℚ) : ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The claim `m8`. The real solutions of `x ^ 4 - 10 x ^ 2 + 1 = 0` are
the four different numbers `±√2 ± √3`, and the polynomial is the product of the four factors
`X - r`. The three ways to join them to pairs give three factorisations. The polynomial is
irreducible over `ℚ`. It is a product of two polynomials of degree `2` over `ℚ(√2)` and over
`ℚ(√3)`, and these are the first and the second of the three factorisations. It is irreducible over
`ℚ(√5)`. Here `ℚ(√d)` is the field `quad √d d _` of all real numbers `x + y √d` with rational `x`
and `y`. -/
theorem certificate :
    ({x : ℝ | x ^ 4 - 10 * x ^ 2 + 1 = 0} = {√2 + √3, √2 - √3, -√2 + √3, -√2 - √3}) ∧
    ([√2 + √3, √2 - √3, -√2 + √3, -√2 - √3].Nodup) ∧
    (X ^ 4 - 10 * X ^ 2 + 1 : ℝ[X]) =
      (X - C (√2 + √3)) * (X - C (√2 - √3)) * (X - C (-√2 + √3)) * (X - C (-√2 - √3)) ∧
    ((X ^ 4 - 10 * X ^ 2 + 1 : ℝ[X]) =
        (X ^ 2 - C (2 * √2) * X - 1) * (X ^ 2 + C (2 * √2) * X - 1) ∧
      (X ^ 4 - 10 * X ^ 2 + 1 : ℝ[X]) =
        (X ^ 2 - C (2 * √3) * X + 1) * (X ^ 2 + C (2 * √3) * X + 1) ∧
      (X ^ 4 - 10 * X ^ 2 + 1 : ℝ[X]) =
        (X ^ 2 - 5 - C (2 * √6)) * (X ^ 2 - 5 + C (2 * √6))) ∧
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) ∧
    (∃ g h : (quad √2 2 sq_two)[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 - 10 * X ^ 2 + 1 = g * h ∧
      g.map (quad √2 2 sq_two).subtype = X ^ 2 - C (2 * √2) * X - 1 ∧
      h.map (quad √2 2 sq_two).subtype = X ^ 2 + C (2 * √2) * X - 1) ∧
    (∃ g h : (quad √3 3 sq_three)[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 - 10 * X ^ 2 + 1 = g * h ∧
      g.map (quad √3 3 sq_three).subtype = X ^ 2 - C (2 * √3) * X + 1 ∧
      h.map (quad √3 3 sq_three).subtype = X ^ 2 + C (2 * √3) * X + 1) ∧
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : (quad √5 5 sq_five)[X]) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have c2 : (C √2 ^ 2 : ℝ[X]) = 2 := by rw [← C_pow, h2, C_ofNat]
  have c3 : (C √3 ^ 2 : ℝ[X]) = 3 := by rw [← C_pow, h3, C_ofNat]
  have c6 : (C √6 ^ 2 : ℝ[X]) = 6 := by rw [← C_pow, h6, C_ofNat]
  have ct : (C 2 : ℝ[X]) = 2 := C_ofNat 2
  have p2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have p3 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have prod : (X ^ 4 - 10 * X ^ 2 + 1 : ℝ[X]) =
      (X - C (√2 + √3)) * (X - C (√2 - √3)) * (X - C (-√2 + √3)) * (X - C (-√2 - √3)) := by
    simp only [map_add, map_sub, map_neg]
    linear_combination (2 * X ^ 2 - C √2 ^ 2 + 2 * C √3 ^ 2 - 2) * c2 +
      (2 * X ^ 2 - C √3 ^ 2 + 1) * c3
  refine ⟨?_, ?_, prod, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext x
    have e := congrArg (eval x) prod
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at e
    change x ^ 4 - 10 * x ^ 2 + 1 = 0 ↔ x = _ ∨ x = _ ∨ x = _ ∨ x = _
    rw [e, mul_eq_zero, mul_eq_zero, mul_eq_zero]
    simp only [sub_eq_zero, or_assoc]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> linarith
  · simp only [map_mul, ct]
    linear_combination 4 * X ^ 2 * c2
  · simp only [map_mul, ct]
    linear_combination 4 * X ^ 2 * c3
  · simp only [map_mul, ct]
    linear_combination 4 * c6
  · refine irreducible_ten ?_
    rw [splitsOver_ten_iff (by norm_num)]
    norm_num
  · let s : quad √2 2 sq_two := ⟨√2, self_mem_quad _ _ _⟩
    have hs : s ^ 2 = 2 := Subtype.ext h2
    have cs : (C s ^ 2 : (quad √2 2 sq_two)[X]) = 2 := by rw [← C_pow, hs, C_ofNat]
    have cs' : (C 2 : (quad √2 2 sq_two)[X]) = 2 := C_ofNat 2
    refine ⟨X ^ 2 - C (2 * s) * X - 1, X ^ 2 + C (2 * s) * X - 1, by compute_degree!,
      by compute_degree!, ?_, ?_, ?_⟩
    · simp only [map_mul, cs']
      linear_combination 4 * X ^ 2 * cs
    · simp [s]
      rfl
    · simp [s]
      rfl
  · let s : quad √3 3 sq_three := ⟨√3, self_mem_quad _ _ _⟩
    have hs : s ^ 2 = 3 := Subtype.ext h3
    have cs : (C s ^ 2 : (quad √3 3 sq_three)[X]) = 3 := by rw [← C_pow, hs, C_ofNat]
    have cs' : (C 2 : (quad √3 3 sq_three)[X]) = 2 := C_ofNat 2
    refine ⟨X ^ 2 - C (2 * s) * X + 1, X ^ 2 + C (2 * s) * X + 1, by compute_degree!,
      by compute_degree!, ?_, ?_, ?_⟩
    · simp only [map_mul, cs']
      linear_combination 4 * X ^ 2 * cs
    · simp [s]
      rfl
    · simp [s]
      rfl
  · refine irreducible_ten ?_
    rw [splitsOver_ten_iff two_ne_zero]
    have h5 : ¬ IsSquare (5 : ℚ) := by norm_num
    rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩)
    · have hz' : (z : ℝ) * z = 2 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad √5 5 sq_five h5 2 ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this
    · have hz' : (z : ℝ) * z = 3 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad √5 5 sq_five h5 3 ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this
    · have hz' : (z : ℝ) * z = 6 := (congrArg Subtype.val hz).symm
      have := isSquare_of_quad √5 5 sq_five h5 6 ⟨z, z.2, by rw [sq, hz']; norm_num⟩
      norm_num at this

end Arche.Developments.WhichPairs.Claim8
