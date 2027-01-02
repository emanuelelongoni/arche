import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim6

open Polynomial

/-!
Certificate for the claim `m6` of `dev.ring.factoring.quartic.which-pairs`, stated in
the section "One polynomial, two fields, from memory".
-/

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

/-- The claim `m6`. If `X ^ 4 + 1 = g h` with real polynomials of positive degree and leading
coefficient `1`, then `g` and `h` are `X ^ 2 - √2 X + 1` and `X ^ 2 + √2 X + 1` in some order. And
these two are such factors. -/
theorem certificate (g h : ℝ[X]) :
    (g.Monic ∧ h.Monic ∧ 0 < g.natDegree ∧ 0 < h.natDegree ∧ X ^ 4 + 1 = g * h) ↔
      (g = X ^ 2 - C √2 * X + 1 ∧ h = X ^ 2 + C √2 * X + 1) ∨
      (g = X ^ 2 + C √2 * X + 1 ∧ h = X ^ 2 - C √2 * X + 1) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have c2 : (C √2 ^ 2 : ℝ[X]) = 2 := by rw [← C_pow, h2, C_ofNat]
  constructor
  · rintro ⟨mg, mh, dg, dh, e⟩
    rcases monic_factors (p := 0) (q := 0) (r := 1) mg mh dg dh (by simpa using e) with
      ⟨t, ht⟩ | ⟨u, v, w, rfl, rfl, e2, e1, e0⟩
    · nlinarith [sq_nonneg (t ^ 2)]
    · rcases mul_eq_zero.1 e1 with hu | hu
      · subst hu
        obtain rfl : w = -v := by linarith
        nlinarith [sq_nonneg v]
      · have hw : w = v := by linarith
        subst hw
        have hw1 : w = 1 := by nlinarith [sq_nonneg u]
        subst hw1
        have : (u - √2) * (u + √2) = 0 := by linear_combination -e2 - h2
        rcases mul_eq_zero.1 this with h | h
        · obtain rfl : u = √2 := by linarith
          exact Or.inr ⟨by simp, by simp⟩
        · obtain rfl : u = -√2 := by linarith
          exact Or.inl ⟨by simp [sub_eq_add_neg], by simp⟩
  · have d1 : (X ^ 2 - C √2 * X + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    have d2 : (X ^ 2 + C √2 * X + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    have m1 : (X ^ 2 - C √2 * X + 1 : ℝ[X]).Monic := by monicity!
    have m2 : (X ^ 2 + C √2 * X + 1 : ℝ[X]).Monic := by monicity!
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨m1, m2, by omega, by omega, by linear_combination X ^ 2 * c2⟩
    · exact ⟨m2, m1, by omega, by omega, by linear_combination X ^ 2 * c2⟩

end Arche.Developments.WhichPairs.Claim6
