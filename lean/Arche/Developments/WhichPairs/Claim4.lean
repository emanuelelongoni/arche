import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.ring.factoring.quartic.which-pairs`, stated in the section
"When does X^4 + c split?".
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

/-- The claim `m4`. For every field `K` and every `c` in `K`, `X ^ 4 + c` is a product of two
polynomials of positive degree exactly if `c = -s ^ 2` or `c = 4 b ^ 4`, and then it has the
factors that the atom names. `X ^ 4 + 1` is such a product exactly if `-1`, `2` or `-2` is a square
in `K`. It is irreducible over the rational numbers. -/
theorem certificate :
    (∀ (K : Type*) [Field K] (c : K),
      (SplitsOver (X ^ 4 + C c) ↔ (∃ s : K, c = -s ^ 2) ∨ ∃ b : K, c = 4 * b ^ 4) ∧
      (∀ s : K, c = -s ^ 2 → X ^ 4 + C c = (X ^ 2 - C s) * (X ^ 2 + C s)) ∧
      (∀ b : K, c = 4 * b ^ 4 → X ^ 4 + C c =
        (X ^ 2 - C (2 * b) * X + C (2 * b ^ 2)) * (X ^ 2 + C (2 * b) * X + C (2 * b ^ 2)))) ∧
    (∀ (K : Type*) [Field K],
      SplitsOver (X ^ 4 + 1 : K[X]) ↔
        IsSquare (-1 : K) ∨ IsSquare (2 : K) ∨ IsSquare (-2 : K)) ∧
    ¬ SplitsOver (X ^ 4 + 1 : ℚ[X]) ∧ Irreducible (X ^ 4 + 1 : ℚ[X]) := by
  have hn : ¬ SplitsOver (X ^ 4 + 1 : ℚ[X]) := by
    rw [splitsOver_one_iff]
    norm_num
  refine ⟨fun K _ c => ⟨splitsOver_iff c, ?_, ?_⟩, fun K _ => splitsOver_one_iff, hn, ?_⟩
  · rintro s rfl
    simp only [map_neg, map_pow]
    ring
  · rintro b rfl
    simp only [map_mul, map_pow, map_ofNat]
    ring
  · rw [irreducible_iff_not_splitsOver]
    refine ⟨?_, hn⟩
    rw [show (X ^ 4 + 1 : ℚ[X]).natDegree = 4 by compute_degree!]
    norm_num

end Arche.Developments.WhichPairs.Claim4
