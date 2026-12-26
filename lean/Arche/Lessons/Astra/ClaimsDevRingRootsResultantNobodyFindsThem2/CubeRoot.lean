import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.CubeRoot
open Polynomial

noncomputable def a : ℝ := 2 ^ (1 / 3 : ℝ)

private lemma cube : a ^ 3 = 2 := by
  simpa [a] using Real.rpow_inv_natCast_pow (x := 2) (by norm_num) (n := 3) (by decide)

private lemma irr : Irreducible (X^3 - 2 : ℚ[X]) := by
  rw [show (2 : ℚ[X]) = C 2 by simp [map_ofNat]]
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro x hx
  have h := congrArg (padicValRat 2) hx
  rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by norm_num)] at h
  push_cast at h
  omega

/-- The two remaining roots can be exhibited with opposite nonzero imaginary parts. -/
private lemma others : ∃ b c : ℂ, b.im ≠ 0 ∧ c.im ≠ 0 ∧ b ≠ c ∧
    ∀ z : ℂ, z ^ 3 = 2 ↔ z = (a : ℂ) ∨ z = b ∨ z = c := by
  let t : ℝ := Real.sqrt 3 * a / 2
  have pos : 0 < t := by unfold t a; positivity
  let b : ℂ := ⟨-a / 2, t⟩
  let c : ℂ := ⟨-a / 2, -t⟩
  refine ⟨b, c, pos.ne', neg_ne_zero.mpr pos.ne', ?_, ?_⟩
  · intro h
    have e : t = -t := congrArg Complex.im h
    linarith
  have sum : b + c = -(a : ℂ) := by
    apply Complex.ext <;> simp [b, c]
  have prod : b * c = (a : ℂ)^2 := by
    have ht : t^2 = 3*a^2/4 := by
      unfold t
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    apply Complex.ext <;> simp [b, c, sq] <;> nlinarith
  intro z
  have e : (z - a) * ((z - b) * (z - c)) = z^3 - 2 := by
    have h : (a : ℂ)^3 = 2 := by exact_mod_cast cube
    rw [show (z - b) * (z - c) = z^2 - z*(b+c) + b*c by ring, sum, prod]
    linear_combination -h
  rw [← sub_eq_zero, ← e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

theorem one_root_in_common :
    let f : ℚ[X] := X ^ 3 - 2
    Irreducible f ∧ aeval a f = 0 ∧ aeval (-a) f ≠ 0 ∧
    aeval (-a) (X ^ 3 + 2 : ℚ[X]) = 0 ∧
    ∀ g : ℚ[X], aeval a g = 0 →
      f ∣ g ∧ (g = 0 ∨ 3 ≤ g.degree) ∧
      (∀ z : ℂ, z ^ 3 = 2 → aeval z g = 0) ∧
      ∃ b c : ℂ, b.im ≠ 0 ∧ c.im ≠ 0 ∧ b ≠ c ∧
        (∀ z : ℂ, z ^ 3 = 2 ↔ z = (a : ℂ) ∨ z = b ∨ z = c) ∧
        aeval b g = 0 ∧ aeval c g = 0 := by
  intro f
  have root : aeval a f = 0 := by simp [f, map_ofNat, cube]
  refine ⟨irr, root, ?_, ?_, ?_⟩
  · norm_num [f, map_ofNat, neg_pow, cube]
  · norm_num [map_ofNat, neg_pow, cube]
  intro g hg
  have dvd : f ∣ g := by
    unfold f
    rw [minpoly.eq_of_irreducible_of_monic irr root (by monicity!)]
    exact minpoly.dvd ℚ a hg
  have all (z : ℂ) (hz : z^3 = 2) : aeval z g = 0 := by
    obtain ⟨q, rfl⟩ := dvd
    simp [f, map_ofNat, hz]
  obtain ⟨b, c, hb, hc, hne, e⟩ := others
  refine ⟨dvd, or_iff_not_imp_left.mpr fun h => ?_, all, b, c, hb, hc, hne, e,
    all b ((e b).mpr (by simp)), all c ((e c).mpr (by simp))⟩
  rw [← show f.degree = 3 by unfold f; compute_degree!]
  exact degree_le_of_dvd dvd h

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.CubeRoot
