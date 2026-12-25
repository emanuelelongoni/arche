import Arche.Lessons.First.W7Extensions.FalseFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The minimal polynomial of the sum of the square root of `2` and the cube root of `3`. -/

namespace Arche.Lessons.First.W7Extensions.SumOfRoots

open Polynomial IntermediateField Module

/-- The equation of degree `6`: expand `(s - a) ^ 3 = 3`, isolate `a`, and square. -/
theorem equation {a b : ℝ} (ha : a ^ 2 = 2) (hb : b ^ 3 = 3) :
    (a + b) ^ 3 + 6 * (a + b) - 3 = a * (3 * (a + b) ^ 2 + 2) ∧
    (a + b) ^ 6 - 6 * (a + b) ^ 4 - 6 * (a + b) ^ 3 + 12 * (a + b) ^ 2 - 36 * (a + b) + 1 = 0 := by
  generalize hs : a + b = s
  have cube : (s - a) ^ 3 = 3 := by rw [← hs, add_sub_cancel_left, hb]
  have expand : s ^ 3 - 3 * a * s ^ 2 + 6 * s - 2 * a = 3 := by
    linear_combination cube - (3 * s - a) * ha
  have first : s ^ 3 + 6 * s - 3 = a * (3 * s ^ 2 + 2) := by linear_combination expand
  refine ⟨first, ?_⟩
  have squared : (s ^ 3 + 6 * s - 3) ^ 2 = 2 * (3 * s ^ 2 + 2) ^ 2 := by rw [first, mul_pow, ha]
  linear_combination squared

/-- Both roots lie in `ℚ(s)`, since `3 s ^ 2 + 2 > 0`. -/
theorem same_field {a b : ℝ} (ha : a ^ 2 = 2) (hb : b ^ 3 = 3) :
    a = ((a + b) ^ 3 + 6 * (a + b) - 3) / (3 * (a + b) ^ 2 + 2) ∧ ℚ⟮a + b⟯ = ℚ⟮a, b⟯ := by
  have pos : 0 < 3 * (a + b) ^ 2 + 2 := by positivity
  have quotient : a = ((a + b) ^ 3 + 6 * (a + b) - 3) / (3 * (a + b) ^ 2 + 2) :=
    (eq_div_iff pos.ne').mpr (equation ha hb).1.symm
  have ms : a + b ∈ ℚ⟮a + b⟯ := mem_adjoin_simple_self ℚ _
  have num (k : ℕ) [k.AtLeastTwo] : (ofNat(k) : ℝ) ∈ ℚ⟮a + b⟯ := ofNat_mem _ k
  have ma : a ∈ ℚ⟮a + b⟯ := by
    refine (congrArg (· ∈ ℚ⟮a + b⟯) quotient).mpr ?_
    exact div_mem (sub_mem (add_mem (pow_mem ms 3) (mul_mem (num 6) ms)) (num 3))
      (add_mem (mul_mem (num 3) (pow_mem ms 2)) (num 2))
  have mb : b ∈ ℚ⟮a + b⟯ := by simpa using sub_mem ms ma
  refine ⟨quotient, le_antisymm ?_ ?_⟩
  · exact adjoin_simple_le_iff.mpr
      (add_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp)))
  · rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    exacts [ma, mb]

/-- The degree is at most `2 * 3`, and `2` and `3` divide it. -/
theorem degree {a b : ℝ} (ha : a ^ 2 = 2) (hb : b ^ 3 = 3) : finrank ℚ ℚ⟮a, b⟯ = 6 := by
  obtain ⟨ia, da⟩ := FalseFinite.finrank_root Nat.prime_two two_ne_zero (x := a) (by simpa using ha)
  obtain ⟨ib, db⟩ := FalseFinite.finrank_root Nat.prime_three three_ne_zero (x := b)
    (by simpa using hb)
  obtain ⟨fin, le, d2, d3⟩ := AlgebraicElements.pair_finite ia ib
  rw [da] at le d2
  rw [db] at le d3
  have pos : 0 < finrank ℚ ℚ⟮a, b⟯ := finrank_pos
  omega

/-- The polynomial of the example. -/
noncomputable def sextic : ℚ[X] := X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1

theorem sextic_eq :
    sextic = X ^ 6 - C 6 * X ^ 4 - C 6 * X ^ 3 + C 12 * X ^ 2 - C 36 * X + C 1 := by
  simp only [sextic, C_ofNat, C_1]

theorem sextic_monic : sextic.Monic ∧ sextic.natDegree = 6 := by
  have h := sextic_eq
  have deg : sextic.natDegree = 6 := by rw [h]; compute_degree!
  refine ⟨?_, deg⟩
  rw [Monic, leadingCoeff, deg, h]
  simp [coeff_one]

/-- fld.extensions.eg-sum -/
theorem sum_of_roots :
    let a : ℝ := √2
    let b : ℝ := (3 : ℝ) ^ (1 / 3 : ℝ)
    let s := a + b
    a ^ 2 = 2 ∧ b ^ 3 = 3 ∧
    s ^ 3 + 6 * s - 3 = a * (3 * s ^ 2 + 2) ∧
    s ^ 6 - 6 * s ^ 4 - 6 * s ^ 3 + 12 * s ^ 2 - 36 * s + 1 = 0 ∧
    a = (s ^ 3 + 6 * s - 3) / (3 * s ^ 2 + 2) ∧ ℚ⟮s⟯ = ℚ⟮a, b⟯ ∧ finrank ℚ ℚ⟮s⟯ = 6 ∧
    minpoly ℚ s = X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1 ∧
    Irreducible (X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1 : ℚ[X]) := by
  intro a b s
  have ha : a ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hb : b ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨e1, e2⟩ := equation ha hb
  obtain ⟨f1, f2⟩ := same_field ha hb
  have six : finrank ℚ ℚ⟮s⟯ = 6 := by rw [f2, degree ha hb]
  have root : aeval s sextic = 0 := by simpa [sextic_eq] using e2
  have is : IsIntegral ℚ s := ⟨sextic, sextic_monic.1, root⟩
  -- a monic polynomial of the degree `[ℚ(s) : ℚ]` that vanishes at `s`
  have min : minpoly ℚ s = sextic := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic is) sextic_monic.1
      (minpoly.dvd ℚ s root) ?_).symm
    rw [sextic_monic.2, ← adjoin.finrank is, six]
  have irr : Irreducible sextic := min ▸ minpoly.irreducible is
  exact ⟨ha, hb, e1, e2, f1, f2, six, min, irr⟩

end Arche.Lessons.First.W7Extensions.SumOfRoots
