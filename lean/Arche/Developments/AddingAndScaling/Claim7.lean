import Arche.Developments.AddingAndScaling.Claim1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim7

open Claim1

/-!
Certificate for the claim `m7` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the problem
"Why the seventh?".

As in `Claim1`, the term number `k + 1` of a sequence `a` is `a k`. So `a_2`, `a_7` and `a_12` are
`a 1`, `a 6` and `a 11`.
-/

/-- The solution `(1 + √5) / 2` of `l ^ 2 = l + 1`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- The solution `(1 - √5) / 2` of `l ^ 2 = l + 1`. -/
noncomputable def psi : ℝ := (1 - √5) / 2

/-- The claim `m7`. -/
theorem certificate :
    -- the sum of the first ten terms
    (∀ (K : Type*) [CommRing K] (a : ℕ → K), Good a →
      ∑ k ∈ Finset.range 10, a k = a 11 - a 1 ∧ a 11 - a 1 = 11 * a 6) ∧
    -- the powers of a solution of `l ^ 2 = l + 1` in any field
    (∀ (K : Type*) [Field K] (l : K), l ^ 2 = l + 1 →
      l ≠ 0 ∧ l ^ 5 = 5 * l + 3 ∧ l ^ (-1 : ℤ) = l - 1 ∧ l ^ (-2 : ℤ) = 2 - l ∧
      l ^ (-3 : ℤ) = 2 * l - 3 ∧ l ^ (-4 : ℤ) = 5 - 3 * l ∧ l ^ (-5 : ℤ) = 5 * l - 8 ∧
      l ^ 5 - l ^ (-5 : ℤ) = 11) ∧
    -- the real solutions, which are different
    (∀ l : ℝ, l ^ 2 = l + 1 ↔ l = phi ∨ l = psi) ∧
    phi ≠ psi ∧
    -- every real sequence with the rule is made of the powers of the two solutions
    (∀ a : ℕ → ℝ, Good a → ∃ p q : ℝ, ∀ n, a n = p * phi ^ n + q * psi ^ n) := by
  have hs : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have h1 : phi ^ 2 = phi + 1 := by
    unfold phi
    linear_combination hs / 4
  have h2 : psi ^ 2 = psi + 1 := by
    unfold psi
    linear_combination hs / 4
  have hd : phi - psi = √5 := by
    unfold phi psi
    ring
  have hne : phi - psi ≠ 0 := hd ▸ hpos.ne'
  refine ⟨?_, ?_, ?_, sub_ne_zero.1 hne, ?_⟩
  · intro K _ a ha
    have h : a 11 - a 1 = 11 * a 6 := by
      simp only [ha 9, ha 8, ha 7, ha 6, ha 5, ha 4, ha 3, ha 2, ha 1, ha 0]
      ring
    exact ⟨ha.sum_ten.trans h.symm, h⟩
  · intro K _ l hl
    have h0 : l ≠ 0 := by
      rintro rfl
      simp at hl
    have p5 : l ^ 5 = 5 * l + 3 := by linear_combination (l ^ 3 + l ^ 2 + 2 * l + 3) * hl
    have i5 : l ^ (-5 : ℤ) = 5 * l - 8 := by
      rw [zpow_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      norm_cast
      rw [p5]
      linear_combination 25 * hl
    refine ⟨h0, p5, ?_, ?_, ?_, ?_, i5, by rw [p5, i5]; ring⟩
    · rw [zpow_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      norm_cast
      linear_combination hl
    · rw [zpow_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      norm_cast
      linear_combination (1 - l) * hl
    · rw [zpow_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      norm_cast
      linear_combination (2 * l ^ 2 - l + 1) * hl
    · rw [zpow_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      norm_cast
      linear_combination (-3 * l ^ 3 + 2 * l ^ 2 - l + 1) * hl
  · intro l
    constructor
    · intro h
      have : (l - phi) * (l - psi) = 0 := by
        unfold phi psi
        linear_combination h - hs / 4
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      exacts [h1, h2]
  · intro a ha
    have g : ∀ l : ℝ, l ^ 2 = l + 1 → Good (fun n => l ^ n) := fun l hl n => by
      change l ^ (n + 2) = l ^ (n + 1) + l ^ n
      linear_combination l ^ n * hl
    refine ⟨(a 1 - psi * a 0) / (phi - psi), (phi * a 0 - a 1) / (phi - psi), fun n => ?_⟩
    refine congrFun (ha.ext (((g _ h1).smul ((a 1 - psi * a 0) / (phi - psi))).add
      ((g _ h2).smul ((phi * a 0 - a 1) / (phi - psi)))) ?_ ?_) n
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one]
      field_simp
      ring

end Arche.Developments.AddingAndScaling.Claim7
