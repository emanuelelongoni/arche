import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.RealCubic
open Polynomial Real

noncomputable def cubic (q : ℝ) : ℝ[X] := X ^ 3 - 3 * X + C q

private def f (q x : ℝ) := x ^ 3 - 3 * x + q

private lemma root_iff (q x : ℝ) : (cubic q).IsRoot x ↔ f q x = 0 := by
  simp [cubic, IsRoot, f]

private lemma cont (q : ℝ) : Continuous (f q) := by
  unfold f
  fun_prop

private lemma unique {q x y z : ℝ}
    (hx : f q x = 0) (hy : f q y = 0) (hz : f q z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z ∨ x + y + z = 0 := by
  unfold f at *
  have eq (u : ℝ) (hu : u ^ 3 - 3 * u + q = 0) (hne : x ≠ u) :
      x ^ 2 + x * u + u ^ 2 - 3 = 0 := by
    apply (mul_eq_zero.mp (show (x - u) * (x ^ 2 + x * u + u ^ 2 - 3) = 0 by
      linarith only [hx, hu])).resolve_left (sub_ne_zero.mpr hne)
  rw [← sub_eq_zero, ← mul_eq_zero]
  linarith only [eq y hy hxy, eq z hz hxz]

private lemma large {q : ℝ} (h : 2 < q) : ∃! x, f q x = 0 := by
  have far : f q (-q) < 0 := by
    unfold f
    nlinarith [mul_pos (show 0 < q by linarith) (show 0 < q ^ 2 - 4 by nlinarith)]
  obtain ⟨x, hxi, hx⟩ := intermediate_value_Ioo (show -q ≤ (-2 : ℝ) by linarith)
    (cont q).continuousOn (show (0 : ℝ) ∈ Set.Ioo (f q (-q)) (f q (-2)) from
      ⟨far, by unfold f; linarith⟩)
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hyl : y < -2 := by
    by_contra! hle
    unfold f at hy
    linarith [mul_nonneg (show 0 ≤ y + 2 by linarith) (sq_nonneg (y - 1))]
  have xl := hxi.2
  have e : (y - x) * (y ^ 2 + y * x + x ^ 2 - 3) = 0 := by
    unfold f at hx hy
    linarith
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp e).resolve_right
  nlinarith [mul_pos_of_neg_of_neg (show y < 0 by linarith) (show x < 0 by linarith)]

theorem real_roots (q : ℝ) :
    ((cubic q).eval (-1) = q + 2 ∧ (cubic q).eval 1 = q - 2) ∧
    (|q| < 2 → ∃ a b c : ℝ, a < -1 ∧ -1 < b ∧ b < 1 ∧ 1 < c ∧
      ∀ x, (cubic q).IsRoot x ↔ x = a ∨ x = b ∨ x = c) ∧
    (2 < |q| → ∃! x, (cubic q).IsRoot x) ∧
    (∀ φ : ℝ, 2 * cos φ = -q → ∀ k : ℕ,
      (cubic q).IsRoot (2 * cos ((φ + 2 * π * k) / 3))) := by
  simp only [root_iff]
  refine ⟨by constructor <;> simp [cubic] <;> ring, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨l, u⟩ := abs_lt.mp h
    obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
      (cont q).continuousOn (show (0 : ℝ) ∈ Set.Ioo (f q (-2)) (f q (-1)) from
        ⟨by unfold f; linarith, by unfold f; linarith⟩)
    obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (show (-1 : ℝ) ≤ 1 by norm_num)
      (cont q).continuousOn (show (0 : ℝ) ∈ Set.Ioo (f q 1) (f q (-1)) from
        ⟨by unfold f; linarith, by unfold f; linarith⟩)
    obtain ⟨c, hc, ec⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
      (cont q).continuousOn (show (0 : ℝ) ∈ Set.Ioo (f q 1) (f q 2) from
        ⟨by unfold f; linarith, by unfold f; linarith⟩)
    refine ⟨a, b, c, ha.2, hb.1, hb.2, hc.1, fun x => ⟨fun ex => ?_, ?_⟩⟩
    · by_cases ax : x = a
      · exact Or.inl ax
      have ab := (ha.2.trans hb.1).ne
      have bc := (hb.2.trans hc.1).ne
      have ac := ((ha.2.trans hb.1).trans (hb.2.trans hc.1)).ne
      have abc := (unique ea eb ec ab ac).resolve_left bc
      rcases unique ea ex eb (Ne.symm ax) ab with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> assumption
  · intro h
    rcases lt_abs.mp h with hp | hn
    · exact large hp
    obtain ⟨x, hx, ux⟩ := large (show 2 < -q by linarith)
    refine ⟨-x, by unfold f at *; linarith, fun y hy => ?_⟩
    have := ux (-y) (by unfold f at *; linarith)
    linarith
  · intro φ hφ k
    let ψ := (φ + 2 * π * k) / 3
    have h : cos (3 * ψ) = cos φ := by
      rw [show 3 * ψ = φ + k * (2 * π) by unfold ψ; ring, cos_add_nat_mul_two_pi]
    rw [cos_three_mul] at h
    change (2 * cos ψ) ^ 3 - 3 * (2 * cos ψ) + q = 0
    linarith

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.RealCubic
