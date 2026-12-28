import Arche.Lessons.Next.N5GoodFractions.Simultaneous

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Return

open Real
open Arche.Lessons.Next.N5GoodFractions.Simultaneous

variable {k : ℕ}

noncomputable def S (γ a φ : Fin k → ℝ) (u : ℝ) :=
  ∑ j, a j * cos (γ j * u - φ j)

/-- Uniform error at any time, from the individual phase errors. -/
lemma estimate (γ : Fin k → ℝ) (p : Fin k → ℤ) {w ε : ℝ}
    (hw : ∀ j, |γ j * w - p j * (2 * π)| < ε)
    (a φ : Fin k → ℝ) (v : ℝ) :
    |S γ a φ (w + v) - S γ a φ v| ≤ ε * ∑ j, |a j| := by
  unfold S
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm ε]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← cos_sub_int_mul_two_pi (γ j * (w + v) - φ j) (p j)]
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [show γ j * (w + v) - φ j - p j * (2 * π) - (γ j * v - φ j) =
    γ j * w - p j * (2 * π) by ring]
  exact (hw j).le

/-- One return works simultaneously for every choice of amplitudes,
initial phases, and observation time. The return is at least h. -/
theorem certificate (γ : Fin k → ℝ) {Q : ℕ} (hQ : 1 ≤ Q) {h : ℝ} (hh : 0 < h) :
    ∃ (n : ℕ) (p : Fin k → ℤ), 1 ≤ n ∧ n ≤ Q ^ k ∧
      let w := (n:ℝ) * h
      h ≤ w ∧ (∀ j, |γ j * w - p j * (2 * π)| < 2 * π / Q) ∧
      ∀ (a φ : Fin k → ℝ) (v : ℝ),
        |S γ a φ (w + v) - S γ a φ v| ≤ 2 * π / Q * ∑ j, |a j| := by
  obtain ⟨n,p,hn,hb,err⟩ := part_a hQ (fun j => γ j * h / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  have near (j : Fin k) : |γ j * (n * h) - p j * (2 * π)| < 2 * π / Q := by
    have e := mul_lt_mul_of_pos_right (err j) hπ
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ] at e
    convert e using 1
    · congr 1
      field_simp
    · ring
  exact ⟨n,p,hn,hb,le_mul_of_one_le_left hh.le (by exact_mod_cast hn),near,estimate γ p near⟩

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Return
