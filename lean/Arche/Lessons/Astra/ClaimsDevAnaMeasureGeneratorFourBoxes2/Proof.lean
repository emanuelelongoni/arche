import Mathlib
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Proof
noncomputable section

def fractions : Measure ℝ := (count : Measure ℚ).map (Rat.cast : ℚ → ℝ)

theorem infiniteValues :
    (∀ a b : ℝ, a < b → fractions (Ico a b) = ∞ ∧
      (2 • fractions) (Ico a b) = ∞) ∧
    (∀ q : ℚ, fractions {(q : ℝ)} = 1 ∧ (2 • fractions) {(q : ℝ)} = 2) ∧
    fractions ≠ 2 • fractions ∧
    ∀ μ ν : Measure ℝ, (∀ a b, a < b → μ (Ico a b) ≠ ∞) →
      (∀ a b, a < b → μ (Ico a b) = ν (Ico a b)) → μ = ν := by
  have singleton (q : ℚ) : fractions {(q : ℝ)} = 1 ∧ (2 • fractions) {(q : ℝ)} = 2 := by
    have hs : fractions {(q : ℝ)} = 1 := by
      rw [fractions, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have he : (Rat.cast : ℚ → ℝ) ⁻¹' {(q : ℝ)} = {q} := by ext; simp
      rw [he, count_singleton]
    exact ⟨hs, by simp [two_smul, hs, one_add_one_eq_two]⟩
  refine ⟨?_, singleton, ?_, fun μ ν hf he => μ.ext_of_Ico' ν hf he⟩
  · intro a b hab
    obtain ⟨p,hp,hpb⟩ := exists_rat_btwn hab
    obtain ⟨q,hpq,hq⟩ := exists_rat_btwn hpb
    have h : fractions (Ico a b) = ∞ := by
      rw [fractions, Measure.map_apply (measurable_of_countable _) measurableSet_Ico]
      apply count_apply_infinite
      refine (Ioo_infinite (show p < q by exact_mod_cast hpq)).mono ?_
      intro x hx
      exact ⟨hp.le.trans (by exact_mod_cast hx.1.le), lt_trans (by exact_mod_cast hx.2) hq⟩
    exact ⟨h, by simp [two_smul, h]⟩
  · intro h
    obtain ⟨a,b⟩ := singleton 0
    rw [h,b] at a
    norm_num at a
