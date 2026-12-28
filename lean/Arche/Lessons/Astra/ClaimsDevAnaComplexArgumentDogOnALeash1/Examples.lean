import Arche.Lessons.ComplexAnalysis.Rouche
open Polynomial Asymptotics Filter Bornology Metric
open Arche.Lessons.ComplexAnalysis.Argument Arche.Lessons.ComplexAnalysis.Rouche
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Examples

theorem examples :
    (∀ z : ℂ, 1 - 4*z^2 = 0 ↔ z = 1/2 ∨ z = -1/2) ∧
    count p (ball 0 1) = 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, p z ≠ 0) ∧
    count p {z | 1 < ‖z‖ ∧ ‖z‖ < 2} = 4 := by
  refine ⟨fun z => ?_, discs.1, discs.2.2.1, discs.2.1⟩
  rw [show (1:ℂ) - 4*z^2 = (1-2*z)*(1+2*z) by ring, mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; linear_combination -h/2
    · right; linear_combination h/2
  · rintro (rfl|rfl) <;> norm_num

theorem large (P : ℂ[X]) (hm : P.Monic) (_hn : 1 ≤ P.natDegree) :
    (∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖P.eval z - z^P.natDegree‖ < ‖z^P.natDegree‖) ∧
    P.roots.card = P.natDegree := by
  have h := isEquivalent_cobounded_leading_monomial (P := P)
  simp only [hm.leadingCoeff, one_mul] at h
  have e := h.isLittleO.bound (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨R,_,hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp e
  refine ⟨⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩,
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm⟩
  have h1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have a := hr (show R ≤ ‖z‖ from le_trans (le_max_right _ _) hz)
  simp only [Pi.sub_apply] at a
  exact a.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr
    (pow_ne_zero _ (norm_pos_iff.mp (by linarith : 0 < ‖z‖)))) (by norm_num))

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Examples
