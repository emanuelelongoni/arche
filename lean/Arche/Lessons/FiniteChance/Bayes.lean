import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Bayes
open Finset Arche.Lessons.FiniteChance.Space

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] (p : Law Ω)
def given (A B : Ω → Prop) := P p (fun w => A w ∧ B w) / P p B

/-- prob.finite.bayes.proof, summing the pieces and dividing by the total. -/
theorem bayes (A : Ω → Prop) (B : ι → Ω → Prop)
    (part : ∀ w, ∃! j, B j w) (pos : ∀ j, 0 < P p (B j)) (ha : 0 < P p A) :
    P p A = ∑ j, given p A (B j) * P p (B j) ∧
    ∀ i, given p (B i) A =
      given p A (B i) * P p (B i) / ∑ j, given p A (B j) * P p (B j) := by
  classical
  have piece (j) : given p A (B j) * P p (B j) =
      P p (fun w => A w ∧ B j w) := div_mul_cancel₀ _ (pos j).ne'
  have total : P p A = ∑ j, given p A (B j) * P p (B j) := by
    simp_rw [piece]
    unfold P
    rw [← sums]
    congr 1
    funext w
    obtain ⟨i, hi, hu⟩ := part w
    rw [sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [show ¬ B j w from fun h => hj (hu j h)]
    · simp
  refine ⟨total, fun i => ?_⟩
  rw [← total, piece]
  apply (div_left_inj₀ ha.ne').mpr
  simp [and_comm]

/-- prob.finite.eg-rare-disease, with the corresponding population counts. -/
theorem diagnosis (A B : Ω → Prop) (prior : P p B = 0.001)
    (sens : given p A B = 0.99) (fp : given p A (fun w => ¬ B w) = 0.02) :
    P p A = 0.02097 ∧ given p B A = 0.00099 / 0.02097 ∧
    0.047 < given p B A ∧ given p B A < 0.0475 ∧
    P p B < given p B A ∧ given p B A < 0.05 ∧
    100000 * P p B = 100 ∧ 100 * given p A B = 99 ∧
    99900 * given p A (fun w => ¬ B w) = 1998 := by
  classical
  let C := fun w => ¬ B w
  have comp : P p C = 0.999 := by
    have eq : P p C + P p B = 1 := by
      unfold P E
      rw [← sum_add_distrib, ← p.total]
      apply sum_congr rfl
      intro i _
      by_cases h : B i <;> simp [C,h,p.total]
    linarith
  have ha : 0 < P p A := by
    have m := eventMono p (A := fun w => A w ∧ B w) (B := A) fun _ h => h.1
    unfold given at sens
    norm_num [prior] at sens
    linarith
  let D : Bool → Ω → Prop := fun b => if b then B else C
  have partition (w) : ∃! j, D j w := by
    by_cases h : B w
    · exact ⟨true, h, by intro j; cases j <;> simp [D,C,h]⟩
    · exact ⟨false, h, by intro j; cases j <;> simp [D,C,h]⟩
  have pos (j) : 0 < P p (D j) := by
    cases j <;> norm_num [D,prior,comp]
  obtain ⟨t, u⟩ := bayes p A D partition pos ha
  specialize u true
  change given p A C = _ at fp
  norm_num [Fintype.sum_bool,D,prior,comp,sens,fp] at t u
  change P p A = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ 99900 * given p A C = _
  norm_num [t,u,prior,sens,fp]
end Arche.Lessons.FiniteChance.Bayes
