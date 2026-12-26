import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Reports

open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Bias := Ioo (0:ℝ) 1
abbrev Likelihood := Bias → ℝ

def word (l : List Bool) (x : Bias) :=
  (x : ℝ)^l.count true * (1-(x:ℝ))^l.count false

def secondTail (l : List Bool) : Likelihood :=
  if l.getLast? = some false ∧ l.count false = 2 then word l else 0

def count (n k : ℕ) (x : Bias) :=
  (n.choose k : ℝ) * (x:ℝ)^k * (1-(x:ℝ))^(n-k)

def post (μ : Measure Bias) (L : Likelihood) (A : Set Bias) :=
  (∫ x, A.indicator L x ∂μ) / ∫ x, L x ∂μ

def same (L M : Likelihood) :=
  ∀ μ : Measure Bias, IsProbabilityMeasure μ →
    (0 < ∫ x, L x ∂μ) ∧ (0 < ∫ x, M x ∂μ) ∧ post μ L = post μ M

lemma word_pos (l : List Bool) (μ : Measure Bias) [IsProbabilityMeasure μ] :
    0 < ∫ x, word l x ∂μ := by
  have pos (x : Bias) : 0 < word l x :=
    mul_pos (pow_pos x.property.1 _) (pow_pos (sub_pos.mpr x.property.2) _)
  have cont : Continuous (word l) := by unfold word; fun_prop
  have hi : Integrable (word l) μ := by
    refine Integrable.of_bound cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pos x).le]
    exact (mul_le_of_le_one_left
      (pow_nonneg (sub_pos.mpr x.property.2).le _) (pow_le_one₀ x.property.1.le x.property.2.le)).trans
      (pow_le_one₀ (sub_pos.mpr x.property.2).le (sub_le_self _ x.property.1.le))
  rw [integral_pos_iff_support_of_nonneg (fun x => (pos x).le) hi]
  have e : Function.support (word l) = univ := Set.eq_univ_of_forall fun x => (pos x).ne'
  simp [e]

def a : Bias := ⟨1/2, by norm_num⟩
def b : Bias := ⟨1/4, by norm_num⟩
def prior : Measure Bias := (2:ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)

lemma witness (L M : Likelihood)
    (h : L a / (L a + L b) ≠ M a / (M a + M b)) : ¬ same L M := by
  have hp : IsProbabilityMeasure prior := by
    constructor
    simp [prior, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have eval (f : Likelihood) : (∫ x, f x ∂prior) = (f a + f b)/2 := by
    rw [prior, integral_smul_measure, integral_add_measure
      (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    norm_num
    <;> ring
  have one (f : Likelihood) : post prior f {a} = f a / (f a + f b) := by
    have ne : b ≠ a := by intro e; have := congrArg Subtype.val e; norm_num [a,b] at this
    rw [post, eval, eval]
    simp [ne, div_div_div_cancel_right₀]
  intro eq
  apply h
  rw [← one, ← one, (eq prior hp).2.2]

theorem what_the_posterior_needs :
    same (word [true,false,true]) (word [false,true,true]) ∧
    same (word [true,true,false,true,false]) (secondTail [true,true,false,true,false]) ∧
    ¬ same (count 4 2) (count 8 4) ∧
    ¬ same (fun x => 1 - (1-(x:ℝ))^2) (fun x => (x:ℝ)) := by
  have self (l) : same (word l) (word l) :=
    fun μ _ => ⟨word_pos l μ, word_pos l μ, rfl⟩
  refine ⟨self _, ?_, witness _ _ ?_, witness _ _ ?_⟩
  · rw [secondTail, ite_eq_left (by decide)]
    exact self _
  · norm_num [count, a, b, Nat.choose]
  · norm_num [a,b]

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Reports
