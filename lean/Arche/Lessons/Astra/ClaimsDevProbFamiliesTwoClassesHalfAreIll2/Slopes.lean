import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Slopes

open ProbabilityTheory Real
open scoped NNReal
noncomputable section

/-- Bayes weight of class one for equal prior masses and likelihoods u and v. -/
def posterior (u v : ℝ) : ℝ := (u / 2) / (u / 2 + v / 2)

def Fits {X : Type} (x u v : X → ℝ) (b : ℝ) :=
  ∃ a : ℝ, ∀ i, posterior (u i) (v i) = sigmoid (a + b * x i)

private lemma logistic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    posterior u v = sigmoid (log (u/v)) := by
  rw [posterior, sigmoid, exp_neg, exp_log (div_pos hu hv)]
  field_simp

private lemma unique {X : Type} {x u v : X → ℝ} {a b : ℝ}
    (i j : X) (hi : x i = 0) (hj : x j = 1)
    (h : ∀ k, posterior (u k) (v k) = sigmoid (a + b * x k)) (d : ℝ) :
    Fits x u v d ↔ d = b := by
  constructor
  · rintro ⟨a', he⟩
    have e := sigmoid_injective ((he i).symm.trans (h i))
    have f := sigmoid_injective ((he j).symm.trans (h j))
    rw [hi] at e
    rw [hj] at f
    linarith
  · rintro rfl
    exact ⟨a,h⟩

theorem normal (m₁ m₀ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∀ x, log (gaussianPDFReal m₁ v x / gaussianPDFReal m₀ v x) =
      ((x - m₀)^2 - (x - m₁)^2) / (2 * v)) ∧
    ∀ b, Fits id (gaussianPDFReal m₁ v) (gaussianPDFReal m₀ v) b ↔
      b = (m₁ - m₀) / v := by
  have ratio (x : ℝ) : log (gaussianPDFReal m₁ v x / gaussianPDFReal m₀ v x) =
      ((x - m₀)^2 - (x - m₁)^2) / (2 * v) := by
    unfold gaussianPDFReal
    rw [mul_div_mul_left _ _ (by positivity), ← exp_sub, log_exp]
    ring
  refine ⟨ratio, unique (a := (m₀^2 - m₁^2)/(2*v)) 0 1 rfl rfl ?_⟩
  intro x
  rw [logistic (gaussianPDFReal_pos _ _ _ hv) (gaussianPDFReal_pos _ _ _ hv), ratio, id]
  congr 1
  ring

def tails (p : unitInterval) (n : ℕ) := (geometricMeasure p).real {n}

theorem coins (p r : unitInterval) (hp : 0 < (p : ℝ)) (hP : (p : ℝ) < 1)
    (hr : 0 < (r : ℝ)) (hR : (r : ℝ) < 1) :
    (∀ n, tails p n / tails r n = ((1 - (p : ℝ))/(1 - (r : ℝ)))^n * (p/r : ℝ)) ∧
    ∀ q : ℝ, (∃ b, Fits Nat.cast (tails p) (tails r) b ∧ exp b = q) ↔
      q = (1 - (p : ℝ))/(1 - (r : ℝ)) := by
  have hp0 : p ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have hr0 : r ≠ 0 := fun h => hr.ne' (congrArg Subtype.val h)
  have ratio (n : ℕ) : tails p n / tails r n =
      ((1 - (p : ℝ))/(1 - (r : ℝ)))^n * (p/r : ℝ) := by
    rw [tails, tails, geometricMeasure_real_singleton hp0, geometricMeasure_real_singleton hr0,
      div_pow, mul_div_mul_comm]
  let q := (1 - (p : ℝ))/(1 - (r : ℝ))
  have hq : 0 < q := div_pos (sub_pos.mpr hP) (sub_pos.mpr hR)
  have h (b : ℝ) : Fits Nat.cast (tails p) (tails r) b ↔ b = log q := by
    refine unique (a := log (p/r : ℝ)) 0 1 (by simp) (by simp) ?_ b
    intro n
    have u : 0 < tails p n := by
      rw [tails, geometricMeasure_real_singleton hp0]
      exact mul_pos (pow_pos (sub_pos.mpr hP) _) hp
    have v : 0 < tails r n := by
      rw [tails, geometricMeasure_real_singleton hr0]
      exact mul_pos (pow_pos (sub_pos.mpr hR) _) hr
    rw [logistic u v, ratio, log_mul (pow_pos hq n).ne' (div_pos hp hr).ne', log_pow]
    unfold q
    congr 1
    ring
  refine ⟨ratio, fun t => ?_⟩
  simp only [h, exists_eq_left, exp_log hq]
  exact eq_comm

def quarter : unitInterval := ⟨1/4, by constructor <;> norm_num⟩
def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

theorem slope_between_two_laws :
    (∀ b, Fits id (gaussianPDFReal 4 1) (gaussianPDFReal 1 1) b ↔ b = 3) ∧
    (∀ b, Fits id (gaussianPDFReal 2 9) (gaussianPDFReal 0 9) b ↔ b = 2/9) ∧
    (∀ q : ℝ, (∃ b, Fits Nat.cast (tails quarter) (tails half) b ∧ exp b = q) ↔
      q = 3/2) := by
  refine ⟨?_, ?_, ?_⟩
  · convert (normal 4 1 1 (by norm_num)).2 using 2
    norm_num
  · convert (normal 2 0 9 (by norm_num)).2 using 2
    norm_num
  · intro q
    rw [(coins quarter half (by norm_num [quarter]) (by norm_num [quarter])
      (by norm_num [half]) (by norm_num [half])).2]
    norm_num [quarter, half]

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll2.Slopes
