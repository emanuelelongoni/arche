import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Evidence

open Finset

/-- Expected number of rejections on any finite joint space, with no
independence between tests. The last ratio conditions a uniform draw. -/
theorem share {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (reject : Fin 1000 → Ω → Bool) (truth : Finset (Fin 1000))
    (size : truth.card = 900)
    (marginal : ∀ i, ∑ x, w x * (if reject i x then 1 else 0) =
      if i ∈ truth then 1/10 else 9/10) :
    let mass := fun i => ∑ x, w x * (if reject i x then 1 else 0)
    (∑ i ∈ truth, mass i) = 90 ∧ (∑ i ∈ truthᶜ, mass i) = 90 ∧
    (∑ x, w x * ∑ i, (if reject i x then (1:ℝ) else 0)) = 180 ∧
    ((∑ i ∈ truth, mass i) / 1000) / ((∑ i, mass i) / 1000) = 1/2 := by
  intro mass
  have a : ∑ i ∈ truth, mass i = 90 := by
    calc
      _ = ∑ _i ∈ truth, (1:ℝ)/10 := sum_congr rfl fun i hi => by
        exact (marginal i).trans (ite_eq_left hi)
      _ = _ := by norm_num [size]
  have b : ∑ i ∈ truthᶜ, mass i = 90 := by
    calc
      _ = ∑ _i ∈ truthᶜ, (9:ℝ)/10 := sum_congr rfl fun i hi => by
        exact (marginal i).trans (ite_eq_right (mem_compl.mp hi))
      _ = _ := by norm_num [card_compl,size]
  have total : ∑ i, mass i = 180 := by
    rw [← sum_add_sum_compl truth, a,b]
    norm_num
  refine ⟨a,b,?_,by rw [a,total]; norm_num⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  exact total

/-- The chance that a Bernoulli(p) result has reported score at most u. -/
def cdf (p : ℝ) (score : Bool → ℝ) (u : ℝ) :=
  (if score true ≤ u then p else 0) + (if score false ≤ u then 1-p else 0)

def reported (x : Bool) : ℝ := if x then 0.03 else 1

/-- Condition the prior on an extreme outcome. -/
def posterior (prior nullRate altRate : ℝ) :=
  prior * nullRate / (prior * nullRate + (1-prior) * altRate)

/-- For the reading's exact upper tail definition, followed by a binary
example where the null is true, the effect is zero and a new draw is independent.
The final clause checks the broader super-uniform convention separately. -/
theorem sentences {Ω : Type} [Fintype Ω] (w T : Ω → ℝ) (x : Ω)
    (p : Ω → ℝ) (tail : ∀ z, p z = ∑ y, if T z ≤ T y then w y else 0)
    (obs : p x = 0.03) :
    (∑ y, if T x ≤ T y then w y else 0) = 0.03 ∧
    (∀ z : Bool, reported z =
      ∑ y : Bool, if (if z then (1:ℝ) else 0) ≤ (if y then 1 else 0)
        then (if y then (0.03:ℝ) else 0.97) else 0) ∧
    reported true = 0.03 ∧
    posterior 1 0.03 0.04 = 1 ∧ posterior (1/2) 0.03 0.04 = 3/7 ∧
    posterior (1/2) 0.03 0.04 ≠ 0.03 ∧
    cdf 0.03 reported 0.05 ≠ 0.97 ∧
    (0.03:ℝ) - 0.03 = 0 ∧
    ((∀ u ∈ Set.Icc (0:ℝ) 1, cdf 0.01 reported u ≤ u) ∧
      cdf 0.01 reported (reported true) ≠ 0.03) := by
  refine ⟨(tail x).symm.trans obs, ?_, rfl, by norm_num [posterior], by norm_num [posterior], by norm_num [posterior], ?_, sub_self _, ?_, ?_⟩
  · intro z
    cases z <;> norm_num [reported,Fintype.sum_bool]
  · norm_num [cdf,reported]
  · intro u hu
    obtain ⟨h,k⟩ := hu
    unfold cdf reported
    simp only [ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> linarith
  · norm_num [cdf,reported]

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Evidence

