import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Expectation
open Finset Arche.Lessons.FiniteChance.Space

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- prob.finite.expectation.proof (a), by distributivity. -/
theorem affine (a b : ℝ) (X Y : Ω → ℝ) :
    E p (fun i => a * X i + b * Y i) = a * E p X + b * E p Y :=
  linear p a b X Y

lemma scale (a : ℝ) (X : Ω → ℝ) :
    E p (fun i => a * X i) = a * E p X := by
  simp [E, mul_sum, mul_assoc]

lemma groupValues (X : Ω → ℝ) :
    E p X = ∑ x ∈ univ.image X, x * P p (fun i => X i = x) := by
  unfold P
  simp_rw [← scale]
  rw [← sums]
  congr 1
  funext i
  simp [mul_ite, mem_image]

/-- prob.finite.expectation.proof (b), grouping by both values. -/
theorem product (X Y : Ω → ℝ) (h : indep p X Y) :
    E p (fun i => X i * Y i) = E p X * E p Y := by
  calc
    _ = ∑ x ∈ univ.image X, ∑ y ∈ univ.image Y,
        (x*y) * P p (fun i => X i = x ∧ Y i = y) := by
      unfold P
      simp_rw [← scale, ← sums]
      congr 1
      funext i
      simp [ite_and, mul_ite, mem_image]
    _ = _ := by
      rw [groupValues p X, groupValues p Y, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [h x y]
      ring

lemma translate {X Y : Ω → ℝ} (h : indep p X Y) (a b : ℝ) :
    indep p (fun w => X w - a) (fun w => Y w - b) := by
  intro x y
  simp only [sub_eq_iff_eq_add]
  exact h _ _

/-- prob.finite.expectation.proof (c), centering and cancelling the cross terms. -/
theorem addVariance {ι : Type} [Fintype ι] (X : ι → Ω → ℝ)
    (h : Pairwise fun i j => indep p (X i) (X j)) :
    variance p (fun w => ∑ i, X i w) = ∑ i, variance p (X i) := by
  classical
  let Z := fun i w => X i w - E p (X i)
  have zero (i) : E p (Z i) = 0 := by
    simp [Z, E, sub_mul, sum_sub_distrib, ← mul_sum, p.total]
  have centered : variance p (fun w => ∑ i, X i w) =
      E p (fun w => (∑ i, Z i w)^2) := by
    unfold variance
    rw [sums p univ X]
    simp [Z, sum_sub_distrib]
  rw [centered]
  have expand : E p (fun w => (∑ i, Z i w)^2) =
      ∑ i, ∑ j, E p (fun w => Z i w * Z j w) := by
    simp_rw [← sums, sq, sum_mul, mul_sum]
  rw [expand]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [variance, Z, sq]
  · intro j _ hj
    rw [product p _ _ (translate p (h hj.symm) _ _), zero, zero, mul_zero]
  · simp
/-- prob.finite.expectation.proof, all three laws with separate hypotheses. -/
theorem laws {ι : Type} [Fintype ι] (X Y : Ω → ℝ) (a b : ℝ) (Z : ι → Ω → ℝ) :
    E p (fun i => a * X i + b * Y i) = a * E p X + b * E p Y ∧
    (indep p X Y → E p (fun i => X i * Y i) = E p X * E p Y) ∧
    ((Pairwise fun i j => indep p (Z i) (Z j)) →
      variance p (fun w => ∑ i, Z i w) = ∑ i, variance p (Z i)) :=
  ⟨affine p a b X Y, product p X Y, addVariance p Z⟩

end Arche.Lessons.FiniteChance.Expectation
