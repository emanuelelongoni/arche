import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Paths
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)

/-- Missing mass goes to the absorbing outside state. -/
def prob : Option ι → Option ι → ℝ
  | none, none => 1
  | none, some _ => 0
  | some i, none => 1 - ∑ j, G i j
  | some i, some j => G i j

def weight : (n : ℕ) → Option ι → (Fin n → Option ι) → ℝ
  | 0, _, _ => 1
  | n+1, i, w => prob G i (w 0) * weight n (w 0) (Fin.tail w)

def reaches : (n : ℕ) → Option ι → (Fin n → Option ι) → ι → Prop
  | 0, i, _, j => i = some j
  | n+1, i, w, j => i ≠ none ∧ reaches n (w 0) (Fin.tail w) j

omit [DecidableEq ι] in
lemma split {n : ℕ} (f : (Fin (n+1) → Option ι) → ℝ) :
    ∑ w, f w = ∑ x : Option ι, ∑ v : Fin n → Option ι, f (Fin.cons x v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Option ι)) f,
    Fintype.sum_prod_type]
  rfl

open Classical in
theorem certificate (nonneg : ∀ i j, 0 ≤ G i j) (sub : ∀ i, ∑ j, G i j ≤ 1) (n : ℕ) :
    (∀ i w, 0 ≤ weight G n i w) ∧ (∀ i, ∑ w, weight G n i w = 1) ∧
    ∀ i j, (G^n) i j =
      ∑ w, if reaches n (some i) w j then weight G n (some i) w else 0 := by
  have pos (i j : Option ι) : 0 ≤ prob G i j := by
    cases i <;> cases j <;> simp [prob, nonneg, sub]
  have total (i : Option ι) : ∑ j, prob G i j = 1 := by
    cases i <;> simp [Fintype.sum_option, prob]
  induction n with
  | zero =>
    refine ⟨by simp [weight], by simp [weight], ?_⟩
    intro i j
    simp [reaches, weight, Matrix.one_apply]
  | succ n ih =>
    obtain ⟨hp, ht, he⟩ := ih
    refine ⟨fun i w => mul_nonneg (pos i (w 0)) (hp _ _), ?_, ?_⟩
    · intro i
      rw [split]
      simp only [weight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ht, mul_one]
      exact total i
    · intro i j
      rw [pow_succ', Matrix.mul_apply, split, Fintype.sum_option]
      simp only [weight, Fin.cons_zero, Fin.tail_cons, reaches, reduceCtorEq, ne_eq,
        not_false_eq_true, true_and, prob, ← mul_ite_zero, ← mul_sum, he]
      have outside (v : Fin n → Option ι) : ¬ reaches n none v j := by
        cases n <;> simp [reaches]
      simp [outside]
end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Paths
