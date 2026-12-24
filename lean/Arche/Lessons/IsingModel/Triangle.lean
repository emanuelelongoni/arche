import Arche.Lessons.IsingModel.Model
import Mathlib.Analysis.SpecialFunctions.Exp

/-! `x.prob.ising.triangle.solution`: three spins that want to differ. -/

noncomputable section
namespace Arche.Lessons.IsingModel.Triangle
open Finset Filter Topology

/-- The interaction: coupling `-K` for each of the three pairs, no fields. -/
def J (K : ℝ) : Finset (Fin 3) → ℝ := ising (fun _ _ => -K) (fun _ => 0)

/-- Three spins as a triple. -/
def triple : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun σ := (σ 0, σ 1, σ 2)
  left_inv p := rfl
  right_inv σ := by ext i; fin_cases i <;> rfl

lemma sum_three (f : (Fin 3 → Bool) → ℝ) : ∑ σ, f σ = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← triple.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]; rfl

/-- The weight is `e^(-3K)` if all spins are equal, and `e^K` for the other six. -/
lemma weights (K : ℝ) (a b c : Bool) : weight (J K) ![a, b, c] =
    if a = b ∧ b = c then Real.exp (-3 * K) else Real.exp K := by
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [J, weight_ising, Fin.sum_univ_three, e0, e1, e2, sum_pair (by decide), sum_pair (by decide),
    sum_pair (by decide)]
  cases a <;> cases b <;> cases c <;> simp <;> ring_nf

lemma partition (K : ℝ) : part (J K) = 2 * Real.exp (-3 * K) + 6 * Real.exp K := by
  rw [part, sum_three]
  simp only [weights, Fintype.sum_bool]
  simp
  ring

/-- Step 1. -/
lemma pair_mean (K : ℝ) (A : Finset (Fin 3)) (hA : A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 2}) :
    avg (J K) (fun σ => mon σ A) =
      -((Real.exp K - Real.exp (-3 * K)) / (3 * Real.exp K + Real.exp (-3 * K))) := by
  have num : ∑ σ, mon σ A * weight (J K) σ =
      2 * Real.exp (-3 * K) + (2 - 4) * Real.exp K := by
    rw [sum_three]
    simp only [weights, Fintype.sum_bool]
    rcases hA with rfl | rfl | rfl <;>
      (simp only [mon, prod_pair (show (0 : Fin 3) ≠ 1 by decide),
        prod_pair (show (1 : Fin 3) ≠ 2 by decide), prod_pair (show (0 : Fin 3) ≠ 2 by decide)]
       simp
       ring)
  rw [avg, num, partition]
  have := Real.exp_pos K
  have := Real.exp_pos (-3 * K)
  field_simp
  ring

/-- `x.prob.ising.triangle.solution`. The points 1, 2, 3 are `0, 1, 2 : Fin 3`. -/
theorem certificate :
    (∀ K : ℝ, 0 < K → avg (J K) (fun σ => sp (σ 0) * sp (σ 1)) =
      -((Real.exp K - Real.exp (-3 * K)) / (3 * Real.exp K + Real.exp (-3 * K)))) ∧
    (∀ K : ℝ, 0 < K →
      (¬ ∀ A, 0 ≤ avg (J K) (fun σ => mon σ A)) ∧
      ¬ ∀ A B, avg (J K) (fun σ => mon σ A) * avg (J K) (fun σ => mon σ B) ≤
        avg (J K) (fun σ => mon σ A * mon σ B)) ∧
    (∀ σ : Fin 3 → Bool, ¬ (σ 0 = σ 1 ∧ σ 1 = σ 2) →
      Tendsto (fun K => weight (J K) σ / part (J K)) atTop (𝓝 (1 / 6))) ∧
    Tendsto (fun K => avg (J K) (fun σ => sp (σ 0) * sp (σ 1))) atTop (𝓝 (-(1 / 3))) := by
  have c (K : ℝ) : avg (J K) (fun σ => sp (σ 0) * sp (σ 1)) =
      -((Real.exp K - Real.exp (-3 * K)) / (3 * Real.exp K + Real.exp (-3 * K))) := by
    rw [← pair_mean K {0, 1} (Or.inl rfl)]
    simp only [mon_pair _ (show (0 : Fin 3) ≠ 1 by decide)]
  have e (K : ℝ) : Real.exp (-3 * K) = Real.exp K * Real.exp (-4 * K) := by
    rw [← Real.exp_add]; ring_nf
  have lim : Tendsto (fun K : ℝ => Real.exp (-4 * K)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine ⟨fun K _ => c K, fun K hK => ?_, fun σ hσ => ?_, ?_⟩
  · -- Step 2
    have neg (A) (hA : A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 2}) :
        avg (J K) (fun σ => mon σ A) < 0 := by
      rw [pair_mean K A hA, neg_lt_zero]
      have : Real.exp (-3 * K) < Real.exp K := Real.exp_lt_exp.mpr (by linarith)
      have := Real.exp_pos (-3 * K)
      exact div_pos (by linarith) (by linarith)
    refine ⟨fun h => (neg {0, 1} (by simp)).not_ge (h _), fun h => ?_⟩
    have := h {0, 1} {1, 2}
    have q : (fun σ : Fin 3 → Bool => mon σ {0, 1} * mon σ {1, 2}) = fun σ => mon σ {0, 2} := by
      ext σ
      rw [mon_pair _ (by decide), mon_pair _ (by decide), mon_pair _ (by decide)]
      linear_combination (sp (σ 0) * sp (σ 2)) * sp_mul_self (σ 1)
    rw [q] at this
    have a := neg {0, 1} (by simp)
    have b := neg {1, 2} (by simp)
    have d := neg {0, 2} (by simp)
    nlinarith [mul_pos_of_neg_of_neg a b]
  · -- Step 3, the probabilities
    have w (K : ℝ) : weight (J K) σ / part (J K) = 1 / (6 + 2 * Real.exp (-4 * K)) := by
      have : σ = ![σ 0, σ 1, σ 2] := by ext i; fin_cases i <;> rfl
      rw [partition, this, weights, ite_eq_right hσ, e]
      have := Real.exp_pos K
      have := Real.exp_pos (-4 * K)
      field_simp
      ring
    simp_rw [w]
    have := (tendsto_const_nhds (x := (1 : ℝ))).div ((lim.const_mul 2).const_add 6) (by norm_num)
    rw [mul_zero, add_zero] at this
    exact this
  · -- Step 3, the average
    have w (K : ℝ) : avg (J K) (fun σ => sp (σ 0) * sp (σ 1)) =
        -((1 - Real.exp (-4 * K)) / (3 + Real.exp (-4 * K))) := by
      rw [c, e]
      have := Real.exp_pos K
      have := Real.exp_pos (-4 * K)
      field_simp
    simp_rw [w]
    have := ((lim.const_sub 1).div (lim.const_add 3) (by norm_num)).neg
    simpa using this

end Arche.Lessons.IsingModel.Triangle
