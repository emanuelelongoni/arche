import Mathlib
namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestLocal
open Finset
variable {E : Type*} [Fintype E]
noncomputable section

/-- At one knot the parameter is its voltage and the samples are the
neighbouring voltages. At a loop the samples are the negatives of the
signed old currents, weighted by reciprocal conductances. -/
def loss (w y : E → ℝ) (x : ℝ) := ∑ i, w i * (x - y i)^2
def mean (w y : E → ℝ) := (∑ i, w i * y i) / ∑ i, w i

theorem knot [Nonempty E] (w y : E → ℝ) (hp : ∀ i, 0 < w i) :
    ∀ x : ℝ, loss w y (mean w y) ≤ loss w y x ∧
      (loss w y (mean w y) = loss w y x ↔ x = mean w y) := by
  have h : 0 < ∑ i, w i := sum_pos (fun i _ => hp i) univ_nonempty
  let m := mean w y
  have center : ∑ i, w i * (m-y i) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ h.ne')
  intro x
  have id : loss w y x = loss w y m + (x-m)^2 * ∑ i, w i := by
    calc
      _ = loss w y m + (x-m)^2 * (∑ i, w i) + 2*(x-m) * (∑ i, w i * (m-y i)) := by
        unfold loss
        rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [center,mul_zero,add_zero]
  rw [id]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.le),?_⟩
  change loss w y m = loss w y m + (x-m)^2 * ∑ i, w i ↔ x = m
  rw [eq_comm,add_eq_left,mul_eq_zero,or_iff_left h.ne',sq_eq_zero_iff,sub_eq_zero]

theorem loop [Nonempty E] (w f sign : E → ℝ) (hp : ∀ i, 0 < w i)
    (hs : ∀ i, sign i = 1 ∨ sign i = -1) :
    ∃ x : ℝ, ∀ z : ℝ, (∑ i, (f i + sign i*x)^2 / w i) ≤
      ∑ i, (f i + sign i*z)^2 / w i := by
  let a := fun i => (w i)⁻¹
  let y := fun i => -sign i*f i
  have eq (z : ℝ) : (∑ i, (f i + sign i*z)^2 / w i) = loss a y z := by
    apply sum_congr rfl
    intro i _
    unfold a y
    rcases hs i with h|h <;> rw [h,div_eq_mul_inv] <;> ring
  exact ⟨mean a y,fun z => by
    rw [eq,eq]
    exact (knot a y (fun i => inv_pos.mpr (hp i)) z).1⟩
end
end Arche.Lessons.Astra.LevelsAboveTreatises.BestLocal
