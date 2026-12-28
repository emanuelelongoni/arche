import Arche.Lessons.Statistics.SteinParadox

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Shrink
open MeasureTheory Arche.Lessons.Statistics.SteinParadox

noncomputable section
def loss {d : ℕ} (μ : Fin d → ℝ) (c : ℝ) (y : Fin d → ℝ) :=
  ∑ i, (y i - c * h y i - μ i)^2

lemma risk {d : ℕ} (hd : 3 ≤ d) (μ : Fin d → ℝ) (c : ℝ) :
    Integrable (loss μ c) (law μ 1) ∧
    (∫ y, loss μ c y ∂law μ 1) =
      d - (2*c*(d-2)-c^2) * ∫ y, 1 / nsq y ∂law μ 1 := by
  have hi := finite zero_lt_one hd μ
  obtain ⟨hp,ep⟩ := plain μ 1
  obtain ⟨hm,em⟩ := mixedSum zero_lt_one hd μ
  have decomp : loss μ c = fun y =>
      (∑ i, (y i - μ i)^2) + (c^2 * (1 / nsq y) - 2*c * ∑ i, (y i - μ i)*h y i) := by
    funext y
    rw [loss, ← sum_h_sq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have corr : Integrable (fun y => c^2 * (1/nsq y) - 2*c * ∑ i, (y i - μ i)*h y i)
      (law μ 1) := (hi.const_mul _).sub (hm.const_mul _)
  rw [decomp]
  refine ⟨hp.add corr, ?_⟩
  rw [integral_add hp corr, integral_sub (hi.const_mul _) (hm.const_mul _),
    integral_const_mul, integral_const_mul, ep, em]
  ring

theorem certificate {d : ℕ} (hd : 3 ≤ d) (μ : Fin d → ℝ) :
    law μ 1 {0} = 0 ∧
    Integrable (fun y => 1 / nsq y) (law μ 1) ∧
    Integrable (fun y => loss μ (d-2) y) (law μ 1) ∧
    (∫ y, loss μ (d-2) y ∂law μ 1) =
      d - (d - 2)^2 * ∫ y, 1 / nsq y ∂law μ 1 ∧
    (∫ y, loss μ (d-2) y ∂law μ 1) < d := by
  obtain ⟨hl,he⟩ := risk hd μ (d-2)
  rw [show 2*((d:ℝ)-2)*(d-2)-(d-2)^2 = (d-2)^2 by ring] at he
  refine ⟨zero_null zero_lt_one (by omega) μ, finite zero_lt_one hd μ, hl, he, ?_⟩
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-2 := by linarith
  rw [he]
  exact sub_lt_self _ (mul_pos (sq_pos_of_pos hp) (positive zero_lt_one hd μ))
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Shrink
