import Mathlib
import Arche.Lessons.Statistics.SteinParadox

open MeasureTheory Arche.Lessons.Statistics.SteinParadox
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Divergence

lemma partial_h {d : ℕ} (x : Fin d → ℝ) (hx : x ≠ 0) (i : Fin d) :
    HasDerivAt (fun t => h (Function.update x i t) i) (dh x i) (x i) := by
  let r := ∑ j ∈ Finset.univ.erase i, x j ^ 2
  have E (t : ℝ) : nsq (Function.update x i t) = t^2 + r := by
    unfold nsq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have F : nsq x = (x i)^2 + r := by simpa using E (x i)
  have dn : (x i)^2 + r ≠ 0 := by rw [← F]; exact mt nsq_eq_zero.mp hx
  simp only [h, dh, Function.update_self, E, F]
  refine ((hasDerivAt_id' (x i)).div ((hasDerivAt_pow 2 (x i)).add_const r) dn).congr_deriv ?_
  field_simp
  ring

theorem divergence_and_mean {d : ℕ} :
    (∀ x : Fin d → ℝ, x ≠ 0 →
      ∑ i, deriv (fun t => h (Function.update x i t) i) (x i) = ((d : ℝ)-2) / nsq x) ∧
    (3 ≤ d → Integrable (fun x => 1 / nsq x) (law (0 : Fin d → ℝ) 1) ∧
      (∫ x, 1 / nsq x ∂law (0 : Fin d → ℝ) 1) = 1 / ((d : ℝ)-2)) := by
  constructor
  · intro x hx
    simp_rw [fun i => (partial_h x hx i).deriv]
    rw [divergence, mul_one_div]
  intro hd
  refine ⟨finite one_pos hd _, ?_⟩
  have hz := zero_null one_pos (by omega : 1 ≤ d) (0 : Fin d → ℝ)
  rw [measure_eq_zero_iff_ae_notMem] at hz
  have eq : (∫ x, ∑ i, (x i - (0 : Fin d → ℝ) i) * h x i ∂law (0 : Fin d → ℝ) 1) = 1 := by
    trans ∫ _ : Fin d → ℝ, (1 : ℝ) ∂law (0 : Fin d → ℝ) 1
    · apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp only [h, Pi.zero_apply, sub_zero, ← mul_div_assoc, ← sq, ← Finset.sum_div]
      exact div_self (mt nsq_eq_zero.mp hx)
    · simp
  rw [(mixedSum one_pos hd _).2, one_pow, mul_one] at eq
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [eq_div_iff (by linarith : (d : ℝ)-2 ≠ 0), mul_comm]
  exact eq

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Divergence
