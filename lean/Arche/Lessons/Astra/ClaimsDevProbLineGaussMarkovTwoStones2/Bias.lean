import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

open MeasureTheory ProbabilityTheory Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ}

theorem a_little_wrong (Y : Ω → ℝ) (m : ℝ) (h : MemLp Y 2 P)
    (hm : P[Y] = m) (hv : Var[Y; P] = 1) :
    let T := fun ω => (9/10:ℝ)*Y ω
    (∫ ω, (Y ω-m)^2 ∂P) = 1 ∧ (∫ ω, (T ω-m)^2 ∂P) = 81/100 + m^2/100 ∧
    ((∫ ω, (T ω-m)^2 ∂P) < (∫ ω, (Y ω-m)^2 ∂P) ↔ m^2 < 19) ∧
    (P[T] = m ↔ m = 0) := by
  intro T
  rw [variance_eq_integral h.aemeasurable, hm] at hv
  have hd : MemLp (fun ω => Y ω - m) 2 P := h.sub (memLp_const m)
  have he : (∫ ω, Y ω - m ∂P) = 0 := by
    rw [integral_sub (h.integrable one_le_two) (integrable_const m)]
    simp [hm]
  have e : (fun ω => (T ω-m)^2) =
      fun ω => (81/100)*(Y ω-m)^2 - (18*m/100)*(Y ω-m) + m^2/100 := by
    ext ω; unfold T; ring
  have hi : Integrable (fun ω => (81/100)*(Y ω-m)^2 - (18*m/100)*(Y ω-m)) P :=
    (hd.integrable_sq.const_mul _).sub ((hd.integrable one_le_two).const_mul _)
  have hs : (∫ ω, (T ω-m)^2 ∂P) = 81/100 + m^2/100 := by
    rw [e, integral_add hi (integrable_const _),
      integral_sub (hd.integrable_sq.const_mul _) ((hd.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul, hv, he]
    simp
  refine ⟨hv, hs, ?_, ?_⟩
  · rw [hv,hs]; constructor <;> intro <;> linarith
  · unfold T; rw [integral_const_mul, hm]; constructor <;> intro <;> linarith

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Bias
