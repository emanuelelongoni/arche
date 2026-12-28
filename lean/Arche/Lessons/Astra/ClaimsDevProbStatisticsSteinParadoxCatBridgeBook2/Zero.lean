import Mathlib

open MeasureTheory ProbabilityTheory

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Zero

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

noncomputable def radiusSq (X : Fin d → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, (X i ω)^2

noncomputable def loss (X : Fin d → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ :=
  ∑ i, ((1 - a / radiusSq X ω) * X i ω)^2

theorem risk (hd : 3 ≤ d) (X : Fin d → Ω → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hinv : ∫ ω, 1 / radiusSq X ω ∂P = 1 / ((d : ℝ) - 2)) (a : ℝ) :
    ∫ ω, loss X a ω ∂P =
      d - (2*a*((d : ℝ)-2) - a^2) * (1 / ((d : ℝ)-2)) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have sq (i : Fin d) : ∫ ω, (X i ω)^2 ∂P = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    exact ((hX i).integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans
      (by simpa using hv)
  have sr : ∫ ω, radiusSq X ω ∂P = d := by
    unfold radiusSq
    rw [integral_finsetSum]
    · simp [sq]
    · intro i _
      by_contra h
      exact one_ne_zero ((sq i).symm.trans (integral_undef h))
  have ir : Integrable (radiusSq X) P := by
    by_contra h
    linarith [integral_undef h]
  have ii : Integrable (fun ω => 1 / radiusSq X ω) P := by
    by_contra h
    exact (ne_of_gt (show 0 < 1 / ((d : ℝ) - 2) from one_div_pos.mpr (by linarith)))
      (hinv.symm.trans (integral_undef h))
  let j : Fin d := ⟨0, by omega⟩
  have hj : ∀ᵐ ω ∂P, X j ω ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    rw [(hX j).measure_eq (p := fun x => x = 0) (measurableSet_singleton _)]
    exact gaussianReal_absolutelyContinuous _ one_ne_zero (measure_singleton _)
  have eq : loss X a =ᵐ[P] fun ω =>
      radiusSq X ω - 2*a + a^2 * (1 / radiusSq X ω) := by
    filter_upwards [hj] with ω hω
    have hp : 0 < radiusSq X ω :=
      Finset.sum_pos' (fun i _ => sq_nonneg (X i ω))
        ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hω⟩
    unfold loss
    simp_rw [mul_pow, ← Finset.mul_sum]
    change (1 - a / radiusSq X ω)^2 * radiusSq X ω = _
    field_simp
    ring
  have isub : Integrable (fun ω => radiusSq X ω - 2*a) P := ir.sub (integrable_const (2*a))
  rw [integral_congr_ae eq,
    integral_add isub (ii.const_mul (a^2)),
    integral_sub ir (integrable_const _), integral_const_mul (a^2), hinv, sr, integral_const]
  simp only [probReal_univ, one_smul]
  have hn : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

theorem gain_at_zero (X : Fin 10 → Ω → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hinv : ∫ ω, 1 / radiusSq X ω ∂P = 1 / 8) :
    (∫ ω, loss X 8 ω ∂P) = 2 ∧ (∫ ω, loss X 4 ω ∂P) = 4 ∧
    (∫ ω, loss X 16 ω ∂P) = 10 := by
  have h := risk (by decide : 3 ≤ 10) X hX (by norm_num at hinv ⊢; exact hinv)
  rw [h, h, h]
  norm_num

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Zero
