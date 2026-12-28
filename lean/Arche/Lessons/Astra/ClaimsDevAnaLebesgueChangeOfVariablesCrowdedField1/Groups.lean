import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Groups
noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal

lemma invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (T : E →ₗ[ℝ] E) (ht : T.det ≠ 0)
    (d : E → ℝ) (hd : Measurable d) (scale : ∀ x, d x = |T.det| * d (T x)) :
    (μ.withDensity (fun x => ENNReal.ofReal (d x))).map T =
      μ.withDensity (fun x => ENNReal.ofReal (d x)) := by
  have mt : Measurable T := T.continuous_of_finiteDimensional.measurable
  ext s hs
  rw [Measure.map_apply mt hs,withDensity_apply _ (mt hs),withDensity_apply _ hs]
  calc
    _ = ENNReal.ofReal |T.det| * ∫⁻ x in T ⁻¹' s, ENNReal.ofReal (d (T x)) ∂μ := by
      have hd' : Measurable (fun x => ENNReal.ofReal (d (T x))) := (hd.comp mt).ennreal_ofReal
      rw [← lintegral_const_mul _ hd']
      exact lintegral_congr (fun x => by rw [scale x, ENNReal.ofReal_mul (abs_nonneg _)])
    _ = _ := by
      rw [← setLIntegral_map hs hd.ennreal_ofReal mt,
        Measure.map_linearMap_addHaar_eq_smul_addHaar μ ht,
        Measure.restrict_smul, lintegral_smul_measure,smul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),abs_inv,
        mul_inv_cancel₀ (abs_ne_zero.mpr ht), ENNReal.ofReal_one, one_mul]

/-- The two columns, with product Lebesgue measure on the four real entries. -/
abbrev V := (Fin 2 → ℝ) × (Fin 2 → ℝ)
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def mat (x : V) : M := !![x.1 0,x.2 0;x.1 1,x.2 1]
def left (A : M) : V →ₗ[ℝ] V := A.mulVecLin.prodMap A.mulVecLin

lemma mat_left (A : M) (x : V) : mat (left A x) = A * mat x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,left,Matrix.mul_apply,Fin.sum_univ_two]

lemma jacobian (A : M) : (left A).det = A.det ^ 2 := by
  rw [left, LinearMap.det_prodMap, Matrix.det_mulVecLin, pow_two]

/-- Real division extends the density by zero to singular matrices. -/
def gl : Measure V := volume.withDensity fun x => ENNReal.ofReal (1 / (mat x).det ^ 2)

/-- ofReal sets the density to zero off the positive half-line. -/
def pos : Measure ℝ := volume.withDensity fun x : ℝ => ENNReal.ofReal (1 / x)

theorem matrix_invariant (A : M) (ha : A.det ≠ 0) : gl.map (left A) = gl := by
  have : (volume : Measure V).IsAddHaarMeasure := by
    have : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  unfold gl
  refine invariant volume (left A) (by rw [jacobian]; exact pow_ne_zero _ ha) _ ?_ ?_
  · simp only [mat,det_fin_two]
    fun_prop
  · intro x
    rw [jacobian, abs_of_nonneg (sq_nonneg _),mat_left,det_mul,mul_pow]
    simp only [one_div,_root_.mul_inv_rev]
    rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero 2 ha),mul_one]

theorem positive_invariant (a : ℝ) (ha : 0 < a) : pos.map (fun x => a*x) = pos := by
  unfold pos
  refine invariant volume (LinearMap.mulLeft ℝ a) (by simpa using ha.ne') _ (by fun_prop) ?_
  intro x
  simp only [LinearMap.det_mulLeft,abs_of_pos ha,LinearMap.mulLeft_apply,one_div,_root_.mul_inv_rev]
  rw [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one]

theorem certificate :
    (∀ A : M, A.det ≠ 0 → gl.map (left A) = gl) ∧
    (∀ a : ℝ, 0 < a → pos.map (fun x => a*x) = pos) :=
  ⟨matrix_invariant,positive_invariant⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Groups
