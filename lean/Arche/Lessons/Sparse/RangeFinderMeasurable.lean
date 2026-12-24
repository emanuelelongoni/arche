import Arche.Lessons.Sparse.RangeFinder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.Matrix

/-! The remark of `ana.sparse.matrix-mean.proof`: the projection onto the space spanned by the
columns of `Y` is the limit of `Y (Yᵀ Y + ε I)⁻¹ Yᵀ`, and so it is a measurable function of `Y`. -/

namespace Arche.Lessons.Sparse.RangeFinderMeasurable

open Matrix Module WithLp Filter Topology MeasureTheory
open Arche.Lessons.Sparse.RangeFinder

noncomputable section

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix `Y (Yᵀ Y + ε I)⁻¹ Yᵀ`. -/
def approx (ε : ℝ) (Y : Matrix ι κ ℝ) : Matrix ι ι ℝ := Y * (Yᵀ * Y + ε • 1)⁻¹ * Yᵀ


/-- The matrix `P` acts as the projection. -/
lemma rangeProj_mulVec (Y : Matrix ι κ ℝ) (x : ι → ℝ) :
    toLp 2 (rangeProj Y *ᵥ x) = (colSpan Y).starProjection (toLp 2 x) := by
  have h := colV_rangeProj_mul Y (Matrix.of fun i (_ : Unit) => x i) ()
  refine Eq.trans ?_ h
  ext i
  simp [colV, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- On an eigenvector of `Y Yᵀ` with the eigenvalue `t`, the approximation is `t / (t + ε)`. -/
lemma approx_eigen (Y : Matrix ι κ ℝ) {w : ι → ℝ} {t ε : ℝ} (hw : (Y * Yᵀ) *ᵥ w = t • w)
    (ht : 0 ≤ t) (hε : 0 < ε) : approx ε Y *ᵥ w = (t / (t + ε)) • w := by
  have pd : (Yᵀ * Y + ε • 1).PosDef := by
    have h1 : (Yᵀ * Y).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self Y
    exact PosDef.posSemidef_add h1 (PosDef.one.smul hε)
  have det : IsUnit (Yᵀ * Y + ε • 1).det := pd.det_pos.ne'.isUnit
  have h : (Yᵀ * Y + ε • 1) *ᵥ (Yᵀ *ᵥ w) = (t + ε) • (Yᵀ *ᵥ w) := by
    rw [add_mulVec, ← mulVec_mulVec, mulVec_mulVec w Y, hw, mulVec_smul, smul_mulVec, one_mulVec,
      add_smul]
  have h2 : (Yᵀ * Y + ε • 1)⁻¹ *ᵥ (Yᵀ *ᵥ w) = (t + ε)⁻¹ • (Yᵀ *ᵥ w) := by
    have h3 := congrArg (fun z => (t + ε)⁻¹ • ((Yᵀ * Y + ε • 1)⁻¹ *ᵥ z)) h
    simp only [mulVec_smul, smul_smul] at h3
    rw [inv_mul_cancel₀ (by positivity), one_smul, mulVec_mulVec _ _ (_ + _),
      nonsing_inv_mul _ det, one_mulVec] at h3
    exact h3.symm
  rw [approx, ← mulVec_mulVec, ← mulVec_mulVec, h2, mulVec_smul, mulVec_mulVec, hw, smul_smul]
  congr 1
  field_simp


lemma proj_eigen (Y : Matrix ι κ ℝ) {w : ι → ℝ} {t : ℝ} (hw : (Y * Yᵀ) *ᵥ w = t • w) :
    rangeProj Y *ᵥ w = if t = 0 then 0 else w := by
  apply (WithLp.toLp_injective 2)
  rw [rangeProj_mulVec]
  split_ifs with h
  · have h0 : Yᵀ *ᵥ w = 0 := by
      have := (Matrix.self_mul_conjTranspose_mulVec_eq_zero Y w).mp (by simpa [h] using hw)
      simpa using this
    rw [show toLp 2 (0 : ι → ℝ) = 0 from rfl, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have := congrFun h0 j
      simpa [colV, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm] using this
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  · rw [Submodule.starProjection_eq_self_iff]
    have e : toLp 2 w = colV (Y * Matrix.of fun j (_ : Unit) => t⁻¹ * (Yᵀ *ᵥ w) j) () := by
      ext i
      have := congrFun hw i
      rw [← mulVec_mulVec] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [colV, Matrix.mul_apply, Matrix.of_apply]
      rw [eq_comm, ← mul_right_inj' h, ← this, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e]
    exact colV_mul_mem _ _ _

/-- The projection is the limit. -/
theorem approx_tendsto (Y : Matrix ι κ ℝ) :
    Tendsto (fun ε => approx ε Y) (𝓝[>] 0) (𝓝 (rangeProj Y)) := by
  have hS : (Y * Yᵀ).IsHermitian := by simpa using isHermitian_mul_conjTranspose_self Y
  have psd : (Y * Yᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose Y
  have vec (x : ι → ℝ) : Tendsto (fun ε => approx ε Y *ᵥ x) (𝓝[>] 0) (𝓝 (rangeProj Y *ᵥ x)) := by
    let b := hS.eigenvectorBasis
    have hx : x = ∑ i, b.repr (toLp 2 x) i • ⇑(b i) := by
      have := congrArg (fun z : EuclideanSpace ℝ ι => ofLp z) (b.sum_repr (toLp 2 x))
      simpa using this.symm
    rw [hx]
    simp only [mulVec_sum, mulVec_smul]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_smul ?_ _
    have hw := hS.mulVec_eigenvectorBasis i
    have h0 := psd.eigenvalues_nonneg i
    rw [proj_eigen Y hw]
    have ev : (fun ε => (hS.eigenvalues i / (hS.eigenvalues i + ε)) • ⇑(b i)) =ᶠ[𝓝[>] 0]
        fun ε => approx ε Y *ᵥ ⇑(b i) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (approx_eigen Y hw h0 hε).symm
    refine Tendsto.congr' ev ?_
    split_ifs with h
    · simp [h]
    · have : Tendsto (fun ε => hS.eigenvalues i / (hS.eigenvalues i + ε)) (𝓝[>] 0)
          (𝓝 (hS.eigenvalues i / (hS.eigenvalues i + 0))) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using h)
      rw [add_zero, div_self h] at this
      simpa using this.smul_const (⇑(b i))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have := (tendsto_pi_nhds.mp (vec (Pi.single j 1))) i
  simpa using this

/-- The entries of the projection are measurable functions of the entries of `Y`. -/
theorem measurable_rangeProj (i j : ι) :
    Measurable fun Y : ι → κ → ℝ => rangeProj (Matrix.of Y) i j := by
  have hc (N : ℕ) : Measurable fun Y : ι → κ → ℝ => approx (1 / ((N : ℝ) + 1)) (Matrix.of Y) i j := by
    have cY : Continuous fun Y : ι → κ → ℝ => Matrix.of Y := continuous_id
    have cT : Continuous fun Y : ι → κ → ℝ => (Matrix.of Y)ᵀ := cY.matrix_transpose
    have cG : Continuous fun Y : ι → κ → ℝ =>
        (Matrix.of Y)ᵀ * Matrix.of Y + (1 / ((N : ℝ) + 1)) • 1 :=
      (cT.matrix_mul cY).add continuous_const
    simp only [approx, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    exact cG.matrix_det.measurable.inv.mul
      (((cY.matrix_mul cG.matrix_adjugate).matrix_mul cT).matrix_elem i j).measurable
  refine measurable_of_tendsto_metrizable hc (tendsto_pi_nhds.mpr fun Y => ?_)
  have h := (approx_tendsto (Matrix.of Y)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun N : ℕ => (Nat.one_div_pos_of_nat (n := N) : 0 < 1 / ((N : ℝ) + 1))⟩)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

end

end Arche.Lessons.Sparse.RangeFinderMeasurable
