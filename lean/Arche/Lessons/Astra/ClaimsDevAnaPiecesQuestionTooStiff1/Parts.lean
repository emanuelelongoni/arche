import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Parts

open MeasureTheory Set Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

private lemma mem {F : Type} [NormedAddCommGroup F] (o : IsOpen square)
    (b : Bornology.IsBounded square) {f : P → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict square) := by
  have : IsFiniteMeasure (volume.restrict square) := ⟨by
    simpa using (b.measure_lt_top (μ := volume))⟩
  obtain ⟨C,hC⟩ := b.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem o.measurableSet] with x hx using hC x (subset_closure hx)

theorem parts {u : P → ℝ} {g : P → P} (hu : Rep square u g) (o : IsOpen square)
    (b : Bornology.IsBounded square) (v : P → ℝ) (hv : ContDiff ℝ 1 v) (i : Fin 2) :
    (∫ x in square, g x i * v x) = -(∫ x in square, u x * gradient v x i) := by
  let w : P := EuclideanSpace.single i 1
  have cd : Continuous (fun x => fderiv ℝ v x w) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have m₁ : MemLp (fun x => v x • w) 2 (volume.restrict square) :=
    mem o b (hv.continuous.smul continuous_const)
  have m₂ := mem o b cd
  let A := m₁.toLp _
  let B := m₂.toLp _
  have first (r : G2 square) (k : P → P) (hk : r =ᵐ[volume.restrict square] k) :
      ⟪A,r⟫ = ∫ x in square, k x i * v x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m₁.coeFn_toLp, hk] with x ha hr
    unfold A
    rw [ha, hr, real_inner_smul_left, real_inner_comm]
    simp [w, EuclideanSpace.inner_single_right, mul_comm]
  have second (r : L2 square) (f : P → ℝ) (hf : r =ᵐ[volume.restrict square] f) :
      ⟪B,r⟫ = ∫ x in square, f x * gradient v x i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m₂.coeFn_toLp, hf] with x hb hr
    unfold B
    rw [hb, hr]
    exact congrArg (f x * ·) (Arche.Lessons.SobolevSpaces.Basic.grad_apply v x i).symm
  obtain ⟨p,hp,h₁,h₂⟩ := hu
  rw [← first p.2 _ h₂, ← second p.1 _ h₁]
  have cl : IsClosed {q : L2 square × G2 square | ⟪A, q.2⟫ = -⟪B, q.1⟫} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  refine closure_minimal ?_ cl hp
  rintro r ⟨φ,hφ,r₁,r₂⟩
  change ⟪A, r.2⟫ = -⟪B, r.1⟫
  rw [first _ _ r₂, second _ _ r₁]
  have cφ := hφ.smooth.continuous
  have cd' : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have sd : HasCompactSupport (fun x => fderiv ℝ φ x w) :=
    (hφ.compact.fderiv ℝ).comp_left (g := fun L : P →L[ℝ] ℝ => L w) rfl
  have coord (f : P → ℝ) (x : P) : gradient f x i = fderiv ℝ f x w :=
    Arche.Lessons.SobolevSpaces.Basic.grad_apply f x i
  simp_rw [coord, mul_comm _ (v _), mul_comm (φ _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := square) (fun x hx => by
      have z : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (hφ.inside (tsupport_fderiv_subset ℝ h))
      simp [z]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := square) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.inside h), mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cd.mul cφ).integrable_of_hasCompactSupport hφ.compact.mul_left)
    ((hv.continuous.mul cd').integrable_of_hasCompactSupport sd.mul_left)
    ((hv.continuous.mul cφ).integrable_of_hasCompactSupport hφ.compact.mul_left)
    (fun x _ => hv.differentiable (by simp) x)
    (fun x _ => hφ.smooth.differentiable (by simp) x)

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Parts
