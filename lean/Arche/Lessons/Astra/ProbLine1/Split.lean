import Arche.Lessons.OperatorSemigroups.Heat
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory ProbabilityTheory Module WithLp
open Arche.Lessons.OperatorSemigroups
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.ProbLine1.Split
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Z : Ω → E}

/-- Step 1. The preimage integral of the radial density is unchanged, since
the change of basis preserves both volume and the norm. -/
theorem rotation {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) : HasLaw U (stdGaussian F) (stdGaussian E) := by
  refine ⟨U.continuous.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply U.continuous.measurable hB, Heat.gauss_density, Heat.gauss_density,
    withDensity_apply _ (U.continuous.measurable hB), withDensity_apply _ hB,
    ← (U.measurePreserving.restrict_preimage hB).lintegral_comp (by unfold Heat.rho; fun_prop)]
  simp [Heat.rho, U.toLinearEquiv.finrank_eq]

variable {ι : Type*} [Fintype ι]

theorem of_coordinates {X : Ω → EuclideanSpace ℝ ι}
    (hi : iIndepFun (fun i ω => X ω i) P)
    (h : ∀ i, HasLaw (fun ω => X ω i) (gaussianReal 0 1) P) :
    HasLaw X (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have ht : HasLaw (toLp 2) (stdGaussian (EuclideanSpace ℝ ι))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    ⟨(measurable_toLp _ _).aemeasurable, map_pi_eq_stdGaussian⟩
  exact ht.fun_comp (hi.hasLaw_pi h)

variable [IsProbabilityMeasure P]

private theorem product {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X : Ω → (∀ i, α i)} {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (h : HasLaw X (Measure.pi μ) P) :
    iIndepFun (fun i ω => X ω i) P ∧ ∀ i, HasLaw (fun ω => X ω i) (μ i) P := by
  have m (i) := (measurePreserving_eval (μ := μ) i).hasLaw.fun_comp h
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi m).mpr h, m⟩

theorem coordinates (hZ : HasLaw Z (stdGaussian E) P) (u : OrthonormalBasis ι ℝ E) :
    iIndepFun (fun i ω => ⟪u i, Z ω⟫) P ∧
      ∀ i, HasLaw (fun ω => ⟪u i, Z ω⟫) (gaussianReal 0 1) P := by
  have ho : HasLaw (ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine ⟨(measurable_ofLp _ _).aemeasurable, ?_⟩
    rw [← map_pi_eq_stdGaussian,Measure.map_map (measurable_ofLp _ _) (measurable_toLp _ _)]
    exact Measure.map_id
  simpa only [OrthonormalBasis.repr_apply_apply] using
    product (ho.fun_comp ((rotation u.repr).fun_comp hZ))

/-- Grouping independent scalar coordinates by the subspace they belong to. -/
private theorem blocks {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {X : (Σ i, κ i) → Ω → ℝ} (hi : iIndepFun X P)
    (h : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    iIndepFun (fun i ω (j : κ i) => X ⟨i,j⟩ ω) P ∧
    ∀ i, HasLaw (fun ω (j : κ i) => X ⟨i,j⟩ ω)
      (Measure.pi fun _ => gaussianReal 0 1) P := by
  have hc : HasLaw (MeasurableEquiv.piCurry (fun i (_ : κ i) => ℝ))
      (Measure.pi fun i => Measure.pi fun _ : κ i => gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 1) := by
    refine ⟨(MeasurableEquiv.measurable _).aemeasurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry (fun i (_ : κ i) => gaussianReal 0 1)
  exact product (hc.fun_comp (hi.hasLaw_pi h))

variable {V : ι → Submodule ℝ E}

/-- Step 2. Collect orthonormal bases, then reconstruct each projection from
its own block of coordinates. The same blocks split the norm and dimension. -/
theorem parts (hZ : HasLaw Z (stdGaussian E) P)
    (ho : OrthogonalFamily ℝ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hd : (⨆ i, V i) = ⊤) :
    iIndepFun (fun i ω => (V i).starProjection (Z ω)) P ∧
    (∀ i, HasLaw (fun ω => (V i).orthogonalProjectionOnto (Z ω)) (stdGaussian (V i)) P) ∧
    (∀ z : E, ‖z‖^2 = ∑ i, ‖(V i).starProjection z‖^2) ∧
    finrank ℝ E = ∑ i, finrank ℝ (V i) := by
  classical
  have hD : DirectSum.IsInternal V := ho.isInternal_iff.mpr (by simp [hd])
  let κ (i : ι) := Fin (finrank ℝ (V i))
  let B (i : ι) : OrthonormalBasis (κ i) ℝ (V i) := stdOrthonormalBasis ℝ (V i)
  let U := hD.collectedOrthonormalBasis ho B
  have axis (i : ι) (j : κ i) : U ⟨i,j⟩ = (B i j : E) := by
    simp [U,DirectSum.IsInternal.collectedOrthonormalBasis]
  let block (i : ι) (z : E) (j : κ i) := ⟪U ⟨i,j⟩, z⟫
  have repr (i : ι) (z : E) :
      toLp 2 (block i z) = (B i).repr ((V i).orthogonalProjectionOnto z) := by
    ext j
    simp only [block, axis, OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  let R (i : ι) (x : κ i → ℝ) := (B i).repr.symm (toLp 2 x)
  have recov (i : ι) (z : E) : R i (block i z) = (V i).orthogonalProjectionOnto z := by
    simp [R, repr]
  obtain ⟨hi,h⟩ := coordinates hZ U
  have hb : iIndepFun (fun i ω => block i (Z ω)) P ∧
      ∀ i, HasLaw (fun ω => block i (Z ω)) (Measure.pi fun _ => gaussianReal 0 1) P :=
    blocks hi h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have m (i) : Measurable (fun x => (R i x : E)) := by
      unfold R
      fun_prop
    simpa only [Function.comp_def, recov, Submodule.starProjection_apply] using
      hb.1.comp (fun i x => (R i x : E)) m
  · intro i
    have ht : HasLaw (toLp 2) (stdGaussian (EuclideanSpace ℝ (κ i)))
        (Measure.pi fun _ => gaussianReal 0 1) :=
      ⟨(measurable_toLp _ _).aemeasurable, map_pi_eq_stdGaussian⟩
    have hr : HasLaw (fun ω => R i (block i (Z ω))) (stdGaussian (V i)) P :=
      (rotation (B i).repr.symm).fun_comp (ht.fun_comp (hb.2 i))
    simpa only [recov] using hr
  · intro z
    rw [← U.sum_sq_norm_inner_right, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Submodule.starProjection_apply, Submodule.norm_coe, axis, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      (B i).sum_sq_norm_inner_right ((V i).orthogonalProjectionOnto z)
  · rw [finrank_eq_card_basis U.toBasis]
    simp [κ]

private lemma pair (hZ : HasLaw Z (stdGaussian E) P) (W : Submodule ℝ E) :
    IndepFun (fun ω => W.starProjection (Z ω)) (fun ω => Wᗮ.starProjection (Z ω)) P ∧
    HasLaw (fun ω => W.orthogonalProjectionOnto (Z ω)) (stdGaussian W) P := by
  have h := parts hZ (Submodule.orthogonalFamily_self W)
    (by rw [iSup_bool_eq]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection)
  constructor
  · simpa only [Bool.cond_true,Bool.cond_false] using! h.1.indepFun (show true ≠ false by decide)
  · simpa only [Bool.cond_true] using! h.2.1 true

theorem indep (hZ : HasLaw Z (stdGaussian E) P) (W : Submodule ℝ E) :
    IndepFun (fun ω => W.starProjection (Z ω)) (fun ω => Wᗮ.starProjection (Z ω)) P :=
  (pair hZ W).1

theorem chi (hZ : HasLaw Z (stdGaussian E) P) (W : Submodule ℝ E) :
    HasLaw (fun ω => ‖W.starProjection (Z ω)‖^2)
      ((stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ W)))).map fun z => ‖z‖^2) P := by
  have m := (rotation (stdOrthonormalBasis ℝ W).repr).fun_comp (pair hZ W).2
  have f : HasLaw (fun z : EuclideanSpace ℝ (Fin (finrank ℝ W)) => ‖z‖^2)
      ((stdGaussian _).map fun z => ‖z‖^2) (stdGaussian _) := ⟨by fun_prop,rfl⟩
  simpa only [LinearIsometryEquiv.norm_map, Submodule.starProjection_apply, Submodule.norm_coe] using f.fun_comp m

/-- The projections theorem, starting with the scalar normal hypotheses.
The coordinate law is stated for arbitrary orthonormal bases, including
the empty basis. The chi-squared law is the squared norm pushforward. -/
theorem split {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hi : iIndepFun (fun i ω => X ω i) P)
    (h : ∀ i, HasLaw (fun ω => X ω i) (gaussianReal 0 1) P)
    (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ho : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hd : (⨆ i, W i) = ⊤) :
    iIndepFun (fun i ω => (W i).starProjection (X ω)) P ∧
    (∀ i, ∀ {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ (W i)),
      let c := fun j ω => ⟪b j, (W i).orthogonalProjectionOnto (X ω)⟫
      iIndepFun c P ∧ (∀ j, HasLaw (c j) (gaussianReal 0 1) P) ∧
        ∀ ω, ‖(W i).starProjection (X ω)‖^2 = ∑ j, (c j ω)^2) ∧
    (∀ i, HasLaw (fun ω => ‖(W i).starProjection (X ω)‖^2)
      ((stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ (W i))))).map fun z => ‖z‖^2) P) ∧
    (∀ ω, ‖X ω‖^2 = ∑ i, ‖(W i).starProjection (X ω)‖^2) ∧
    n = ∑ i, finrank ℝ (W i) := by
  have hx := of_coordinates hi h
  obtain ⟨ind, laws, norm, dim⟩ := parts hx ho hd
  refine ⟨ind, ?_, fun i => chi hx (W i), fun ω => norm (X ω), by simpa using dim⟩
  intro i κ _ b c
  obtain ⟨indc, hc⟩ := coordinates (laws i) b
  refine ⟨indc, hc, fun ω => ?_⟩
  simpa only [c, Submodule.starProjection_apply, Submodule.norm_coe, Real.norm_eq_abs, sq_abs]
    using (b.sum_sq_norm_inner_right ((W i).orthogonalProjectionOnto (X ω))).symm

end
end Arche.Lessons.Astra.ProbLine1.Split
