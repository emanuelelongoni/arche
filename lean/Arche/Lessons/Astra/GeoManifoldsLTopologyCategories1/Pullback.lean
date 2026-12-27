import Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Cube
import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Pullback

open Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Cube
open TauCeti MeasureTheory Forms.Stokes
open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {p : ℕ}

private lemma face_mem (i : Fin (p+2)) {x : V p} (hx : x ∈ simplexT p) :
    face i x ∈ simplexT (p+1) := by
  have insert (j : Fin (p+1)) (z : ℝ) (hz : 0 ≤ z) (h : z + ∑ k, x k ≤ 1) :
      ins j z x ∈ simplexT (p+1) := by
    constructor
    · rw [Fin.sum_univ_succAbove _ j]
      simpa [ins] using h
    · intro k
      cases k using j.succAboveCases with
      | x => simpa [ins] using hz
      | p l => simpa [ins] using hx.2 l
  cases i using Fin.cases with
  | zero => exact insert 0 _ (sub_nonneg.mpr hx.1) (by simp)
  | succ j => exact insert j 0 le_rfl (by simpa using hx.1)

private lemma ms : MeasurableSet (simplexT p) := by
  unfold simplexT
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop))

/-- Stokes on the model simplex for a pullback from a manifold. -/
theorem flat (φ : SmoothForm I M ℝ p) (g : V (p+1) → M)
    (hs : ∀ x ∈ simplexT (p+1), ContMDiffAt 𝓘(ℝ, V (p+1)) I ∞ g x) :
    (∫ x in simplexT (p+1), mpullback 𝓘(ℝ, V (p+1)) I g (mextDeriv φ.val) x basis) =
      ∑ i : Fin (p+2), (-1:ℝ)^i.val * ∫ x in simplexT p,
        mpullback 𝓘(ℝ, V p) I (g ∘ face i) φ.val x basis := by
  let W : Form (V (p+1)) p := mpullback 𝓘(ℝ, V (p+1)) I g φ.val
  have sm (x) (hx : x ∈ simplexT (p+1)) : ContDiffAt ℝ ∞ W x := by
    apply contDiffWithinAt_univ.mp
    exact RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      (((φ.contMDiff (g x)).mpullback_form (hs x hx) (by simp)).contMDiffWithinAt)
  refine Eq.trans ?_ ((simplex_stokes W sm).trans ?_)
  · refine setIntegral_congr_fun ms fun x hx => ?_
    have e := mpullback_mextDeriv_at ((hs x hx).of_le (by simp)) (φ := φ.val)
      ((φ.contMDiff _).of_le (by simp))
    rw [e, mextDeriv_eq_extDeriv, density, fderiv_id]
    rfl
  · refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    refine setIntegral_congr_fun ms fun x hx => ?_
    have h := (hs _ (face_mem i hx)).mdifferentiableAt (by simp)
    rw [mpullback_comp_apply_of_hasFDerivAt (face_diff i x).hasFDerivAt h]
    rfl

private abbrev U (p : ℕ) := EuclideanSpace ℝ (Fin p)
private def L (p : ℕ) := (EuclideanSpace.equiv (Fin p) ℝ).symm

private lemma entry (j : Fin p) : L p (basis j) = EuclideanSpace.single j 1 := by
  ext i
  simp [L, basis, PiLp.single_apply]

omit [IsManifold I ∞ M] in
private lemma transfer (s : Set (U p)) (h : MeasurableSet s) (hs : (L p) ⁻¹' s = simplexT p)
    (g : U p → M) (hg : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, U p) I g x)
    (φ : RoughForm I M ℝ p) :
    (∫ y in s, mpullback 𝓘(ℝ, U p) I g φ y (fun j => EuclideanSpace.single j 1)) =
      ∫ x in simplexT p, mpullback 𝓘(ℝ, V p) I (g ∘ L p) φ x basis := by
  have hL : MeasurePreserving (L p) (volume.restrict (simplexT p)) (volume.restrict s) := by
    rw [← hs]
    exact (PiLp.volume_preserving_toLp (Fin p)).restrict_preimage h
  rw [← hL.integral_comp (L p).toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun ms fun x hx => ?_
  have mem : L p x ∈ s := by
    change x ∈ (L p) ⁻¹' s
    rwa [hs]
  rw [mpullback_comp_apply_of_hasFDerivAt (L p).hasFDerivAt (hg _ mem)]
  change _ = mpullback 𝓘(ℝ, U p) I g φ (L p x) (fun j => L p (basis j))
  simp only [entry]

private lemma pre (p : ℕ) : L p ⁻¹' fullSimplex p = simplexT p := by
  ext t
  rw [Set.mem_preimage, mem_fullSimplex_iff, and_comm]
  rfl

private lemma square (i : Fin (p+2)) :
    (simplexMapAmbient i.succAbove) ∘ L p = L (p+1) ∘ face i := by
  funext x
  simp only [Function.comp_apply]
  cases i using Fin.cases with
  | zero =>
    rw [simplexMapAmbient_succAbove_zero]
    simp [face, ins, L]
  | succ j =>
    rw [simplexMapAmbient_succAbove_succ]
    rfl

omit [IsManifold I ∞ M] in
private lemma integrateSimplex (σ : SmoothSimplex I M p) (φ : RoughForm I M ℝ p)
    (g : U p → M) (hg : ∀ x : fullSimplex p, g x = σ.toContinuousMap x)
    (hs : ∀ x ∈ fullSimplex p, MDifferentiableAt 𝓘(ℝ, U p) I g x) :
    σ.integral φ =
      ∫ x in simplexT p, mpullback 𝓘(ℝ, V p) I (g ∘ L p) φ x basis := by
  rw [σ.integral_eq_setIntegral_mpullback φ hg hs]
  exact transfer _ (isClosed_fullSimplex _).measurableSet (pre p) g hs φ

/-- Apply the cubical proof to the pullback of a smooth form along any smooth
extension of the simplex. The same coordinate conversion on each face identifies
the boundary integrals with the singular face operators. -/
theorem stokes (σ : SmoothSimplex I M (p+1)) (φ : SmoothForm I M ℝ p)
    {g : EuclideanSpace ℝ (Fin (p+1)) → M}
    (hg : ∀ x : fullSimplex (p+1), g x = σ.toContinuousMap x)
    (hs : ∀ x ∈ fullSimplex (p+1), ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (p+1))) I ∞ g x) :
    σ.integral (mextDerivₗ I p φ).val =
      ∑ i : Fin (p+2), (-1:ℝ)^i.val •
        SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).δ i σ) φ.val := by
  have h (x) (hx : x ∈ simplexT (p+1)) :
      ContMDiffAt 𝓘(ℝ, V (p+1)) I ∞ (g ∘ L (p+1)) x := by
    have mem : L (p+1) x ∈ fullSimplex (p+1) := by
      change x ∈ L (p+1) ⁻¹' fullSimplex (p+1)
      rwa [pre]
    exact (hs _ mem).comp x (L (p+1)).contDiff.contDiffAt.contMDiffAt
  rw [mextDerivₗ_apply, integrateSimplex σ _ g hg (fun x hx =>
    (hs x hx).mdifferentiableAt (by simp)), flat φ _ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 1
  let A := simplexMapAmbient i.succAbove
  have same (x : fullSimplex p) : (g ∘ A) x =
      SmoothSimplex.toContinuousMap ((smoothSingularSubcomplex I M : SSet).δ i σ) x := by
    refine Eq.trans ?_ (σ.toContinuousMap_δ_apply i x).symm
    rw [← hg]
    exact congrArg g (simplexMapAmbient_succAbove_coe i x)
  have diff (x) (hx : x ∈ fullSimplex p) :
      MDifferentiableAt 𝓘(ℝ, U p) I (g ∘ A) x :=
    ((hs _ (mapsTo_simplexMapAmbient _ hx)).mdifferentiableAt (by simp)).comp x
      A.hasFDerivAt.differentiableAt.mdifferentiableAt
  rw [integrateSimplex _ φ.val (g ∘ A) same diff, Function.comp_assoc, Function.comp_assoc]
  unfold A
  rw [square]

end
end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Pullback
