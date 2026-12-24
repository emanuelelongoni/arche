import Arche.Lessons.Manifolds.LocalForm

/-! The preimage of a regular value is a closed submanifold, and its tangent spaces are the
kernels of the derivatives. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.LocalForm
open Arche.Lessons.Manifolds.Frobenius (shift)
namespace Arche.Lessons.Manifolds.RegularValue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] {f : M → N}

/-- All points over `y` are regular. -/
def IsRegularValue (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (f : M → N)
    (y : N) : Prop := ∀ p, f p = y → Surjective (mfderiv I J f p)

/-- The number of coordinates of the preimage. -/
abbrev codim (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] : ℕ := Module.finrank ℝ E - Module.finrank ℝ E'

/-- The last coordinates are written first. -/
def swap (k n : ℕ) : PartialDiffeomorph 𝓘(ℝ, Coord n k) 𝓘(ℝ, Coord k n) (Coord n k) (Coord k n) ∞ :=
  shift (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) (Fin k → ℝ)) 0

/-- Step 1. Near a solution the solutions are a coordinate plane. -/
theorem submanifold (hf : ContMDiff I J ∞ f) {y : N} (hy : IsRegularValue I J f y) :
    IsSubmanifold I (Module.finrank ℝ E - Module.finrank ℝ E') (Module.finrank ℝ E')
      (f ⁻¹' {y}) := by
  intro p hp
  replace hp : f p = y := hp
  let B : E' ≃L[ℝ] (Fin (Module.finrank ℝ E') → ℝ) :=
    .ofFinrankEq (by rw [Module.finrank_fin_fun])
  let ψ : Chart J N (Fin (Module.finrank ℝ E') → ℝ) := (centred J y).trans (shift B 0)
  have hψ : y ∈ ψ.source := ⟨mem_centred y, trivial⟩
  have h0 : ψ y = 0 := by
    change B (centred J y y - 0) = 0
    rw [centred_apply, sub_zero, map_zero]
  obtain ⟨-, φ, h1, -, h2, h3⟩ :=
    (localForm hf).1 p (hy p hp) ψ (by rwa [hp]) (by rw [hp, h0])
  have hs : ∀ x, x ∈ (φ.trans (swap _ _)).source ↔ x ∈ φ.source := fun x => and_iff_left trivial
  refine ⟨φ.trans (swap _ _), (hs p).2 h1, fun x hx => ?_⟩
  rw [hs] at hx
  have h4 : ((φ.trans (swap _ _)) x).2 = (φ x).1 := congrArg Prod.fst (sub_zero (φ x))
  rw [h4, ← h3 x hx]
  constructor
  · intro h; rw [show f x = y from h, h0]
  · intro h; exact ψ.injOn (h2 hx) hψ (h.trans h0.symm)

/-- Step 2, the inclusion: along a curve in the preimage `f` is constant. -/
theorem tangent_sub (hf : ContMDiff I J ∞ f) {y : N} {p : M} {v : TangentSpace I p}
    (hv : v ∈ TangentVectors I (f ⁻¹' {y}) p) : mfderiv I J f p v = 0 := by
  obtain ⟨γ, hγ, rfl, hin, hd⟩ := hv
  have h1 := mfderiv_comp_apply (0 : ℝ) ((hf (γ 0)).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
  have h2 : f ∘ γ =ᶠ[𝓝 0] fun _ => y := hin
  rw [h2.mfderiv_eq, mfderiv_const] at h1
  exact (congrArg (mfderiv I J f (γ 0)) hd).symm.trans h1.symm

/-- `geo.manifolds.regular-value.proof`. If `y` is a regular value and `L`, its preimage, is not
empty, then `m ≥ n`, and `L` is a closed submanifold of dimension `m - n` with
`T_p L = ker Df(p)`. -/
theorem regularValue [T1Space N] (hf : ContMDiff I J ∞ f) {y : N} (hy : IsRegularValue I J f y)
    (hne : (f ⁻¹' {y}).Nonempty) :
    Module.finrank ℝ E' ≤ Module.finrank ℝ E ∧
      IsSubmanifold I (Module.finrank ℝ E - Module.finrank ℝ E') (Module.finrank ℝ E')
        (f ⁻¹' {y}) ∧
      IsClosed (f ⁻¹' {y}) ∧
      ∀ p ∈ f ⁻¹' {y}, TangentVectors I (f ⁻¹' {y}) p = {v | mfderiv I J f p v = 0} := by
  have hle : Module.finrank ℝ E' ≤ Module.finrank ℝ E := by
    obtain ⟨p, hp⟩ := hne
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv I J f p : E →L[ℝ] E').toLinearMap) (hy p hp)
  refine ⟨hle, submanifold hf hy, isClosed_singleton.preimage hf.continuous, fun p hp => ?_⟩
  obtain ⟨φ, h1, h2⟩ := submanifold hf hy p hp
  -- the two spaces, and their dimensions
  let T : Submodule ℝ E := LinearMap.ker ((ContinuousLinearMap.snd ℝ _ _).comp (d φ p)).toLinearMap
  let A : E →ₗ[ℝ] E' := (mfderiv I J f p : E →L[ℝ] E').toLinearMap
  let K : Submodule ℝ E := LinearMap.ker A
  have hT : ∀ v : E, v ∈ T ↔ v ∈ TangentVectors I (f ⁻¹' {y}) p := fun v =>
    (mem_tangent_iff h2 h1 hp v).symm
  have hTK : T ≤ K := fun v hv => tangent_sub hf ((hT v).1 hv)
  have dT := LinearMap.finrank_range_add_finrank_ker
    ((ContinuousLinearMap.snd ℝ _ _).comp (d φ p)).toLinearMap
  rw [LinearMap.range_eq_top.2 (Prod.snd_surjective.comp (d_bijective φ h1).2), finrank_top,
    Module.finrank_fin_fun] at dT
  have dK := LinearMap.finrank_range_add_finrank_ker A
  rw [LinearMap.range_eq_top.2 (show Surjective A from hy p hp), finrank_top] at dK
  have hEq : T = K := Submodule.eq_of_le_of_finrank_eq hTK (by
    change _ + Module.finrank ℝ T = _ at dT
    change _ + Module.finrank ℝ K = _ at dK
    omega)
  ext v
  exact (hT v).symm.trans (by rw [hEq]; rfl)

end Arche.Lessons.Manifolds.RegularValue
