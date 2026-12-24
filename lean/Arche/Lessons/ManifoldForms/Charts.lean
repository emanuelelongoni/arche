import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Arche.Lessons.ManifoldForms.Wedge

/-! Forms on a manifold, with or without boundary, read in charts. The tangent space `T_pM` is
Mathlib's `TangentSpace I p`, which is a copy of the model space `E`. So a form of degree `k` is a
map from `M` to the alternating functions on `E` that is smooth in all charts of the maximal atlas.
At points of the boundary the derivatives are those within the image `range I` of the model. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Charts
open Wedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  {k l : ℕ}

lemma one_atlas {φ : OpenPartialHomeomorph M H} (h : φ ∈ maximalAtlas I ∞ M) :
    φ ∈ maximalAtlas I 1 M := maximalAtlas_subset_of_le (by simp) h

/-- The form `(φ⁻¹)^* w` on the image of a chart. -/
def read (I : ModelWithCorners ℝ E H) (φ : OpenPartialHomeomorph M H) (w : M → Λ E k) (x : E) : Λ E k :=
  (w ((φ.extend I).symm x)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) I (φ.extend I).symm (range I) x)

/-- Smooth in each chart. -/
def Smooth (I : ModelWithCorners ℝ E H) (w : M → Λ E k) : Prop :=
  ∀ φ ∈ maximalAtlas I ∞ M, ∀ x ∈ (φ.extend I).target, ContDiffWithinAt ℝ ∞ (read I φ w) (range I) x

/-- The derivative of a map, as a map between the model spaces. -/
def D (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H) (f : N → M) (p : N) : F →L[ℝ] E :=
  mfderiv J I f p

/-- The pullback. -/
def pull (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H) (f : N → M) (w : M → Λ E k)
    (p : N) : Λ F k := (w (f p)).compContinuousLinearMap (D J I f p)

/-- The derivative of a chart. -/
def dc (I : ModelWithCorners ℝ E H) (φ : OpenPartialHomeomorph M H) (p : M) : E →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (φ.extend I) p

/-- The derivative of the inverse of a chart. -/
def ic (I : ModelWithCorners ℝ E H) (φ : OpenPartialHomeomorph M H) (x : E) : E →L[ℝ] E :=
  mfderivWithin 𝓘(ℝ, E) I (φ.extend I).symm (range I) x

lemma ic_dc {φ : OpenPartialHomeomorph M H} (h : φ ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ φ.source) :
    (ic I φ (φ.extend I p)).comp (dc I φ p) = .id ℝ E :=
  mfderivWithin_extend_symm_comp_mfderiv_extend' (one_atlas h) hp

lemma dc_ic {φ : OpenPartialHomeomorph M H} (h : φ ∈ maximalAtlas I ∞ M) {p : M} (hp : p ∈ φ.source) :
    (dc I φ p).comp (ic I φ (φ.extend I p)) = .id ℝ E :=
  mfderiv_extend_comp_mfderivWithin_extend_symm' (one_atlas h) (by rwa [φ.extend_source])

lemma leftInv {φ : OpenPartialHomeomorph M H} {p : M} (hp : p ∈ φ.source) :
    (φ.extend I).symm (φ.extend I p) = p := (φ.extend I).left_inv (by rwa [φ.extend_source])

lemma symm_mem {φ : OpenPartialHomeomorph M H} {x : E} (hx : x ∈ (φ.extend I).target) :
    (φ.extend I).symm x ∈ φ.source := by
  have := (φ.extend I).map_target hx; rwa [φ.extend_source] at this

lemma rightInv {φ : OpenPartialHomeomorph M H} {x : E} (hx : x ∈ (φ.extend I).target) :
    φ.extend I ((φ.extend I).symm x) = x := (φ.extend I).right_inv hx

lemma image_mem {φ : OpenPartialHomeomorph M H} {p : M} (hp : p ∈ φ.source) :
    φ.extend I p ∈ (φ.extend I).target := (φ.extend I).map_source (by rwa [φ.extend_source])

lemma in_range {φ : OpenPartialHomeomorph M H} {p : M} : φ.extend I p ∈ range I := ⟨φ p, rfl⟩

lemma comp_comp' {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
    [NormedSpace ℝ K] (a : Λ E k) (A : G →L[ℝ] E) (B : K →L[ℝ] G) :
    (a.compContinuousLinearMap A).compContinuousLinearMap B = a.compContinuousLinearMap (A.comp B) := rfl

lemma comp_id' (a : Λ E k) : a.compContinuousLinearMap (.id ℝ E) = a := rfl

/-- A form is recovered from its expression in a chart. -/
lemma read_back {φ : OpenPartialHomeomorph M H} (h : φ ∈ maximalAtlas I ∞ M) {p : M}
    (hp : p ∈ φ.source) (w : M → Λ E k) :
    (read I φ w (φ.extend I p)).compContinuousLinearMap (dc I φ p) = w p := by
  change ((w _).compContinuousLinearMap (ic I φ _)).compContinuousLinearMap _ = _
  rw [comp_comp', ic_dc h hp, comp_id', leftInv hp]

/-- The points near `φ(p)` are images of points near `p`. -/
lemma near {φ : OpenPartialHomeomorph M H} {p : M} (hp : p ∈ φ.source) {P : M → Prop}
    (hP : ∀ᶠ q in 𝓝 p, P q) : ∀ᶠ x in 𝓝[range I] (φ.extend I p),
      x ∈ (φ.extend I).target ∧ P ((φ.extend I).symm x) := by
  rw [← φ.map_extend_nhds hp, eventually_map]
  filter_upwards [hP, φ.open_source.mem_nhds hp] with q h1 h2
  exact ⟨image_mem h2, by rwa [leftInv h2]⟩

/-- A map between manifolds in charts. -/
def loc (J : ModelWithCorners ℝ F H') (I : ModelWithCorners ℝ E H) (χ : OpenPartialHomeomorph N H')
    (ψ : OpenPartialHomeomorph M H) (f : N → M) (x : F) : E := ψ.extend I (f ((χ.extend J).symm x))

section
variable {f : N → M} {χ : OpenPartialHomeomorph N H'} {ψ : OpenPartialHomeomorph M H} {p : N}

lemma loc_smooth (hf : ContMDiff J I ∞ f) (hχ : χ ∈ maximalAtlas J ∞ N) (hψ : ψ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hfp : f p ∈ ψ.source) :
    ContDiffWithinAt ℝ ∞ (loc J I χ ψ f) (range J) (χ.extend J p) := by
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  have h1 : ContMDiffWithinAt 𝓘(ℝ, F) J ∞ (χ.extend J).symm (range J) (χ.extend J p) :=
    (contMDiffOn_extend_symm hχ _ ⟨χ p, χ.map_source hp, rfl⟩).mono_of_mem_nhdsWithin
      (χ.extend_image_target_mem_nhds hp)
  have h2 : ContMDiffAt J I ∞ f ((χ.extend J).symm (χ.extend J p)) := hf _
  have h3 : ContMDiffAt I 𝓘(ℝ, E) ∞ (ψ.extend I) (f ((χ.extend J).symm (χ.extend J p))) := by
    rw [leftInv hp]; exact ψ.contMDiffAt_extend hψ hfp
  exact ContMDiffAt.comp_contMDiffWithinAt (g := ψ.extend I) (f := f ∘ (χ.extend J).symm) _ h3
    (h2.comp_contMDiffWithinAt _ h1)

/-- The chain rule: the derivative of the map in charts. -/
lemma loc_deriv (hf : ContMDiff J I ∞ f) (hχ : χ ∈ maximalAtlas J ∞ N) (hψ : ψ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hfp : f p ∈ ψ.source) :
    fderivWithin ℝ (loc J I χ ψ f) (range J) (χ.extend J p) =
      (dc I ψ (f p)).comp ((D J I f p).comp (ic J χ (χ.extend J p))) := by
  have hx := leftInv (I := J) hp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, F) (range J) (χ.extend J p) := J.uniqueMDiffOn _ in_range
  have h1 : MDifferentiableWithinAt 𝓘(ℝ, F) J (χ.extend J).symm (range J) (χ.extend J p) :=
    mdifferentiableWithinAt_extend_symm (one_atlas hχ) (image_mem hp)
  have h2 : MDifferentiableAt J I f p := (hf p).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt I 𝓘(ℝ, E) (ψ.extend I) (f p) :=
    ψ.mdifferentiableAt_extend (one_atlas hψ) hfp
  have e1 := mfderiv_comp_mfderivWithin_of_eq (h3.comp p h2) h1 hu hx
  rw [mfderiv_comp p h3 h2] at e1
  have e2 : (mfderivWithin 𝓘(ℝ, F) 𝓘(ℝ, E) (loc J I χ ψ f) (range J) (χ.extend J p) : F →L[ℝ] E) =
    fderivWithin ℝ (loc J I χ ψ f) (range J) (χ.extend J p) := mfderivWithin_eq_fderivWithin
  rw [← e2]
  exact e1

/-- The pullback in charts is the pullback by the map in charts. With `f = id` this is the change
of charts. -/
lemma read_pull (hf : ContMDiff J I ∞ f) (hχ : χ ∈ maximalAtlas J ∞ N) (hψ : ψ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hfp : f p ∈ ψ.source) (w : M → Λ E k) :
    read J χ (pull J I f w) (χ.extend J p) =
      (read I ψ w (loc J I χ ψ f (χ.extend J p))).compContinuousLinearMap
        (fderivWithin ℝ (loc J I χ ψ f) (range J) (χ.extend J p)) := by
  have e : loc J I χ ψ f (χ.extend J p) = ψ.extend I (f p) := by unfold loc; rw [leftInv hp]
  rw [loc_deriv hf hχ hψ hp hfp, e, ← comp_comp', read_back hψ hfp]
  unfold read pull
  rw [leftInv hp]; rfl

lemma read_pull_near (hf : ContMDiff J I ∞ f) (hχ : χ ∈ maximalAtlas J ∞ N)
    (hψ : ψ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (hfp : f p ∈ ψ.source) (w : M → Λ E k) :
    read J χ (pull J I f w) =ᶠ[𝓝[range J] (χ.extend J p)] fun x =>
      (read I ψ w (loc J I χ ψ f x)).compContinuousLinearMap
        (fderivWithin ℝ (loc J I χ ψ f) (range J) x) := by
  filter_upwards [near hp (hf.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hfp))]
    with x hx
  have := read_pull hf hχ hψ (symm_mem hx.1) hx.2 w
  rwa [rightInv hx.1] at this
end

lemma pull_id (w : M → Λ E k) : pull I I id w = w := by
  funext p
  unfold pull D
  rw [mfderiv_id]; rfl

/-- A map with values in the alternating functions is smooth if all its values are. -/
lemma smooth_values {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → Λ E k} {s : Set X}
    {x : X} (h : ∀ v : Fin k → E, ContDiffWithinAt ℝ ∞ (fun y => a y v) s x) :
    ContDiffWithinAt ℝ ∞ a s x := by
  rw [show a = _ from funext fun y => span_words (Module.finBasis ℝ E) (a y)]
  exact ContDiffWithinAt.sum fun s _ => (contDiffWithinAt_const.mul (h _)).smul contDiffWithinAt_const

lemma smooth_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → Λ E k}
    {v : X → Fin k → E} {s : Set X} {x : X} (ha : ContDiffWithinAt ℝ ∞ a s x)
    (hv : ContDiffWithinAt ℝ ∞ v s x) : ContDiffWithinAt ℝ ∞ (fun y => a y (v y)) s x := by
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  exact (L.flipMultilinear.contDiff.contDiffAt.comp_contDiffWithinAt x hv).clm_apply ha

lemma smooth_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → Λ E k}
    {A : X → F →L[ℝ] E} {s : Set X} {x : X} (ha : ContDiffWithinAt ℝ ∞ a s x)
    (hA : ContDiffWithinAt ℝ ∞ A s x) :
    ContDiffWithinAt ℝ ∞ (fun y => (a y).compContinuousLinearMap (A y)) s x :=
  smooth_values fun v => smooth_apply (v := fun y i => A y (v i)) ha
    (contDiffWithinAt_pi.2 fun _ => hA.clm_apply contDiffWithinAt_const)

/-- The pullback of a smooth form is smooth. -/
theorem pull_smooth [IsManifold I ∞ M] {f : N → M} (hf : ContMDiff J I ∞ f) {w : M → Λ E k}
    (hw : Smooth I w) : Smooth J (pull J I f w) := by
  intro χ hχ x hx
  have hp := symm_mem hx
  obtain ⟨p, hp', rfl⟩ : ∃ p, p ∈ χ.source ∧ χ.extend J p = x := ⟨_, hp, rightInv hx⟩
  have hψ : chartAt H (f p) ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas _
  have hfp : f p ∈ (chartAt H (f p)).source := mem_chart_source H _
  have g := loc_smooth hf hχ hψ hp' hfp
  have e : loc J I χ (chartAt H (f p)) f (χ.extend J p) = (chartAt H (f p)).extend I (f p) := by
    unfold loc; rw [leftInv hp']
  refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem (smooth_comp (A := fderivWithin ℝ
    (loc J I χ (chartAt H (f p)) f) (range J)) ?_ ?_) (read_pull_near hf hχ hψ hp' hfp w) in_range
  · refine ContDiffWithinAt.comp (g := read I (chartAt H (f p)) w) (t := range I) _ ?_ g
      fun y _ => in_range
    rw [e]; exact hw _ hψ _ (image_mem hfp)
  · exact g.fderivWithin_right J.uniqueDiffOn (by simp) in_range

/-! ### The derivative -/

/-- The derivative computed in the chart `φ`. -/
def dAt (I : ModelWithCorners ℝ E H) (φ : OpenPartialHomeomorph M H) (w : M → Λ E k) (p : M) :
    Λ E (k + 1) :=
  (extDerivWithin (read I φ w) (range I) (φ.extend I p)).compContinuousLinearMap (dc I φ p)

/-- The derivative of a form. -/
def d (I : ModelWithCorners ℝ E H) (w : M → Λ E k) (p : M) : Λ E (k + 1) := dAt I (chartAt H p) w p

/-- The derivative commutes with maps, computed in any two charts. This is Step 1 for `f = id`. -/
theorem dAt_pull {f : N → M} (hf : ContMDiff J I ∞ f) {χ : OpenPartialHomeomorph N H'}
    {ψ : OpenPartialHomeomorph M H} {p : N} (hχ : χ ∈ maximalAtlas J ∞ N)
    (hψ : ψ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (hfp : f p ∈ ψ.source) {w : M → Λ E k}
    (hw : Smooth I w) : dAt J χ (pull J I f w) p = pull J I f (dAt I ψ w) p := by
  have g := loc_smooth hf hχ hψ hp hfp
  have e : loc J I χ ψ f (χ.extend J p) = ψ.extend I (f p) := by unfold loc; rw [leftInv hp]
  have h1 : extDerivWithin (read J χ (pull J I f w)) (range J) (χ.extend J p) =
      (extDerivWithin (read I ψ w) (range I) (ψ.extend I (f p))).compContinuousLinearMap
        (fderivWithin ℝ (loc J I χ ψ f) (range J) (χ.extend J p)) := by
    rw [(read_pull_near hf hχ hψ hp hfp w).extDerivWithin_eq_of_mem in_range]
    have := Wedge.pullback (a := read I ψ w) (f := loc J I χ ψ f) (s := range J)
      (t := range I) (x := χ.extend J p)
      (by rw [e]; exact (hw ψ hψ _ (image_mem hfp)).differentiableWithinAt (by simp)) g
      J.uniqueDiffOn (J.range_subset_closure_interior in_range) in_range
      (fun y _ => in_range)
    rw [e] at this
    exact this
  unfold dAt
  rw [h1, comp_comp', loc_deriv hf hχ hψ hp hfp]
  change _ = ((extDerivWithin _ _ _).compContinuousLinearMap _).compContinuousLinearMap _
  rw [comp_comp']
  congr 1
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ic_dc hχ hp]
  rfl

/-- The derivative does not depend on the chart. -/
theorem dAt_eq [IsManifold I ∞ M] {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ maximalAtlas I ∞ M) {p : M}
    (hp : p ∈ φ.source) {w : M → Λ E k} (hw : Smooth I w) : d I w p = dAt I φ w p := by
  have h := dAt_pull (f := id) contMDiff_id (chart_mem_maximalAtlas p) hφ (mem_chart_source H p) hp hw
  rw [pull_id, pull_id] at h
  exact h

/-- The defining property: in each chart `d` is the derivative on open sets. -/
theorem read_d [IsManifold I ∞ M] {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ maximalAtlas I ∞ M)
    {w : M → Λ E k} (hw : Smooth I w) {x : E} (hx : x ∈ (φ.extend I).target) :
    read I φ (d I w) x = extDerivWithin (read I φ w) (range I) x := by
  have hp := symm_mem hx
  have e := dc_ic hφ hp
  change (d I w ((φ.extend I).symm x)).compContinuousLinearMap (ic I φ x) = _
  rw [dAt_eq hφ hp hw]
  unfold dAt
  rw [rightInv hx] at e ⊢
  rw [comp_comp', e, comp_id']

lemma read_d_near [IsManifold I ∞ M] {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ maximalAtlas I ∞ M)
    {w : M → Λ E k} (hw : Smooth I w) {p : M} (hp : p ∈ φ.source) :
    read I φ (d I w) =ᶠ[𝓝[range I] (φ.extend I p)] extDerivWithin (read I φ w) (range I) := by
  filter_upwards [φ.extend_target_mem_nhdsWithin hp] with x hx using read_d hφ hw hx

theorem d_smooth [IsManifold I ∞ M] {w : M → Λ E k} (hw : Smooth I w) : Smooth I (d I w) := by
  intro φ hφ x hx
  obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ φ.source ∧ φ.extend I p = x := ⟨_, symm_mem hx, rightInv hx⟩
  refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (read_d_near hφ hw hp) in_range
  exact (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.contDiffAt.comp_contDiffWithinAt _
    ((hw φ hφ _ hx).fderivWithin_right (m := ∞) I.uniqueDiffOn (by simp) in_range)

/-- Two forms with the same expressions in the charts are equal. -/
lemma ext_read [IsManifold I ∞ M] {a b : M → Λ E k} (h : ∀ φ ∈ maximalAtlas I ∞ M,
    ∀ x ∈ (φ.extend I).target, read I φ a x = read I φ b x) : a = b := by
  funext p
  have hφ : chartAt H p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := mem_chart_source H p
  rw [← read_back hφ hp a, ← read_back hφ hp b, h _ hφ _ (image_mem hp)]

end Arche.Lessons.ManifoldForms.Charts
