import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Tactic

/-! Vector fields read in a chart: smoothness and the coordinate formula for the bracket
(the atom `geo.manifolds.bracket`). -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function VectorField
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.Manifolds.ChartFields

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A chart with values in the vector space `F`. -/
abbrev Chart (I : ModelWithCorners ℝ E H) (M F : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := PartialDiffeomorph I 𝓘(ℝ, F) M F ∞

/-- A vector field is smooth at `p`. -/
abbrev SmoothAt (I : ModelWithCorners ℝ E H) (X : (x : M) → TangentSpace I x) (p : M)
    [IsManifold I 1 M] : Prop :=
  ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) p

/-- The derivative of a chart, as a map between the model spaces. -/
def d (φ : Chart I M F) (p : M) : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) φ p

/-- The derivative of the inverse chart, as a map between the model spaces. -/
def e (φ : Chart I M F) (u : F) : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I φ.symm u

variable (φ : Chart I M F)

lemma d_e {u : F} (hu : u ∈ φ.target) (w : F) : d φ (φ.symm u) (e φ u w) = w := by
  have hs : φ.symm u ∈ φ.source := φ.map_target hu
  have h := mfderiv_comp u (φ.mdifferentiableAt (by simp) hs)
    (φ.symm.mdifferentiableAt (by simp) hu)
  have h' : (φ ∘ φ.symm) =ᶠ[𝓝 u] id := by
    filter_upwards [φ.open_target.mem_nhds hu] with z hz using φ.right_inv hz
  rw [h'.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h w).symm

lemma e_d {p : M} (hp : p ∈ φ.source) (v : E) : e φ (φ p) (d φ p v) = v := by
  have hs : φ p ∈ φ.target := φ.map_source hp
  have h := mfderiv_comp p (φ.symm.mdifferentiableAt (by simp) hs)
    (φ.mdifferentiableAt (by simp) hp)
  have h' : (φ.symm ∘ φ) =ᶠ[𝓝 p] id := by
    filter_upwards [φ.open_source.mem_nhds hp] with z hz using φ.left_inv hz
  rw [h'.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

lemma mem_source {u : F} (hu : u ∈ φ.target) : φ.symm u ∈ φ.source := φ.map_target hu

lemma mem_target {p : M} (hp : p ∈ φ.source) : φ p ∈ φ.target := φ.map_source hp

lemma right_inv {u : F} (hu : u ∈ φ.target) : φ (φ.symm u) = u := φ.right_inv hu

lemma left_inv {p : M} (hp : p ∈ φ.source) : φ.symm (φ p) = p := φ.left_inv hp

lemma d_inj {p : M} (hp : p ∈ φ.source) {v w : E} (h : d φ p v = d φ p w) : v = w := by
  rw [← e_d φ hp v, h, e_d φ hp]

/-- The vector field `X` in the chart `φ`. -/
def loc (X : (x : M) → TangentSpace I x) (u : F) : F := d φ (φ.symm u) (X (φ.symm u))

lemma loc_apply (X : (x : M) → TangentSpace I x) {p : M} (hp : p ∈ φ.source) :
    loc φ X (φ p) = d φ p (X p) := by
  unfold loc; rw [left_inv φ hp]

/-- The derivative of the inverse chart is invertible. -/
def eEquiv {u : F} (hu : u ∈ φ.target) : F ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (e φ u) (d φ (φ.symm u))
    (ContinuousLinearMap.ext fun v => by
      have h : e φ (φ (φ.symm u)) (d φ (φ.symm u) v) = v := e_d φ (φ.map_target hu) v
      have h2 : φ (φ.symm u) = u := φ.right_inv hu
      rw [h2] at h
      exact h)
    (ContinuousLinearMap.ext fun w => d_e φ hu w)

lemma loc_eq (X : (x : M) → TangentSpace I x) {u : F} (hu : u ∈ φ.target) :
    loc φ X u = mpullback 𝓘(ℝ, F) I φ.symm X u := by
  have h : mfderiv 𝓘(ℝ, F) I φ.symm u = ((eEquiv φ hu : F ≃L[ℝ] E) : F →L[ℝ] E) := rfl
  rw [mpullback_apply, h]
  exact (congrArg (fun A : E →L[ℝ] F => A (X (φ.symm u)))
    (ContinuousLinearMap.inverse_equiv (eEquiv φ hu))).symm

variable [IsManifold I ∞ M] [IsManifold I 1 M]

/-- A smooth field is smooth in a chart. -/
lemma loc_smooth {X : (x : M) → TangentSpace I x} {u : F} (hu : u ∈ φ.target)
    (hX : SmoothAt I X (φ.symm u)) : ContDiffAt ℝ ∞ (loc φ X) u := by
  have hi : (e φ u).IsInvertible := ⟨eEquiv φ hu, rfl⟩
  have h := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞) hX
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu)) hi (by simp)
  rw [contMDiffAt_vectorSpace_iff_contDiffAt] at h
  exact h.congr_of_eventuallyEq (by
    filter_upwards [φ.open_target.mem_nhds hu] with z hz using loc_eq φ X hz)

/-- The bracket is given by the formula in coordinates. -/
lemma loc_bracket {X Y : (x : M) → TangentSpace I x} {u : F} (hu : u ∈ φ.target)
    (hX : SmoothAt I X (φ.symm u)) (hY : SmoothAt I Y (φ.symm u)) :
    loc φ (mlieBracket I X Y) u = lieBracket ℝ (loc φ X) (loc φ Y) u := by
  have : IsManifold I (minSmoothness ℝ 2) M := by simp; exact .of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 3) M := by simp; exact .of_le (n := ∞) (by simp)
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, F)) (n := ∞) (f := φ.symm) (x₀ := u)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds hu)) (by simp)
  rw [loc_eq φ _ hu, h, ← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  refine (congrFun lieBracketWithin_univ u).trans ?_
  apply Filter.EventuallyEq.lieBracket_vectorField_eq
  all_goals filter_upwards [φ.open_target.mem_nhds hu] with z hz using (loc_eq φ _ hz).symm

/-- The chart of the atlas at `p`. -/
def chart (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (p : M) :
    Chart I M E where
  toPartialEquiv := extChartAt I p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  contMDiffOn_toFun := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm p

lemma mem_chart [I.Boundaryless] (p : M) : p ∈ (chart I p).source :=
  mem_extChartAt_source p

/-- The derivative of a chart followed by a local diffeomorphism of the coordinates. -/
lemma d_trans {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (φ : Chart I M F)
    (Θ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F') F F' ∞) {p : M} (hp : p ∈ φ.source)
    (hΘ : φ p ∈ Θ.source) (v : E) : d (φ.trans Θ) p v = fderiv ℝ Θ (φ p) (d φ p v) := by
  have h := mfderiv_comp_apply p (Θ.mdifferentiableAt (by simp) hΘ)
    (φ.mdifferentiableAt (by simp) hp) v
  rw [mfderiv_eq_fderiv] at h
  exact h

lemma e_trans {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (φ : Chart I M F)
    (Θ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F') F F' ∞) {u : F'} (hu : u ∈ Θ.target)
    (hΘ : Θ.symm u ∈ φ.target) (w : F') :
    e (φ.trans Θ) u w = e φ (Θ.symm u) (fderiv ℝ Θ.symm u w) := by
  have h := mfderiv_comp_apply u (φ.symm.mdifferentiableAt (by simp) hΘ)
    (Θ.symm.mdifferentiableAt (by simp) hu) w
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- A chart restricted to a smaller open image. -/
def restr (φ : Chart I M F) {S : Set F} (hS : IsOpen S) : Chart I M F where
  toPartialEquiv := (φ.toPartialEquiv.symm.restr S).symm
  open_source := by
    have h := φ.toOpenPartialHomeomorph.isOpen_inter_preimage hS
    have e : (φ.toPartialEquiv.symm.restr S).symm.source = φ.source ∩ φ ⁻¹' S := by
      ext x; simp only [PartialEquiv.symm_source, PartialEquiv.restr_target]; rfl
    rw [e]; exact h
  open_target := φ.open_target.inter hS
  contMDiffOn_toFun := φ.contMDiffOn_toFun.mono (by
    intro x hx; simp only [PartialEquiv.symm_source, PartialEquiv.restr_target] at hx
    exact hx.1)
  contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left

lemma restr_target (φ : Chart I M F) {S : Set F} (hS : IsOpen S) (h : S ⊆ φ.target) :
    (restr φ hS).target = S := inter_eq_right.2 h

lemma restr_source (φ : Chart I M F) {S : Set F} (hS : IsOpen S) {p : M} :
    p ∈ (restr φ hS).source ↔ p ∈ φ.source ∧ φ p ∈ S := by
  change p ∈ (φ.toPartialEquiv.symm.restr S).symm.source ↔ _
  simp only [PartialEquiv.symm_source, PartialEquiv.restr_target]; rfl

/-- The field on `M` that is `X` in the chart `φ`. -/
def push (φ : Chart I M F) (X : F → F) (p : M) : TangentSpace I p := e φ (φ p) (X (φ p))

lemma loc_push {X : F → F} {u : F} (hu : u ∈ φ.target) : loc φ (push φ X) u = X u := by
  unfold loc push; rw [right_inv φ hu]; exact d_e φ hu _

lemma push_smooth {X : F → F} {p : M} (hp : p ∈ φ.source) (hX : ContDiffAt ℝ ∞ X (φ p)) :
    SmoothAt I (push φ X) p := by
  let A : E ≃L[ℝ] F := ContinuousLinearEquiv.ofContinuousLinearMap (d φ p) (e φ (φ p))
    (ContinuousLinearMap.ext fun w => by
      have := d_e φ (mem_target φ hp) w
      rwa [left_inv φ hp] at this) (ContinuousLinearMap.ext fun v => e_d φ hp v)
  have hi : (d φ p).IsInvertible := ⟨A, rfl⟩
  have h := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞)
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 hX)
    (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hp)) hi (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  let B : E ≃L[ℝ] F := ContinuousLinearEquiv.ofContinuousLinearMap (d φ q) (e φ (φ q))
    (ContinuousLinearMap.ext fun w => by
      have := d_e φ (mem_target φ hq) w
      rwa [left_inv φ hq] at this) (ContinuousLinearMap.ext fun v => e_d φ hq v)
  have hB : mfderiv I 𝓘(ℝ, F) φ q = ((B : E ≃L[ℝ] F) : E →L[ℝ] F) := rfl
  refine congrArg (Bundle.TotalSpace.mk q) ?_
  change push φ X q = (mfderiv I 𝓘(ℝ, F) φ q).inverse (X (φ q))
  rw [hB]
  exact (congrArg (fun A : F →L[ℝ] E => A (X (φ q)))
    (ContinuousLinearMap.inverse_equiv B)).symm

/-- The equation for the derivative of a smooth flow in the start value
(`geo.mechanics.flow-derivative`), obtained by exchanging two derivatives. -/
lemma variation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Φ : ℝ × P → F} {f : F → F}
    {t : ℝ} {u : P} (hΦ : ContDiffAt ℝ 2 Φ (t, u)) (hf : DifferentiableAt ℝ f (Φ (t, u)))
    (ode : ∀ᶠ z in 𝓝 (t, u), fderiv ℝ Φ z (1, 0) = f (Φ z)) :
    HasDerivAt (fun τ => (fderiv ℝ Φ (τ, u)).comp (.inr ℝ ℝ P))
      ((fderiv ℝ f (Φ (t, u))).comp ((fderiv ℝ Φ (t, u)).comp (.inr ℝ ℝ P))) t := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) (t, u) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hc : HasDerivAt (fun τ : ℝ => (τ, u)) ((1 : ℝ), (0 : P)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  have h1 := ((ContinuousLinearMap.compL ℝ P (ℝ × P) F).flip (.inr ℝ ℝ P)).hasFDerivAt.comp_hasDerivAt
    t (hD.hasFDerivAt.comp_hasDerivAt t hc)
  refine h1.congr_deriv (ContinuousLinearMap.ext fun v => ?_)
  have sym : IsSymmSndFDerivAt ℝ Φ (t, u) := hΦ.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fderiv ℝ Φ) (t, u) (1, 0) (0, v) = fderiv ℝ f (Φ (t, u)) (fderiv ℝ Φ (t, u) (0, v))
  rw [sym.eq]
  have h2 : fderiv ℝ (fun z => fderiv ℝ Φ z (1, 0)) (t, u) = fderiv ℝ (f ∘ Φ) (t, u) :=
    Filter.EventuallyEq.fderiv_eq ode
  rw [fderiv_comp _ hf (hΦ.differentiableAt (by simp))] at h2
  have h3 := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : P)) (t, u))).fderiv
  have h4 := DFunLike.congr_fun (h3.symm.trans h2) ((0 : ℝ), v)
  simpa using h4

end Arche.Lessons.Manifolds.ChartFields
