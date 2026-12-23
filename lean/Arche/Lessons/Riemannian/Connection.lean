import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic

/-!
# The connection of Levi-Civita

The product rule in three cyclic orders determines the derivative; in a chart it is given by the
Christoffel symbols; the charts are put together by uniqueness.
-/

open Set Bundle Manifold VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Arche.Lessons.Riemannian.Connection

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Vector fields, not yet smooth. -/
abbrev Field (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] := (x : M) → TangentSpace 𝓘(ℝ, E) x

/-- The field `X` is smooth at `x`. -/
def SmoothAt [IsManifold 𝓘(ℝ, E) ∞ M] (X : Field E M) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
    (fun y => TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) y (X y)) x

/-- The derivative `X f` of a function in the direction of a field, at the point `x`. -/
def der (X : Field E M) (f : M → ℝ) (x : M) : ℝ := mvfderiv 𝓘(ℝ, E) f x (X x)

/-- The bracket of two fields. -/
abbrev br (X Y : Field E M) : Field E M := mlieBracket 𝓘(ℝ, E) X Y

/-! ### Fields in a chart -/

section chart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

instance : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
instance : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by simp)
instance : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := by simp; infer_instance

/-- The tangent vector at the point with coordinates `u` whose components are `w`. -/
def vec (e : OpenPartialHomeomorph M E) (u : E) : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.symm u) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u

/-- The components of the field `X` in the chart, as a function of the coordinates. -/
def comp (e : OpenPartialHomeomorph M E) (X : Field E M) : E → E :=
  mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X

/-- The field on the domain of the chart with given components. -/
def field (e : OpenPartialHomeomorph M E) (V : E → E) : Field E M :=
  mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e V

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
include he

theorem symm_smoothAt {u : E} (hu : u ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm u := contMDiffAt_symm_of_mem_maximalAtlas he hu

theorem chart_smoothAt {x : M} (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x := contMDiffAt_of_mem_maximalAtlas he hx

theorem chart_comp_symm {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u) =
      ContinuousLinearMap.id ℝ _ := by
  have h1 := (chart_smoothAt he (e.map_target hu)).mdifferentiableAt (by simp)
  have h2 := (symm_smoothAt he hu).mdifferentiableAt (by simp)
  rw [← mfderiv_comp u h1 h2, ← mfderiv_id]
  refine Filter.EventuallyEq.mfderiv_eq ?_
  filter_upwards [e.open_target.mem_nhds hu] with v hv using e.right_inv hv

theorem symm_comp_chart {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)) =
      ContinuousLinearMap.id ℝ _ := by
  let A : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)).toLinearMap
  let B : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u).toLinearMap
  have h : A ∘ₗ B = LinearMap.id := congrArg ContinuousLinearMap.toLinearMap (chart_comp_symm he hu)
  exact ContinuousLinearMap.coe_injective ((LinearMap.comp_eq_id_comm ℝ E).1 h)

theorem symm_inverse {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u).inverse = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u) :=
  ContinuousLinearMap.inverse_eq (symm_comp_chart he hu) (chart_comp_symm he hu)

theorem chart_inverse {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)).inverse = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u :=
  ContinuousLinearMap.inverse_eq (chart_comp_symm he hu) (symm_comp_chart he hu)

theorem symm_invertible {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u).IsInvertible :=
  .of_inverse (symm_comp_chart he hu) (chart_comp_symm he hu)

theorem chart_invertible {u : E} (hu : u ∈ e.target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)).IsInvertible :=
  .of_inverse (chart_comp_symm he hu) (symm_comp_chart he hu)

/-- A field is recovered from its components. -/
theorem vec_comp {u : E} (hu : u ∈ e.target) (X : Field E M) :
    vec e u (comp e X u) = X (e.symm u) := by
  rw [vec, comp, mpullback_apply, symm_inverse he hu]
  exact congrArg (fun L => L (X (e.symm u))) (symm_comp_chart he hu)

theorem field_symm {u : E} (hu : u ∈ e.target) (V : E → E) :
    field e V (e.symm u) = vec e u (V u) := by
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm u)).inverse (V (e (e.symm u))) = _
  rw [chart_inverse he hu, e.right_inv hu]
  rfl

theorem comp_field {u : E} (hu : u ∈ e.target) (V : E → E) : comp e (field e V) u = V u := by
  have h := vec_comp he hu (field e V)
  rw [field_symm he hu] at h
  exact (symm_invertible he hu).injective h

/-- The components of a smooth field are smooth. -/
theorem comp_smooth {u : E} (hu : u ∈ e.target) {X : Field E M} (hX : SmoothAt X (e.symm u)) :
    ContDiffAt ℝ ∞ (comp e X) u := by
  have h := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞) hX (symm_smoothAt he hu)
    (symm_invertible he hu) (by simp)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.1 h

/-- Smooth components give a smooth field. -/
theorem field_smooth {u : E} (hu : u ∈ e.target) {V : E → E} (hV : ContDiffAt ℝ ∞ V u) :
    SmoothAt (field e V) (e.symm u) :=
  ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞)
    (by rw [e.right_inv hu]; exact contMDiffAt_vectorSpace_iff_contDiffAt.2 hV)
    (chart_smoothAt he (e.map_target hu)) (chart_invertible he hu) (by simp)

/-- `X f = X^i ∂_i f`. -/
theorem der_eq {u : E} (hu : u ∈ e.target) {f : M → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (e.symm u)) (X : Field E M) :
    der X f (e.symm u) = fderiv ℝ (fun v => f (e.symm v)) u (comp e X u) := by
  rw [der, ← vec_comp he hu X, vec]
  have h := mvfderiv_comp u hf ((symm_smoothAt he hu).mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at h
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (comp e X u)) h).symm

/-- `[X, Y]` has the components `X^i ∂_i Y^k - Y^i ∂_i X^k`. -/
theorem comp_br {u : E} (hu : u ∈ e.target) {X Y : Field E M} (hX : SmoothAt X (e.symm u))
    (hY : SmoothAt Y (e.symm u)) :
    comp e (br X Y) u = fderiv ℝ (comp e Y) u (comp e X u) - fderiv ℝ (comp e X) u (comp e Y u) := by
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (n := ∞) (f := e.symm)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) (symm_smoothAt he hu)
    (by simp)
  rw [← mlieBracketWithin_univ (V := mpullback _ _ _ X), mlieBracketWithin_eq_lieBracketWithin]
    at h
  exact h.trans (congrFun (lieBracketWithin_univ (𝕜 := ℝ) (V := comp e X) (W := comp e Y)) u)

end chart

/-! ### Step 3: the connection in a chart -/

section metric

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- The function `⟨X, Y⟩`. -/
def ip (X Y : Field E M) (x : M) : ℝ := inner ℝ (X x) (Y x)

theorem ip_smooth {X Y : Field E M} {x : M} (hX : SmoothAt X x) (hY : SmoothAt Y x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ip X Y) x :=
  ContMDiffAt.inner_bundle hX hY

/-- The bilinear form `g_ij(u)` in the chart. -/
def gram (e : OpenPartialHomeomorph M E) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun v w : E => (inner ℝ (vec e u v) (vec e u w) : ℝ))
        (fun a b c => by simp [inner_add_left]) (fun a b c => by simp [real_inner_smul_left])
        (fun a b c => by simp [inner_add_right]) (fun a b c => by simp [real_inner_smul_right]))

theorem gram_apply (e : OpenPartialHomeomorph M E) (u v w : E) :
    gram e u v w = inner ℝ (vec e u v) (vec e u w) := rfl

theorem gram_symm (e : OpenPartialHomeomorph M E) (u v w : E) : gram e u v w = gram e u w v := by
  rw [gram_apply, gram_apply, real_inner_comm]

/-- The Christoffel symbols `Γ_ij^k` of the chart, as a bilinear map. -/
def christ (e : OpenPartialHomeomorph M E) (u : E) : E →L[ℝ] E →L[ℝ] E :=
  TauCeti.Manifold.christoffelSecondKind (gram e) u

/-- The rule `∇_X Y = (X^i ∂_i Y^k + Γ_ij^k X^i Y^j) ∂_k`. -/
def conn (e : OpenPartialHomeomorph M E) (X Y : Field E M) : Field E M :=
  field e fun u => fderiv ℝ (comp e Y) u (comp e X u) + christ e u (comp e X u) (comp e Y u)

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
include he

theorem ip_eq {u : E} (hu : u ∈ e.target) (X Y : Field E M) :
    ip X Y (e.symm u) = gram e u (comp e X u) (comp e Y u) := by
  rw [ip, gram_apply, vec_comp he hu, vec_comp he hu]

/-- The functions `g_ij` are smooth. -/
theorem gram_smooth {u : E} (hu : u ∈ e.target) : ContDiffAt ℝ ∞ (gram e) u := by
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.2 fun v => contDiffWithinAt_clm_apply.2 fun w => ?_
  rw [contDiffWithinAt_univ]
  have h := (ip_smooth (field_smooth he hu (V := fun _ => v) contDiffAt_const)
    (field_smooth he hu (V := fun _ => w) contDiffAt_const)).comp u (symm_smoothAt he hu)
  refine (contMDiffAt_iff_contDiffAt.1 h).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hu] with a ha
  rw [Function.comp_apply, ip_eq he ha, comp_field he ha, comp_field he ha]

theorem gram_nondeg {u : E} (hu : u ∈ e.target) :
    (gram e u).toBilinForm.Nondegenerate := by
  refine (LinearMap.BilinForm.nondegenerate_iff _ (fun v => ?_) ⟨fun v w => ?_⟩).2 fun v => ?_
  · exact real_inner_self_nonneg (x := vec e u v)
  · exact gram_symm e u v w
  · change (inner ℝ (vec e u v) (vec e u v) : ℝ) = 0 ↔ _
    rw [inner_self_eq_zero]
    exact ⟨fun h => (symm_invertible he hu).injective (h.trans (map_zero (vec e u)).symm),
      fun h => h ▸ map_zero (vec e u)⟩

/-- `Γ_ki^l g_lj = (∂_k g_ij + ∂_i g_kj - ∂_j g_ki) / 2`. -/
theorem christ_lower {u : E} (hu : u ∈ e.target) (a b c : E) :
    gram e u (christ e u a b) c = (fderiv ℝ (gram e) u a b c + fderiv ℝ (gram e) u b a c -
      fderiv ℝ (gram e) u c a b) / 2 := by
  rw [christ, TauCeti.Manifold.apply_christoffelSecondKind (gram_nondeg he hu),
    TauCeti.Manifold.christoffelFirstKind_apply]

theorem dgram_eval {u : E} (hu : u ∈ e.target) (a b c : E) :
    fderiv ℝ (fun v => gram e v b c) u a = fderiv ℝ (gram e) u a b c := by
  have hd := (gram_smooth he hu).differentiableAt (by simp)
  have := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const b u)).clm_apply
    (hasFDerivAt_const c u)).fderiv
  rw [this]; simp

/-- The derivatives of `g_ij = g_ji` agree. -/
theorem dgram_symm {u : E} (hu : u ∈ e.target) (a b c : E) :
    fderiv ℝ (gram e) u a b c = fderiv ℝ (gram e) u a c b := by
  rw [← dgram_eval he hu, ← dgram_eval he hu]
  simp_rw [gram_symm e _ b c]

/-- `Γ_ij^k = Γ_ji^k`. -/
theorem christ_symm {u : E} (hu : u ∈ e.target) (a b : E) :
    christ e u a b = christ e u b a := by
  apply (symm_invertible he hu).injective
  apply ext_inner_right ℝ
  intro z
  obtain ⟨c, rfl⟩ : ∃ c : E, vec e u c = z := (symm_invertible he hu).bijective.2 z
  change gram e u _ c = gram e u _ c
  rw [christ_lower he hu, christ_lower he hu, dgram_symm he hu c a b]
  ring

/-- Add the formula for `Γ_ki^l g_lj` and the same with `i`, `j` exchanged: the result is
`∂_k g_ij`. -/
theorem christ_metric {u : E} (hu : u ∈ e.target) (a b c : E) :
    gram e u (christ e u a b) c + gram e u b (christ e u a c) = fderiv ℝ (gram e) u a b c := by
  rw [gram_symm e u b, christ_lower he hu, christ_lower he hu, dgram_symm he hu a c b,
    dgram_symm he hu b a c, dgram_symm he hu c a b]
  ring

/-- The symbols are smooth, because the entries of an inverse matrix are. -/
theorem christ_smooth {u : E} (hu : u ∈ e.target) : ContDiffAt ℝ ∞ (christ e) u :=
  TauCeti.Manifold.contDiffAt_christoffelSecondKind (gram_smooth he hu) (by simp)
    (gram_nondeg he hu)

section index

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit he
/-- `g_ij = ⟨∂_i, ∂_j⟩` as a function of the coordinates; `b` is the basis of coordinate
directions. -/
def g (e : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E) (i j : ι) (u : E) : ℝ :=
  inner ℝ (vec e u (b i)) (vec e u (b j))

/-- `Γ_ij^k = ½ g^{kl} (∂_i g_jl + ∂_j g_il - ∂_l g_ij)`. -/
def Γ (e : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E) (i j k : ι) (u : E) : ℝ :=
  2⁻¹ * ∑ l, (Matrix.of fun i j => g e b i j u)⁻¹ k l *
    (fderiv ℝ (g e b j l) u (b i) + fderiv ℝ (g e b i l) u (b j) - fderiv ℝ (g e b i j) u (b l))

include he
theorem christ_index (b : Module.Basis ι ℝ E) {u : E} (hu : u ∈ e.target) (i j : ι) :
    christ e u (b i) (b j) = ∑ k, Γ e b i j k u • b k := by
  rw [← b.sum_repr (christ e u (b i) (b j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (gram e u).toBilinForm.IsSymm := ⟨fun v w => gram_symm e u v w⟩
  rw [christ, TauCeti.Manifold.repr_christoffelSecondKind hs (gram_nondeg he hu), Γ]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  have hM : LinearMap.toMatrix₂ b b (gram e u).toBilinForm = Matrix.of fun i j => g e b i j u := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rfl
  rw [hM, ← dgram_eval he hu, ← dgram_eval he hu, ← dgram_eval he hu]
  rfl

end index

theorem conn_symm {u : E} (hu : u ∈ e.target) (X Y : Field E M) :
    conn e X Y (e.symm u) = vec e u (fderiv ℝ (comp e Y) u (comp e X u) +
      christ e u (comp e X u) (comp e Y u)) := field_symm he hu _

/-- (a) in the chart. -/
theorem conn_torsion {u : E} (hu : u ∈ e.target) {X Y : Field E M}
    (hX : SmoothAt X (e.symm u)) (hY : SmoothAt Y (e.symm u)) :
    conn e X Y (e.symm u) - conn e Y X (e.symm u) = br X Y (e.symm u) := by
  rw [conn_symm he hu, conn_symm he hu, ← vec_comp he hu (br X Y), comp_br he hu hX hY,
    ← map_sub, christ_symm he hu (comp e Y u)]
  congr 1
  abel

/-- (b) in the chart. -/
theorem conn_metric {u : E} (hu : u ∈ e.target) {Y Z : Field E M} (X : Field E M)
    (hY : SmoothAt Y (e.symm u)) (hZ : SmoothAt Z (e.symm u)) :
    der X (ip Y Z) (e.symm u) = inner ℝ (conn e X Y (e.symm u)) (Z (e.symm u)) +
      inner ℝ (Y (e.symm u)) (conn e X Z (e.symm u)) := by
  rw [der_eq he hu ((ip_smooth hY hZ).mdifferentiableAt (by simp))]
  have hE : (fun v => ip Y Z (e.symm v)) =ᶠ[𝓝 u] fun v => gram e v (comp e Y v) (comp e Z v) := by
    filter_upwards [e.open_target.mem_nhds hu] with v hv using ip_eq he hv Y Z
  have hd := (gram_smooth he hu).differentiableAt (by simp)
  have dY := (comp_smooth he hu hY).differentiableAt (by simp)
  have dZ := (comp_smooth he hu hZ).differentiableAt (by simp)
  rw [hE.fderiv_eq, ((hd.hasFDerivAt.clm_apply dY.hasFDerivAt).clm_apply dZ.hasFDerivAt).fderiv]
  have h1 : (inner ℝ (conn e X Y (e.symm u)) (Z (e.symm u)) : ℝ) =
      gram e u (fderiv ℝ (comp e Y) u (comp e X u) + christ e u (comp e X u) (comp e Y u))
        (comp e Z u) := by
    rw [gram_apply, conn_symm he hu, vec_comp he hu]
  have h2 : (inner ℝ (Y (e.symm u)) (conn e X Z (e.symm u)) : ℝ) =
      gram e u (comp e Y u)
        (fderiv ℝ (comp e Z) u (comp e X u) + christ e u (comp e X u) (comp e Z u)) := by
    rw [gram_apply, conn_symm he hu, vec_comp he hu]
  rw [h1, h2]
  have h3 := christ_metric he hu (comp e X u) (comp e Y u) (comp e Z u)
  simp only [map_add, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  linarith

/-- The new field is smooth. -/
theorem conn_smooth {u : E} (hu : u ∈ e.target) {X Y : Field E M}
    (hX : SmoothAt X (e.symm u)) (hY : SmoothAt Y (e.symm u)) :
    SmoothAt (conn e X Y) (e.symm u) := by
  refine field_smooth he hu ?_
  have hx := comp_smooth he hu hX
  have hy := comp_smooth he hu hY
  exact ((hy.fderiv_right (m := ∞) (by simp)).clm_apply hx).add
    (((christ_smooth he hu).clm_apply hx).clm_apply hy)

/-! The rules for a connection can be read off. -/

theorem conn_add_left (X X' Y : Field E M) {u : E} (hu : u ∈ e.target) :
    conn e (X + X') Y (e.symm u) = conn e X Y (e.symm u) + conn e X' Y (e.symm u) := by
  have h : comp e (X + X') u = comp e X u + comp e X' u := mpullback_add_apply
  rw [conn_symm he hu, conn_symm he hu, conn_symm he hu, h, ← map_add]
  congr 1
  simp only [map_add, add_apply]
  abel

theorem conn_smul_left (f : M → ℝ) (X Y : Field E M) {u : E} (hu : u ∈ e.target) :
    conn e (f • X) Y (e.symm u) = f (e.symm u) • conn e X Y (e.symm u) := by
  have h : comp e (f • X) u = f (e.symm u) • comp e X u := mpullback_smul_apply
  rw [conn_symm he hu, conn_symm he hu, h, ← map_smul]
  congr 1
  simp only [map_smul, smul_apply, smul_add]

theorem conn_add_right (X : Field E M) {Y Y' : Field E M} {u : E} (hu : u ∈ e.target)
    (hY : SmoothAt Y (e.symm u)) (hY' : SmoothAt Y' (e.symm u)) :
    conn e X (Y + Y') (e.symm u) = conn e X Y (e.symm u) + conn e X Y' (e.symm u) := by
  have h : comp e (Y + Y') = comp e Y + comp e Y' := mpullback_add
  rw [conn_symm he hu, conn_symm he hu, conn_symm he hu, h, ← map_add,
    fderiv_add ((comp_smooth he hu hY).differentiableAt (by simp))
      ((comp_smooth he hu hY').differentiableAt (by simp))]
  congr 1
  simp only [map_add, add_apply, Pi.add_apply]
  abel

theorem conn_leibniz (X : Field E M) {f : M → ℝ} {Y : Field E M} {u : E} (hu : u ∈ e.target)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (e.symm u)) (hY : SmoothAt Y (e.symm u)) :
    conn e X (f • Y) (e.symm u) =
      der X f (e.symm u) • Y (e.symm u) + f (e.symm u) • conn e X Y (e.symm u) := by
  have h : comp e (f • Y) = fun v => f (e.symm v) • comp e Y v := mpullback_smul
  have hfd : DifferentiableAt ℝ (fun v => f (e.symm v)) u :=
    (contMDiffAt_iff_contDiffAt.1 (hf.comp u (symm_smoothAt he hu))).differentiableAt (by simp)
  rw [conn_symm he hu, conn_symm he hu, h, der_eq he hu (hf.mdifferentiableAt (by simp)),
    (hfd.hasFDerivAt.fun_smul ((comp_smooth he hu hY).differentiableAt (by simp)).hasFDerivAt).fderiv]
  conv_rhs => rw [← vec_comp he hu Y, ← map_smul, ← map_smul, ← map_add]
  congr 1
  simp only [map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add]
  abel

omit he

/-! ### Step 1: the formula of Koszul -/

/-- For the operator `D` the rules (a) and (b) hold at the point `x`, for all fields of the
class `P`. -/
structure Rules (P : Field E M → Prop) (x : M)
    (D : Field E M → Field E M → TangentSpace 𝓘(ℝ, E) x) : Prop where
  torsion : ∀ X Y, P X → P Y → D X Y - D Y X = br X Y x
  metric : ∀ X Y Z, P X → P Y → P Z →
    der X (ip Y Z) x = inner ℝ (D X Y) (Z x) + inner ℝ (Y x) (D X Z)

/-- Step 1. The three cyclic orders of (b) are combined by (a). -/
theorem koszul {P : Field E M → Prop} {x : M}
    {D : Field E M → Field E M → TangentSpace 𝓘(ℝ, E) x} (h : Rules P x D)
    {X Y Z : Field E M} (hX : P X) (hY : P Y) (hZ : P Z) :
    2 * inner ℝ (D X Y) (Z x) = der X (ip Y Z) x + der Y (ip X Z) x - der Z (ip X Y) x
      + inner ℝ (br X Y x) (Z x) - inner ℝ (br X Z x) (Y x) - inner ℝ (br Y Z x) (X x) := by
  -- by (b) the first three terms on the right side
  have b1 := h.metric X Y Z hX hY hZ
  have b2 := h.metric Y X Z hY hX hZ
  have b3 := h.metric Z X Y hZ hX hY
  -- by (a) the brackets
  rw [← h.torsion X Y hX hY, ← h.torsion X Z hX hZ, ← h.torsion Y Z hY hZ, b1, b2, b3]
  simp only [inner_sub_left]
  rw [real_inner_comm (D X Z) (Y x), real_inner_comm (D Y Z) (X x), real_inner_comm (D Z Y) (X x)]
  ring

/-- The right side does not contain `D`, and a vector is determined by its inner products. -/
theorem unique_at {P : Field E M → Prop} {x : M}
    {D D' : Field E M → Field E M → TangentSpace 𝓘(ℝ, E) x} (h : Rules P x D) (h' : Rules P x D')
    (hP : ∀ v : TangentSpace 𝓘(ℝ, E) x, ∃ Z, P Z ∧ Z x = v)
    {X Y : Field E M} (hX : P X) (hY : P Y) : D X Y = D' X Y := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨Z, hZ, rfl⟩ := hP v
  have := (koszul h hX hY hZ).trans (koszul h' hX hY hZ).symm
  linarith

/-- On the domain of a chart its rule satisfies (a) and (b). -/
theorem rules_conn {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source) :
    Rules (fun X => SmoothAt X x) x (fun X Y => conn e X Y x) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  exact ⟨fun X Y hX hY => conn_torsion he hu hX hY, fun X Y Z _ hY hZ => conn_metric he hu X hY hZ⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
omit [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
theorem exists_smooth_near {x : M} (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ Z : Field E M, (∀ᶠ y in 𝓝 x, SmoothAt Z y) ∧ Z x = v := by
  obtain ⟨e, he, hx⟩ : ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source :=
    ⟨_, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  obtain ⟨w, rfl⟩ : ∃ w : E, vec e u w = v := (symm_invertible he hu).bijective.2 v
  refine ⟨field e fun _ => w, ?_, field_symm he hu _⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  have := field_smooth he (e.map_source hy) (V := fun _ => w) contDiffAt_const
  rwa [e.left_inv hy] at this

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
omit [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
theorem exists_smoothAt {x : M} (v : TangentSpace 𝓘(ℝ, E) x) :
    ∃ Z : Field E M, SmoothAt Z x ∧ Z x = v :=
  let ⟨Z, hZ, h⟩ := exists_smooth_near v
  ⟨Z, hZ.self_of_nhds, h⟩

/-- Where two charts overlap, the connections agree. -/
theorem conn_eq_conn {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) {X Y : Field E M} (hX : SmoothAt X x)
    (hY : SmoothAt Y x) : conn e X Y x = conn e' X Y x :=
  unique_at (rules_conn he hx) (rules_conn he' hx') exists_smoothAt hX hY

end metric

/-! ### Connections on `M`, and step 2 -/

section global

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (E M) in
/-- The smooth vector fields on `M`. -/
def VF := {X : Field E M // ∀ x, SmoothAt X x}

variable (E M) in
/-- The smooth functions on `M`. -/
def Fn := {f : M → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f}

theorem add_smoothAt {X Y : Field E M} {x : M} (hX : SmoothAt X x) (hY : SmoothAt Y x) :
    SmoothAt (X + Y) x := ContMDiffAt.add_section hX hY

theorem smul_smoothAt {f : M → ℝ} {X : Field E M} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hX : SmoothAt X x) :
    SmoothAt (f • X) x := ContMDiffAt.smul_section hf hX

instance : Add (VF E M) := ⟨fun X Y => ⟨X.1 + Y.1, fun x => add_smoothAt (X.2 x) (Y.2 x)⟩⟩

instance : SMul (Fn E M) (VF E M) := ⟨fun f X => ⟨f.1 • X.1, fun x => smul_smoothAt (f.2 x) (X.2 x)⟩⟩

/-- A connection on `M`. -/
structure IsConnection (D : VF E M → VF E M → VF E M) : Prop where
  add_left : ∀ X X' Y, D (X + X') Y = D X Y + D X' Y
  add_right : ∀ X Y Y', D X (Y + Y') = D X Y + D X Y'
  smul_left : ∀ (f : Fn E M) X Y, D (f • X) Y = f • D X Y
  leibniz : ∀ (f : Fn E M) X Y x,
    (D X (f • Y)).1 x = der X.1 f.1 x • Y.1 x + f.1 x • (D X Y).1 x

variable [T2Space M]

/-- A smooth function that is `1` near `p` and `0` outside a small neighbourhood of `p`. -/
theorem exists_bump {p : M} {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ φ : Fn E M, φ.1 =ᶠ[𝓝 p] 1 ∧ tsupport φ.1 ⊆ W := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.1 hW
  exact ⟨⟨f, f.contMDiff⟩, f.eventuallyEq_one, hf⟩

/-- `φ X` is a smooth field on all of `M` when `X` is smooth near the support of `φ`. -/
theorem cut_smooth (φ : Fn E M) {X : Field E M} (hX : ∀ x ∈ tsupport φ.1, SmoothAt X x) (x : M) :
    SmoothAt (φ.1 • X) x := by
  by_cases hx : x ∈ tsupport φ.1
  · exact smul_smoothAt (φ.2 x) (hX x hx)
  · have h0 : SmoothAt (0 : Field E M) x := (contMDiff_zeroSection ℝ _) x
    refine ContMDiffAt.congr_of_eventuallyEq h0 ?_
    filter_upwards [(isClosed_tsupport φ.1).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

section tensor

variable {A : VF E M → VF E M} (add : ∀ X X', A (X + X') = A X + A X')
  (smul : ∀ (f : Fn E M) X, A (f • X) = f • A X)
include add smul

/-- An operator `A` with `A(X + X') = A(X) + A(X')` and `A(f X) = f A(X)`, such as `X ↦ ∇_X Y`, on a
finite sum of products `f_i F_i`. -/
theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → Fn E M) (F : ι → VF E M) :
    ∃ Z : VF E M, Z.1 = ∑ i ∈ s, (f i).1 • (F i).1 ∧
      ∀ p, (A Z).1 p = ∑ i ∈ s, (f i).1 p • (A (F i)).1 p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let o : Fn E M := ⟨fun _ => 0, contMDiff_const⟩
    let Y : VF E M := ⟨0, fun x => (contMDiff_zeroSection ℝ _) x⟩
    refine ⟨o • Y, ?_, fun p => ?_⟩
    · funext x
      exact zero_smul ℝ (Y.1 x)
    · rw [smul]
      exact zero_smul ℝ ((A Y).1 p)
  | insert i s hi ih =>
    obtain ⟨Z, hZ, hZD⟩ := ih
    refine ⟨f i • F i + Z, ?_, fun p => ?_⟩
    · rw [Finset.sum_insert hi, ← hZ]
      rfl
    · rw [Finset.sum_insert hi, ← hZD, add, smul]
      rfl

/-- `φ² X = Σ (φ X^i)(φ ∂_i)` is a sum of products of functions and fields defined on all of `M`,
and so the value at `p` depends only on `X(p)`. -/
theorem local_left {X X' : VF E M} {p : M} (h : X.1 p = X'.1 p) :
    (A X).1 p = (A X').1 p := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p
  have hp := mem_chart_source E p
  generalize chartAt E p = e at he hp
  let b := Module.finBasis ℝ E
  obtain ⟨φ, h1, hφ⟩ := exists_bump (E := E) (e.open_source.mem_nhds hp)
  have hφp : φ.1 p = 1 := h1.self_of_nhds
  -- the fields `φ ∂_i`
  let F : Fin (Module.finrank ℝ E) → VF E M := fun i =>
    ⟨φ.1 • field e fun _ => b i, cut_smooth φ fun x hx => by
      have := field_smooth he (e.map_source (hφ hx)) (V := fun _ => b i) contDiffAt_const
      rwa [e.left_inv (hφ hx)] at this⟩
  -- the functions `φ X^i`
  have hc : ∀ (X : VF E M) i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x => φ.1 x * b.repr (comp e X.1 (e x)) i) := by
    intro X i x
    by_cases hx : x ∈ tsupport φ.1
    · refine (φ.2 x).smul ?_
      have hs := e.left_inv (hφ hx)
      have h2 := comp_smooth he (e.map_source (hφ hx)) (X := X.1) (X.2 _)
      have h3 := ((b.coord i).toContinuousLinearMap.contDiff.contDiffAt).comp _ h2
      exact (contMDiffAt_iff_contDiffAt.2 h3).comp x (chart_smoothAt he (hφ hx))
    · refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := (0 : ℝ))) ?_
      filter_upwards [(isClosed_tsupport φ.1).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have key : ∀ X : VF E M,
      (A X).1 p = ∑ i, b.repr (comp e X.1 (e p)) i • (A (F i)).1 p := by
    intro X
    obtain ⟨Z, hZ, hZD⟩ := sum_left add smul Finset.univ (fun i => ⟨_, hc X i⟩) F
    have hE : Z = φ • (φ • X) := by
      refine Subtype.ext (hZ.trans (funext fun x => ?_))
      rw [Finset.sum_apply]
      change ∑ i, (φ.1 x * b.repr (comp e X.1 (e x)) i) • (φ.1 x • field e (fun _ => b i) x) =
        φ.1 x • (φ.1 x • X.1 x)
      by_cases hx : x ∈ e.source
      · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x :=
          ⟨e x, e.map_source hx, e.left_inv hx⟩
        rw [← vec_comp he hu X.1, e.right_inv hu]
        conv_rhs => rw [← b.sum_repr (comp e X.1 u), map_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [field_symm he hu, map_smul]
        simp only [smul_smul]
        congr 1
        ring
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hφ h)]
    have hD2 : (A Z).1 p = (A X).1 p := by
      rw [hE, smul, smul]
      change φ.1 p • (φ.1 p • (A X).1 p) = _
      rw [hφp, one_smul, one_smul]
    rw [← hD2, hZD]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (φ.1 p * _) • _ = _
    rw [hφp, one_mul]
  have hcomp : comp e X.1 (e p) = comp e X'.1 (e p) := by
    have hu := e.map_source hp
    have hs : X.1 (e.symm (e p)) = X'.1 (e.symm (e p)) := by rw [e.left_inv hp]; exact h
    refine (symm_invertible he hu).injective ?_
    exact (vec_comp he hu X.1).trans (hs.trans (vec_comp he hu X'.1).symm)
  rw [key X, key X', hcomp]

end tensor

section step2

variable {D : VF E M → VF E M → VF E M} (hD : IsConnection D)
include hD

/-- `∇_X (φ Y) = (X φ) Y + φ ∇_X Y` has the value `(∇_X Y)(p)` at `p`, and `φ Y` depends only on
`Y` near `p`. -/
theorem local_right (X : VF E M) {Y Y' : VF E M} {p : M} (h : Y.1 =ᶠ[𝓝 p] Y'.1) :
    (D X Y).1 p = (D X Y').1 p := by
  obtain ⟨φ, h1, hφ⟩ := exists_bump (E := E) h
  have hE : φ • Y = φ • Y' := by
    refine Subtype.ext (funext fun x => ?_)
    change φ.1 x • Y.1 x = φ.1 x • Y'.1 x
    by_cases hx : x ∈ tsupport φ.1
    · rw [show Y.1 x = Y'.1 x from hφ hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have h0 : der X.1 φ.1 p = 0 := by
    have hc : φ.1 =ᶠ[𝓝 p] fun _ : M => (1 : ℝ) := h1
    rw [der, mvfderiv, hc.mfderiv_eq, mfderiv_const]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ.1 p)).map_zero
  have hval : ∀ Y : VF E M, (D X (φ • Y)).1 p = (D X Y).1 p := fun Y => by
    rw [hD.leibniz, h0, h1.self_of_nhds, zero_smul, zero_add, Pi.one_apply, one_smul]
  rw [← hval Y, hE, hval Y']

/-- Step 2. For every connection the vector `(∇_X Y)(p)` depends only on `X(p)` and on the values
of `Y` in a neighbourhood of `p`. -/
theorem connection_local {X X' Y Y' : VF E M} {p : M} (hX : X.1 p = X'.1 p)
    (hY : Y.1 =ᶠ[𝓝 p] Y'.1) : (D X Y).1 p = (D X' Y').1 p :=
  (local_left (A := fun X => D X Y) (fun X X' => hD.add_left X X' Y)
    (fun f X => hD.smul_left f X Y) hX).trans (local_right hD X' hY)

end step2

/-! ### Step 4: put the charts together -/

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- A connection with (a) and (b). -/
structure IsLeviCivita (D : VF E M → VF E M → VF E M) : Prop where
  isConnection : IsConnection D
  torsion : ∀ X Y x, (D X Y).1 x - (D Y X).1 x = br X.1 Y.1 x
  metric : ∀ X Y Z x, der X.1 (ip Y.1 Z.1) x =
    inner ℝ ((D X Y).1 x) (Z.1 x) + inner ℝ (Y.1 x) ((D X Z).1 x)

/-- There are enough smooth fields on `M`. -/
theorem exists_VF {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : ∃ Z : VF E M, Z.1 x = v := by
  obtain ⟨Z, hZ, rfl⟩ := exists_smooth_near v
  obtain ⟨φ, h1, hφ⟩ := exists_bump (E := E) hZ
  refine ⟨⟨φ.1 • Z, cut_smooth φ fun y hy => hφ hy⟩, ?_⟩
  change φ.1 x • Z x = Z x
  rw [h1.self_of_nhds, Pi.one_apply, one_smul]

/-- There is at most one connection with (a) and (b), and near each point it is given by the rule
of every chart. -/
theorem IsLeviCivita.eq_conn {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M}
    (hx : x ∈ e.source) (X Y : VF E M) : (D X Y).1 x = conn e X.1 Y.1 x := by
  classical
  -- both satisfy (a) and (b) at `x` for the smooth fields on `M`
  let P : Field E M → Prop := fun X => ∀ x, SmoothAt X x
  let D' : Field E M → Field E M → TangentSpace 𝓘(ℝ, E) x := fun X Y =>
    if h : P X ∧ P Y then (D ⟨X, h.1⟩ ⟨Y, h.2⟩).1 x else 0
  have hD' : ∀ X Y (hX : P X) (hY : P Y), D' X Y = (D ⟨X, hX⟩ ⟨Y, hY⟩).1 x :=
    fun X Y hX hY => dite_eq_left ⟨hX, hY⟩
  have r1 : Rules P x D' := by
    refine ⟨fun X Y hX hY => ?_, fun X Y Z hX hY hZ => ?_⟩
    · rw [hD' X Y hX hY, hD' Y X hY hX]
      exact hD.torsion ⟨X, hX⟩ ⟨Y, hY⟩ x
    · rw [hD' X Y hX hY, hD' X Z hX hZ]
      exact hD.metric ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ x
  have r2 : Rules P x (fun X Y => conn e X Y x) :=
    ⟨fun X Y hX hY => (rules_conn he hx).torsion X Y (hX x) (hY x),
      fun X Y Z hX hY hZ => (rules_conn he hx).metric X Y Z (hX x) (hY x) (hZ x)⟩
  rw [← unique_at r1 r2 (fun v => let ⟨Z, hZ⟩ := exists_VF v; ⟨Z.1, Z.2, hZ⟩) X.2 Y.2,
    hD' X.1 Y.1 X.2 Y.2]
  rfl

/-- The connections of the charts together define `∇_X Y` on all of `M`. -/
def lc (X Y : VF E M) : VF E M :=
  ⟨fun x => conn (chartAt E x) X.1 Y.1 x, fun x => by
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
    have hx := mem_chart_source E x
    have h : SmoothAt (conn (chartAt E x) X.1 Y.1) x := by
      have := conn_smooth he ((chartAt E x).map_source hx) (X.2 _) (Y.2 _)
      rwa [(chartAt E x).left_inv hx] at this
    refine ContMDiffAt.congr_of_eventuallyEq h ?_
    filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
    rw [conn_eq_conn (IsManifold.chart_mem_maximalAtlas y) he (mem_chart_source E y) hy (X.2 y)
      (Y.2 y)]⟩

/-- The rules hold because they hold near each point. -/
theorem lc_isLeviCivita : IsLeviCivita (lc (E := E) (M := M)) := by
  have key : ∀ x : M, ∃ u ∈ (chartAt E x).target, (chartAt E x).symm u = x := fun x =>
    ⟨_, (chartAt E x).map_source (mem_chart_source E x), (chartAt E x).left_inv (mem_chart_source E x)⟩
  have he : ∀ x : M, chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    fun x => IsManifold.chart_mem_maximalAtlas x
  refine ⟨⟨fun X X' Y => ?_, fun X Y Y' => ?_, fun f X Y => ?_, fun f X Y x => ?_⟩,
    fun X Y x => (rules_conn (he x) (mem_chart_source E x)).torsion _ _ (X.2 x) (Y.2 x),
    fun X Y Z x => (rules_conn (he x) (mem_chart_source E x)).metric _ _ _ (X.2 x) (Y.2 x) (Z.2 x)⟩
  · refine Subtype.ext (funext fun x => ?_)
    change conn (chartAt E x) (X.1 + X'.1) Y.1 x = conn (chartAt E x) X.1 Y.1 x +
      conn (chartAt E x) X'.1 Y.1 x
    have := conn_add_left (he x) X.1 X'.1 Y.1 ((chartAt E x).map_source (mem_chart_source E x))
    rwa [(chartAt E x).left_inv (mem_chart_source E x)] at this
  · refine Subtype.ext (funext fun x => ?_)
    change conn (chartAt E x) X.1 (Y.1 + Y'.1) x = conn (chartAt E x) X.1 Y.1 x +
      conn (chartAt E x) X.1 Y'.1 x
    have := conn_add_right (he x) X.1 ((chartAt E x).map_source (mem_chart_source E x))
      (Y.2 _) (Y'.2 _)
    rwa [(chartAt E x).left_inv (mem_chart_source E x)] at this
  · refine Subtype.ext (funext fun x => ?_)
    change conn (chartAt E x) (f.1 • X.1) Y.1 x = f.1 x • conn (chartAt E x) X.1 Y.1 x
    have := conn_smul_left (he x) f.1 X.1 Y.1 ((chartAt E x).map_source (mem_chart_source E x))
    rwa [(chartAt E x).left_inv (mem_chart_source E x)] at this
  · change conn (chartAt E x) X.1 (f.1 • Y.1) x = der X.1 f.1 x • Y.1 x +
      f.1 x • conn (chartAt E x) X.1 Y.1 x
    have := conn_leibniz (he x) X.1 ((chartAt E x).map_source (mem_chart_source E x)) (f.2 _)
      (Y.2 _)
    rwa [(chartAt E x).left_inv (mem_chart_source E x)] at this

/-- The coordinate field `∂_i` on the domain of the chart. -/
def partialField {ι : Type*} (e : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E) (i : ι) :
    Field E M := field e fun _ => b i

/-- **geo.riemannian.connection.proof**. On a Riemannian manifold there is exactly one connection
with (a) and (b). For every chart `e` and every basis `b` of coordinate directions, `∂_i` is the
image of `b i`; the connection has at a point of the chart the value `Γ_ij^k ∂_k` on all fields
that agree near the point with `∂_i` and `∂_j`, and in general the value
`(X^i ∂_i Y^k + Γ_ij^k X^i Y^j) ∂_k`. -/
theorem connection :
    ∃ D : VF E M → VF E M → VF E M, IsLeviCivita D ∧ (∀ D', IsLeviCivita D' → D' = D) ∧
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ x ∈ e.source,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E),
        (∀ i u, u ∈ e.target →
          partialField e b i (e.symm u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u (b i)) ∧
        (∀ (X Y : VF E M) (i j : ι), X.1 =ᶠ[𝓝 x] partialField e b i →
          Y.1 =ᶠ[𝓝 x] partialField e b j →
          (D X Y).1 x = ∑ k, Γ e b i j k (e x) • partialField e b k x) ∧
        ∀ (X Y : VF E M) (a c : ι → E → ℝ),
          (∀ᶠ y in 𝓝 x, X.1 y = ∑ i, a i (e y) • partialField e b i y) →
          (∀ᶠ y in 𝓝 x, Y.1 y = ∑ j, c j (e y) • partialField e b j y) →
          (D X Y).1 x = ∑ k, (∑ i, a i (e x) * fderiv ℝ (c k) (e x) (b i) +
            ∑ i, ∑ j, Γ e b i j k (e x) * a i (e x) * c j (e x)) • partialField e b k x := by
  refine ⟨lc, lc_isLeviCivita, fun D' hD' => ?_, fun e he x hx ι _ _ b => ?_⟩
  · -- uniqueness
    funext X Y
    refine Subtype.ext (funext fun x => ?_)
    rw [hD'.eq_conn (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)]
    rfl
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [e.right_inv hu]
  -- the components of a field that is given near the point
  have hcomp : ∀ (X : Field E M) (V : E → E), X =ᶠ[𝓝 (e.symm u)] field e V → comp e X =ᶠ[𝓝 u] V := by
    intro X V h
    filter_upwards [(e.continuousAt_symm hu).eventually h, e.open_target.mem_nhds hu] with v hv hv'
    refine (symm_invertible he hv').injective ?_
    exact (vec_comp he hv' X).trans (hv.trans (field_symm he hv' V))
  have hgen : ∀ (X Y : VF E M) (a c : ι → E → ℝ),
      (∀ᶠ y in 𝓝 (e.symm u), X.1 y = ∑ i, a i (e y) • partialField e b i y) →
      (∀ᶠ y in 𝓝 (e.symm u), Y.1 y = ∑ j, c j (e y) • partialField e b j y) →
      (lc X Y).1 (e.symm u) = ∑ k, (∑ i, a i u * fderiv ℝ (c k) u (b i) +
        ∑ i, ∑ j, Γ e b i j k u * a i u * c j u) • partialField e b k (e.symm u) := by
    intro X Y a c hX hY
    have hf : ∀ a : ι → E → ℝ, ∀ y ∈ e.source, ∑ i, a i (e y) • partialField e b i y =
        field e (fun v => ∑ i, a i v • b i) y := by
      intro a y hy
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ e.target, e.symm v = y := ⟨e y, e.map_source hy, e.left_inv hy⟩
      rw [field_symm he hv, map_sum, e.right_inv hv]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, partialField, field_symm he hv]
    have hX' := hcomp X.1 (fun v => ∑ i, a i v • b i) (by
      filter_upwards [hX, e.open_source.mem_nhds hx] with y h1 h2 using h1.trans (hf a y h2))
    have hY' := hcomp Y.1 (fun v => ∑ i, c i v • b i) (by
      filter_upwards [hY, e.open_source.mem_nhds hx] with y h1 h2 using h1.trans (hf c y h2))
    -- the functions `Y^k` are smooth
    have hck : ∀ k, DifferentiableAt ℝ (c k) u := by
      intro k
      have h1 := ((b.coord k).toContinuousLinearMap.contDiff.contDiffAt.comp u
        (comp_smooth he hu (Y.2 _))).differentiableAt (by simp)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hY'] with v hv
      rw [Function.comp_apply, hv]
      simp [Finsupp.single_apply]
    have hd : fderiv ℝ (comp e Y.1) u (∑ i, a i u • b i) =
        ∑ k, (∑ i, a i u * fderiv ℝ (c k) u (b i)) • b k := by
      rw [hY'.fderiv_eq, (HasFDerivAt.fun_sum fun k _ =>
        ((hck k).hasFDerivAt.smul_const (b k))).fderiv]
      simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hG : christ e u (∑ i, a i u • b i) (∑ j, c j u • b j) =
        ∑ k, (∑ i, ∑ j, Γ e b i j k u * a i u * c j u) • b k := by
      have h1 : christ e u (∑ i, a i u • b i) (∑ j, c j u • b j) =
          ∑ i, ∑ j, ∑ k, (Γ e b i j k u * a i u * c j u) • b k := by
        have h3 : ∀ z : E, christ e u (∑ i, a i u • b i) z =
            ∑ i, a i u • christ e u (b i) z := fun z => by simp
        rw [h3]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, christ_index he b hu, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        module
      rw [h1]
      simp only [Finset.sum_smul]
      have h2 : ∀ i, ∑ j, ∑ k, (Γ e b i j k u * a i u * c j u) • b k =
          ∑ k, ∑ j, (Γ e b i j k u * a i u * c j u) • b k := fun i => Finset.sum_comm
      simp only [h2]
      exact Finset.sum_comm
    rw [lc_isLeviCivita.eq_conn he hx, conn_symm he hu, hX'.self_of_nhds, hY'.self_of_nhds, hd, hG,
      ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, map_smul, partialField, field_symm he hu]
  refine ⟨fun i v hv => field_symm he hv _, fun X Y i j hX hY => ?_, hgen⟩
  rw [lc_isLeviCivita.eq_conn he hx, conn_symm he hu, (hcomp _ _ hY).fderiv_eq,
    (hcomp _ _ hX).self_of_nhds, (hcomp _ _ hY).self_of_nhds, fderiv_fun_const]
  change vec e u (0 + _) = _
  rw [zero_add, christ_index he b hu, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, partialField, field_symm he hu]

end global

end Arche.Lessons.Riemannian.Connection

