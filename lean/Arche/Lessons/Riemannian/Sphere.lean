import Arche.Lessons.Riemannian.Curvature
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The curvature of a sphere

The computations need of the sphere only this: a manifold `M` with a smooth map `ι : M → F` into a
Euclidean space with `|ι| = ϱ`, with the metric induced by `ι`, and with `dim F = dim M + 1`
(`IsSphere`). At the end `M` is the sphere itself.
-/

open Set Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace Arche.Lessons.Riemannian.Sphere

set_option linter.unusedSectionVars false

open Connection Parallel Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The ordinary derivative -/

/-- The ordinary derivative of `W : M → F` at `x`, applied to tangent vectors. -/
def df (W : M → F) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] F := mvfderiv 𝓘(ℝ, E) W x

/-- `D_X W`, the ordinary derivative of `W : M → F` in the direction `X`. -/
def dd (X : Field E M) (W : M → F) (x : M) : F := df (E := E) W x (X x)

/-- The field `Y` as a map with values in `F`. -/
def emb (ι : M → F) (Y : Field E M) (x : M) : F := df (E := E) ι x (Y x)

omit [FiniteDimensional ℝ F] in
theorem df_vec {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {u : E} (hu : u ∈ e.target) {W : M → F}
    (hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) W (e.symm u)) (a : E) :
    df (E := E) W (e.symm u) (vec e u a) = fderiv ℝ (fun v => W (e.symm v)) u a := by
  have h := mvfderiv_comp u hW ((symm_smoothAt he hu).mdifferentiableAt (by simp))
  rw [mvfderiv_eq_fderiv] at h
  exact (congrArg (fun L : E →L[ℝ] F => L a) h).symm

omit [FiniteDimensional ℝ F] in
theorem dd_eq {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {u : E} (hu : u ∈ e.target) {W : M → F}
    (hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) W (e.symm u)) (X : Field E M) :
    dd X W (e.symm u) = fderiv ℝ (fun v => W (e.symm v)) u (comp e X u) := by
  rw [dd, ← df_vec he hu hW, vec_comp he hu]

section rules

variable {x : M} {V W : M → F} (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ V x)
  (hW : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ W x)

omit [FiniteDimensional ℝ F] in
theorem in_chart (x : M) : ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∃ u ∈ e.target,
    e.symm u = x :=
  ⟨_, IsManifold.chart_mem_maximalAtlas x, _, (chartAt E x).map_source (mem_chart_source E x),
    (chartAt E x).left_inv (mem_chart_source E x)⟩

omit [FiniteDimensional ℝ F] in
theorem chart_diff {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {u : E} (hu : u ∈ e.target) (hW : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ W (e.symm u)) :
    ContDiffAt ℝ ∞ (fun v => W (e.symm v)) u :=
  contMDiffAt_iff_contDiffAt.1 (hW.comp u (symm_smoothAt he hu))

include hV hW in
omit [FiniteDimensional ℝ F] in
/-- `X⟨V, W⟩ = ⟨D_X V, W⟩ + ⟨V, D_X W⟩`. -/
theorem der_inner (X : Field E M) :
    der X (fun y => ⟪V y, W y⟫) x = ⟪dd X V x, W x⟫ + ⟪V x, dd X W x⟫ := by
  obtain ⟨e, he, u, hu, rfl⟩ := in_chart (E := E) x
  have h1 := (chart_diff he hu hV).differentiableAt (by simp)
  have h2 := (chart_diff he hu hW).differentiableAt (by simp)
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ⟪V y, W y⟫) (e.symm u) :=
    (contDiff_inner (𝕜 := ℝ) (E := F) (n := ∞)).contMDiff.contMDiffAt.comp (e.symm u)
      (hV.prodMk_space hW)
  rw [der_eq he hu (h3.mdifferentiableAt (by simp)), dd_eq he hu (hV.mdifferentiableAt (by simp)),
    dd_eq he hu (hW.mdifferentiableAt (by simp)), fderiv_inner_apply ℝ h1 h2, add_comm]

include hV hW in
omit [FiniteDimensional ℝ F] in
theorem dd_add (X : Field E M) : dd X (fun y => V y + W y) x = dd X V x + dd X W x := by
  obtain ⟨e, he, u, hu, rfl⟩ := in_chart (E := E) x
  have h1 := (chart_diff he hu hV).differentiableAt (by simp)
  have h2 := (chart_diff he hu hW).differentiableAt (by simp)
  rw [dd_eq he hu (W := fun y => V y + W y) ((hV.add hW).mdifferentiableAt (by simp)),
    dd_eq he hu (hV.mdifferentiableAt (by simp)),
    dd_eq he hu (hW.mdifferentiableAt (by simp)), fderiv_fun_add h1 h2]
  rfl

include hW in
omit [FiniteDimensional ℝ F] in
theorem dd_smul (X : Field E M) {f : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    dd X (fun y => f y • W y) x = der X f x • W x + f x • dd X W x := by
  obtain ⟨e, he, u, hu, rfl⟩ := in_chart (E := E) x
  have h1 := (chart_diff he hu hf).differentiableAt (by simp)
  have h2 := (chart_diff he hu hW).differentiableAt (by simp)
  rw [dd_eq he hu (W := fun y => f y • W y) ((hf.smul hW).mdifferentiableAt (by simp)),
    der_eq he hu (hf.mdifferentiableAt (by simp)),
    dd_eq he hu (hW.mdifferentiableAt (by simp)), fderiv_fun_smul h1 h2, add_comm]
  rfl

end rules

omit [FiniteDimensional ℝ F] in
/-- `D_x x = X`: the field `Y` as a map into `F` is smooth where `Y` is. -/
theorem emb_smoothAt {ι : M → F} (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ι) {Y : Field E M} {x : M}
    (hY : SmoothAt Y x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (emb ι Y) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, F).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) ι)
      (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    ContMDiffAt.contMDiffAt_tangentMap (n := ∞) (hι x) (by simp)
  have h2 := h1.comp x hY
  exact ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)) _).comp x h2

omit [FiniteDimensional ℝ F] in
/-- `D_X Y - D_Y X = [X, Y]`: the second derivatives cancel. -/
theorem dd_torsion {ι : M → F} (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ι) {X Y : Field E M} {x : M}
    (hX : SmoothAt X x) (hY : SmoothAt Y x) :
    dd X (emb ι Y) x - dd Y (emb ι X) x = emb ι (br X Y) x := by
  obtain ⟨e, he, u, hu, rfl⟩ := in_chart (E := E) x
  have hφ := chart_diff he hu (hι (e.symm u))
  have hφ' := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hc : ∀ Y : Field E M, (fun v => emb ι Y (e.symm v)) =ᶠ[𝓝 u]
      fun v => fderiv ℝ (fun v => ι (e.symm v)) v (comp e Y v) := fun Y => by
    filter_upwards [e.open_target.mem_nhds hu] with v hv
    exact dd_eq he hv ((hι _).mdifferentiableAt (by simp)) Y
  have key : ∀ X Y : Field E M, SmoothAt Y (e.symm u) → dd X (emb ι Y) (e.symm u) =
      fderiv ℝ (fderiv ℝ (fun v => ι (e.symm v))) u (comp e X u) (comp e Y u) +
        fderiv ℝ (fun v => ι (e.symm v)) u (fderiv ℝ (comp e Y) u (comp e X u)) := by
    intro X Y hY
    rw [dd_eq he hu ((emb_smoothAt hι hY).mdifferentiableAt (by simp)), (hc Y).fderiv_eq,
      fderiv_clm_apply hφ' ((comp_smooth he hu hY).differentiableAt (by simp)), add_comm]
    rfl
  have hs := hφ.isSymmSndFDerivAt (by simp) (comp e X u) (comp e Y u)
  have h3 : emb ι (br X Y) (e.symm u) = fderiv ℝ (fun v => ι (e.symm v)) u (comp e (br X Y) u) :=
    dd_eq he hu ((hι _).mdifferentiableAt (by simp)) _
  rw [key X Y hY, key Y X hX, h3, comp_br he hu hX hY, map_sub, hs]
  abel

omit [FiniteDimensional ℝ F] in
/-- `D_X D_Y W - D_Y D_X W - D_[X,Y] W = 0`. -/
theorem dd_flat {W : M → F} (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ W) (X Y : VF E M) (x : M) :
    dd X.1 (dd Y.1 W) x - dd Y.1 (dd X.1 W) x - dd (br X.1 Y.1) W x = 0 :=
  sub_eq_zero.2 (dd_torsion hW (X.2 x) (Y.2 x))

/-! ### The sphere -/

section sphere

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- `ι` represents `M` as a sphere of the radius `ϱ` in `F`, with the inner product of `F` on the
tangent spaces. -/
structure IsSphere (ι : M → F) (ϱ : ℝ) : Prop where
  pos : 0 < ϱ
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ι
  norm : ∀ x, ‖ι x‖ = ϱ
  metric : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), (inner ℝ v w : ℝ) = ⟪df (E := E) ι x v, df (E := E) ι x w⟫
  dim : Module.finrank ℝ F = Module.finrank ℝ E + 1

variable {ι : M → F} {ϱ : ℝ} (h : IsSphere (E := E) ι ϱ)
include h

theorem IsSphere.sq (x : M) : ⟪ι x, ι x⟫ = ϱ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, h.norm]

theorem IsSphere.ne : ϱ ^ 2 ≠ 0 := (pow_pos h.pos 2).ne'

theorem IsSphere.inj (x : M) : Function.Injective (df (E := E) ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have := h.metric x v v
  rw [hv, inner_zero_left] at this
  exact inner_self_eq_zero.1 this

/-- Tangent vectors are perpendicular to `x`. -/
theorem IsSphere.perp (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ⟪ι x, df (E := E) ι x v⟫ = 0 := by
  obtain ⟨X, -, rfl⟩ := exists_smoothAt v
  have h1 := der_inner (h.smooth x) (h.smooth x) X
  have h2 : (fun y => ⟪ι y, ι y⟫) = fun _ => ϱ ^ 2 := funext h.sq
  rw [h2, der, mvfderiv_const] at h1
  have h3 : (0 : ℝ) = ⟪dd X ι x, ι x⟫ + ⟪ι x, dd X ι x⟫ := h1
  rw [real_inner_comm] at h3
  change ⟪ι x, dd X ι x⟫ = 0
  linarith

/-- `T_x S = {v : ⟨v, x⟩ = 0}`. -/
theorem IsSphere.surj (x : M) {w : F} (hw : ⟪ι x, w⟫ = 0) :
    ∃ v : TangentSpace 𝓘(ℝ, E) x, df (E := E) ι x v = w := by
  let A : E →ₗ[ℝ] F := (df (E := E) ι x).toLinearMap
  have hA : Function.Injective A := h.inj x
  have h0 : ι x ≠ 0 := fun h0 => h.pos.ne' (by rw [← h.norm x, h0, norm_zero])
  have hle : A.range ≤ (ℝ ∙ ι x)ᗮ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h.perp x v)
  have hd : Module.finrank ℝ A.range = Module.finrank ℝ (ℝ ∙ ι x)ᗮ := by
    have h1 := (ℝ ∙ ι x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton h0, h.dim] at h1
    rw [LinearMap.finrank_range_of_inj hA]
    omega
  have he := Submodule.eq_of_le_of_finrank_eq hle hd
  have : w ∈ A.range := he ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw
  exact this

theorem IsSphere.exists_tan (x : M) (w : F) : ∃ v : TangentSpace 𝓘(ℝ, E) x,
    df (E := E) ι x v = w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x := by
  refine h.surj x ?_
  rw [inner_sub_right, real_inner_smul_right, h.sq, div_mul_cancel₀ _ h.ne, sub_self]

/-- The tangential part of a vector of `F` at the point `x`. -/
def IsSphere.tan (x : M) (w : F) : TangentSpace 𝓘(ℝ, E) x := (h.exists_tan x w).choose

theorem IsSphere.df_tan (x : M) (w : F) :
    df (E := E) ι x (h.tan x w) = w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x := (h.exists_tan x w).choose_spec

/-- The normal part does not contribute to the product with a tangent vector. -/
theorem IsSphere.inner_tan (x : M) (w : F) (v : TangentSpace 𝓘(ℝ, E) x) :
    (inner ℝ (h.tan x w) v : ℝ) = ⟪w, df (E := E) ι x v⟫ := by
  rw [h.metric, h.df_tan, inner_sub_left, real_inner_smul_left, h.perp, mul_zero, sub_zero]

theorem IsSphere.tan_add (x : M) (w w' : F) : h.tan x (w + w') = h.tan x w + h.tan x w' := by
  refine h.inj x ?_
  rw [map_add, h.df_tan, h.df_tan, h.df_tan, inner_add_right]
  module

theorem IsSphere.tan_smul (x : M) (a : ℝ) (w : F) : h.tan x (a • w) = a • h.tan x w := by
  refine h.inj x ?_
  rw [map_smul, h.df_tan, h.df_tan, real_inner_smul_right]
  module

theorem IsSphere.tan_sub (x : M) (w w' : F) : h.tan x (w - w') = h.tan x w - h.tan x w' := by
  refine h.inj x ?_
  rw [map_sub, h.df_tan, h.df_tan, h.df_tan, inner_sub_right]
  module

theorem IsSphere.tan_df (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : h.tan x (df (E := E) ι x v) = v := by
  refine h.inj x ?_
  rw [h.df_tan, h.perp, zero_div, zero_smul, sub_zero]

theorem IsSphere.tan_self (x : M) : h.tan x (ι x) = 0 := by
  refine h.inj x ?_
  rw [h.df_tan, h.sq, div_self h.ne, one_smul, sub_self, map_zero]

/-! ### The connection -/

/-- Differentiating `⟨Y, x⟩ = 0` gives `⟨D_X Y, x⟩ = -⟨X, Y⟩`. -/
theorem IsSphere.normal {Y : Field E M} (X : Field E M) {x : M} (hY : SmoothAt Y x) :
    ⟪ι x, dd X (emb ι Y) x⟫ = -inner ℝ (X x) (Y x) := by
  have h1 := der_inner (h.smooth x) (emb_smoothAt h.smooth hY) X
  have h2 : (fun y => ⟪ι y, emb ι Y y⟫) = fun _ => (0 : ℝ) := funext fun y => h.perp y (Y y)
  rw [h2, der, mvfderiv_const] at h1
  have h3 : (0 : ℝ) = ⟪dd X ι x, emb ι Y x⟫ + ⟪ι x, dd X (emb ι Y) x⟫ := h1
  have h4 : (inner ℝ (X x) (Y x) : ℝ) = ⟪dd X ι x, emb ι Y x⟫ := h.metric x _ _
  linarith

/-- The tangential part of `D_X Y` satisfies the product rule and has no torsion. -/
theorem IsSphere.rules (x : M) :
    Rules (fun X : Field E M => SmoothAt X x) x (fun X Y => h.tan x (dd X (emb ι Y) x)) := by
  refine ⟨fun X Y hX hY => ?_, fun X Y Z _ hY hZ => ?_⟩
  · rw [← h.tan_sub, dd_torsion h.smooth hX hY]
    exact h.tan_df x _
  · have h1 : ip Y Z = fun y => ⟪emb ι Y y, emb ι Z y⟫ := funext fun y => h.metric y _ _
    rw [h1, der_inner (emb_smoothAt h.smooth hY) (emb_smoothAt h.smooth hZ), h.inner_tan,
      real_inner_comm (h.tan x _) (Y x), h.inner_tan, real_inner_comm (df (E := E) ι x (Y x))]
    rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- So it is the connection of Levi-Civita. -/
theorem IsSphere.conn_eq {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source) {X Y : Field E M}
    (hX : SmoothAt X x) (hY : SmoothAt Y x) : conn e X Y x = h.tan x (dd X (emb ι Y) x) :=
  unique_at (rules_conn he hx) (h.rules x) exists_smoothAt hX hY

theorem IsSphere.lc_eq [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (X Y : VF E M) (x : M) : (D X Y).1 x = h.tan x (dd X.1 (emb ι Y.1) x) := by
  rw [hD.eq_conn (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)]
  exact h.conn_eq (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x) (X.2 x) (Y.2 x)

/-- `D_X Y = ∇_X Y - (⟨X, Y⟩ / ϱ²) x`. -/
theorem IsSphere.gauss [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (X Y : VF E M) (x : M) : dd X.1 (emb ι Y.1) x =
      emb ι (D X Y).1 x - ((inner ℝ (X.1 x) (Y.1 x) : ℝ) / ϱ ^ 2) • ι x := by
  rw [emb, h.lc_eq hD, h.df_tan, h.normal X.1 (Y.2 x)]
  module

/-! ### The curvature -/

/-- The tangential part of `D_X D_Y Z = D_X (∇_Y Z) - D_X ((⟨Y, Z⟩ / ϱ²) x)`. -/
theorem IsSphere.second [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (X Y Z : VF E M) (x : M) : h.tan x (dd X.1 (dd Y.1 (emb ι Z.1)) x) =
      (D X (D Y Z)).1 x - ((inner ℝ (Y.1 x) (Z.1 x) : ℝ) / ϱ ^ 2) • X.1 x := by
  let f : Fn E M := ⟨fun y => -(1 / ϱ ^ 2) * ip Y.1 Z.1 y,
    contMDiff_const.mul fun y => ip_smooth (Y.2 y) (Z.2 y)⟩
  have h1 : dd Y.1 (emb ι Z.1) = fun y => emb ι (D Y Z).1 y + f.1 y • ι y := funext fun y => by
    rw [h.gauss hD Y Z y]
    change _ = _ + (-(1 / ϱ ^ 2) * (inner ℝ (Y.1 y) (Z.1 y) : ℝ)) • ι y
    module
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y => f.1 y • ι y) x := (f.2 x).smul (h.smooth x)
  rw [h1, dd_add (emb_smoothAt h.smooth ((D Y Z).2 x)) h2, dd_smul (h.smooth x) _ (f.2 x),
    h.tan_add, h.tan_add, h.tan_smul, h.tan_smul, h.tan_self, smul_zero, zero_add, ← h.lc_eq hD]
  have h3 : h.tan x (dd X.1 ι x) = X.1 x := h.tan_df x _
  rw [h3]
  change _ + (-(1 / ϱ ^ 2) * (inner ℝ (Y.1 x) (Z.1 x) : ℝ)) • X.1 x = _
  module

/-- `R(X, Y)Z = (⟨Y, Z⟩ X - ⟨X, Z⟩ Y) / ϱ²`. -/
theorem IsSphere.curv [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (p : M) (x y z : TangentSpace 𝓘(ℝ, E) p) :
    Rm hD p x y z = (1 / ϱ ^ 2) • ((inner ℝ y z : ℝ) • x - (inner ℝ x z : ℝ) • y) := by
  obtain ⟨X, rfl⟩ := exists_VF x
  obtain ⟨Y, rfl⟩ := exists_VF y
  obtain ⟨Z, rfl⟩ := exists_VF z
  have h0 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (emb ι Z.1) := fun y => emb_smoothAt h.smooth (Z.2 y)
  have h1 := congrArg (h.tan p) (dd_flat h0 X Y p)
  have h2 : h.tan p 0 = 0 := by simpa using h.tan_smul p 0 0
  have h3 : h.tan p (dd (br X.1 Y.1) (emb ι Z.1) p) = (D (brV X Y) Z).1 p :=
    (h.lc_eq hD (brV X Y) Z p).symm
  rw [h2, h.tan_sub, h.tan_sub, h.second hD, h.second hD, h3] at h1
  rw [Rm_apply, R_val, ← sub_eq_zero, ← h1]
  module

theorem IsSphere.sec [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (p : M) {x y : TangentSpace 𝓘(ℝ, E) p} (hl : LinearIndependent ℝ ![x, y]) :
    Curvature.sec (Rm hD p) x y = 1 / ϱ ^ 2 := by
  have h1 : (inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2 : ℝ) ≠ 0 := by
    intro h0
    have h2 : (inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2 : ℝ) = 0 := h0
    have hy : y ≠ 0 := hl.ne_zero 1
    have hyy : (inner ℝ y y : ℝ) ≠ 0 := inner_self_ne_zero.2 hy
    -- then `⟨y, y⟩ x - ⟨x, y⟩ y` has the length `0`
    have h3 : (inner ℝ y y : ℝ) • x + (-inner ℝ x y : ℝ) • y = 0 := by
      refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm x y]
      linear_combination (inner ℝ y y : ℝ) * h2
    exact hyy (LinearIndependent.pair_iff.1 hl _ _ h3).1
  rw [Curvature.sec, h.curv hD, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm x y, mul_div_assoc,
    show (inner ℝ y y * inner ℝ x x - inner ℝ x y * inner ℝ x y : ℝ) =
      inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2 by ring, div_self h1, mul_one]

/-- `Ric(v) = (n - 1) / ϱ² |v|²`. -/
theorem IsSphere.ric [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    (p : M) (v : TangentSpace 𝓘(ℝ, E) p) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (TangentSpace 𝓘(ℝ, E) p)) :
    ∑ i, (inner ℝ (Rm hD p (b i) v v) (b i) : ℝ) =
      ((Module.finrank ℝ E : ℝ) - 1) / ϱ ^ 2 * inner ℝ v v := by
  have h1 : ∀ i, (inner ℝ (Rm hD p (b i) v v) (b i) : ℝ) =
      1 / ϱ ^ 2 * (inner ℝ v v - inner ℝ v (b i) * inner ℝ (b i) v) := fun i => by
    have h2 : (inner ℝ (b i) (b i) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    rw [h.curv hD, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h2, mul_one, mul_comm (inner ℝ (b i) v : ℝ)]
  have h3 : (Fintype.card κ : ℝ) = Module.finrank ℝ E :=
    congrArg Nat.cast (Module.finrank_eq_card_basis b.toBasis).symm
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, Finset.sum_sub_distrib,
    b.sum_inner_mul_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h3]
  ring

/-! ### The geodesics -/

section curves

variable {c : ℝ → M} {I : Set ℝ}

/-- A field along `c` as a curve in `F`. -/
def embc (ι : M → F) (c : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) : F :=
  df (E := E) ι (c t) (V t)

theorem IsSphere.embc_smooth {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} {t : ℝ}
    (hV : Sm c I V t) : ContDiffWithinAt ℝ ∞ (embc ι c V) I t := by
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, F).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) ι)
      (⟨c t, V t⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    ContMDiffAt.contMDiffAt_tangentMap (n := ∞) (h.smooth (c t)) (by simp)
  have h2 := h1.comp_contMDiffWithinAt t hV
  exact contMDiffWithinAt_iff_contDiffWithinAt.1
    (((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)) _).comp_contMDiffWithinAt t h2)

/-- The chain rule for a function along the curve. -/
theorem chain {W : M → F} {t : ℝ} (hW : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) W (c t))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I t) (hI : UniqueDiffWithinAt ℝ I t) :
    derivWithin (fun r => W (c r)) I t = df (E := E) W (c t) (vel c I t) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun r => W (c r)) I t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) W (c t)).comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I t) :=
    mfderiv_comp_mfderivWithin t hW hc hI.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h1
  exact congrArg (fun L : ℝ →L[ℝ] F => L 1) h1

/-- The tangential part of the ordinary derivative obeys the rules of the derivative along `c`. -/
theorem IsSphere.rulesAt (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ}
    (ht : t ∈ I) : RulesAt c I t (fun V => h.tan (c t) (derivWithin (embc ι c V.1) I t)) := by
  have hd : ∀ V : FA (E := E) c I, DifferentiableWithinAt ℝ (embc ι c V.1) I t := fun V =>
    (h.embc_smooth (V.2 t ht)).differentiableWithinAt (by simp)
  refine ⟨fun V W Z hZ => ?_, fun f hf V Z hZ => ?_, fun V Y hV hY => ?_⟩
  · have h1 : embc ι c Z.1 = embc ι c V.1 + embc ι c W.1 := funext fun r => by
      rw [embc, hZ, map_add]; rfl
    rw [h1, derivWithin_add (hd V) (hd W), h.tan_add]
  · have h1 : embc ι c Z.1 = fun r => f r • embc ι c V.1 r := funext fun r => by
      rw [embc, hZ, map_smul]; rfl
    have h2 : h.tan (c t) (embc ι c V.1 t) = V.1 t := h.tan_df _ _
    rw [h1, derivWithin_fun_smul ((hf t ht).differentiableWithinAt (by simp)) (hd V), h.tan_add,
      h.tan_smul, h.tan_smul, h2, add_comm]
  · obtain ⟨X, hX, hXv⟩ := exists_smoothAt (vel (E := E) c I t)
    have h1 : embc ι c V.1 =ᶠ[𝓝[I] t] fun r => emb ι Y (c r) :=
      hV.mono fun r hr => congrArg (df (E := E) ι (c r)) hr
    have hY' := hY.self_of_nhds
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
    rw [h1.derivWithin_eq (h1.self_of_nhdsWithin ht),
      chain h ((emb_smoothAt h.smooth hY').mdifferentiableAt (by simp))
        ((hc t ht).mdifferentiableWithinAt (by simp)) (hI t ht), ← hXv,
      ← nab_eq_nabla he (mem_chart_source E _) _ hY',
      ← conn_eq_nab he (mem_chart_source E _), h.conn_eq he (mem_chart_source E _) hX hY']
    rfl

/-- For a curve on the sphere the derivative along `c` is the tangential part of the ordinary
derivative. -/
theorem IsSphere.along_eq (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ}
    (ht : t ∈ I) (V : FA (E := E) c I) :
    along c I V.1 t = h.tan (c t) (derivWithin (embc ι c V.1) I t) :=
  ((h.rulesAt hc hI ht).eq_cd (IsManifold.chart_mem_maximalAtlas _) hc hI ht
    (mem_chart_source E _) V).symm

/-- The velocity is a smooth field along `c`. -/
theorem vel_smooth (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ}
    (ht : t ∈ I) : Sm c I (vel (E := E) c I) t := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
  have hx := mem_chart_source E (c t)
  refine (sm_iff he hc ht hx).2 ?_
  refine (((coord_smooth he hc ht hx).fderivWithin_right (m := ∞) hI (by simp) ht).clm_apply
    (contDiffWithinAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq ?_ (dn_vel he hc hI ht hx)
  filter_upwards [near_source he hc ht hx, self_mem_nhdsWithin] with r hr hrI
  exact dn_vel he hc hI hrI hr

/-- A geodesic on `I`: a smooth curve whose velocity is parallel along the curve. -/
def Geodesic (c : ℝ → M) (I : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I ∧ ∀ t ∈ I, along c I (vel (E := E) c I) t = 0

/-- A curve on `S` is a geodesic if and only if `c''` has no tangential part. -/
theorem IsSphere.geodesic_iff (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) :
    Geodesic (E := E) c I ↔ ∀ t ∈ I,
      h.tan (c t) (derivWithin (derivWithin (fun r => ι (c r)) I) I t) = 0 := by
  have key : ∀ t ∈ I, along c I (vel (E := E) c I) t =
      h.tan (c t) (derivWithin (derivWithin (fun r => ι (c r)) I) I t) := fun t ht => by
    have h1 : ∀ r ∈ I, embc ι c (vel (E := E) c I) r = derivWithin (fun r => ι (c r)) I r := fun r hr =>
      (chain h ((h.smooth _).mdifferentiableAt (by simp))
        ((hc r hr).mdifferentiableWithinAt (by simp)) (hI r hr)).symm
    rw [← derivWithin_congr h1 (h1 t ht)]
    exact h.along_eq hc hI ht ⟨vel (E := E) c I, fun r hr => vel_smooth h hc hI hr⟩
  exact ⟨fun hg t ht => (key t ht).symm.trans (hg.2 t ht),
    fun hg => ⟨hc, fun t ht => (key t ht).trans (hg t ht)⟩⟩

end curves

end sphere

/-- The curve `ϱ cos(at/ϱ) u + ϱ sin(at/ϱ) e` with the speed `a`. -/
def circ (ϱ a : ℝ) (u e : F) (t : ℝ) : F :=
  (ϱ * Real.cos (a * t / ϱ)) • u + (ϱ * Real.sin (a * t / ϱ)) • e

omit [FiniteDimensional ℝ F] in
theorem circ_deriv {ϱ : ℝ} (hϱ : ϱ ≠ 0) (a : ℝ) (u e : F) (t : ℝ) :
    HasDerivAt (circ ϱ a u e) ((-a * Real.sin (a * t / ϱ)) • u + (a * Real.cos (a * t / ϱ)) • e) t := by
  have h1 : HasDerivAt (fun t => a * t / ϱ) (a / ϱ) t := by
    simpa using ((hasDerivAt_id t).const_mul a).div_const ϱ
  have h2 := ((h1.cos.const_mul ϱ).smul_const u).add ((h1.sin.const_mul ϱ).smul_const e)
  refine h2.congr_deriv ?_
  congr 1 <;> congr 1 <;> field_simp

omit [FiniteDimensional ℝ F] in
/-- `c'' = -(a² / ϱ²) c`. -/
theorem circ_deriv₂ {ϱ : ℝ} (hϱ : ϱ ≠ 0) (a : ℝ) (u e : F) (t : ℝ) :
    HasDerivAt (fun t => (-a * Real.sin (a * t / ϱ)) • u + (a * Real.cos (a * t / ϱ)) • e)
      (-(a ^ 2 / ϱ ^ 2) • circ ϱ a u e t) t := by
  have h1 : HasDerivAt (fun t => a * t / ϱ) (a / ϱ) t := by
    simpa using ((hasDerivAt_id t).const_mul a).div_const ϱ
  have h2 := ((h1.sin.const_mul (-a)).smul_const u).add ((h1.cos.const_mul a).smul_const e)
  refine h2.congr_deriv ?_
  rw [circ, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

theorem uniqueDiff_interval {I : Set ℝ} (hO : I.OrdConnected) (hne : I.Nontrivial) :
    UniqueDiffOn ℝ I := uniqueDiffOn_convex hO.convex (by
  obtain ⟨a, ha, b, hb, hab⟩ := hne.exists_lt
  exact ⟨(a + b) / 2, interior_mono (hO.out ha hb) (by
    rw [interior_Icc]; exact ⟨by linarith, by linarith⟩)⟩)

/-- A function on an interval with the derivative `0` is constant. -/
theorem const_of_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Set ℝ}
    (hI : I.OrdConnected) {g : ℝ → G} (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : g t = g s := by
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg (by simp) hs ht
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

omit [FiniteDimensional ℝ F] in
/-- The equation `z'' = -k² z` has with `z(s) = z'(s) = 0` only the solution `0`, because
`|z'|² + k² |z|²` is constant. -/
theorem ode_unique {I : Set ℝ} (hI : I.OrdConnected) {z z' : ℝ → F} {k : ℝ}
    (h1 : ∀ t ∈ I, HasDerivWithinAt z (z' t) I t)
    (h2 : ∀ t ∈ I, HasDerivWithinAt z' (-k ^ 2 • z t) I t) {s : ℝ} (hs : s ∈ I) (hz : z s = 0)
    (hz' : z' s = 0) : ∀ t ∈ I, z t = 0 := by
  have h3 : ∀ t ∈ I, HasDerivWithinAt (fun t => ⟪z' t, z' t⟫ + k ^ 2 * ⟪z t, z t⟫) 0 I t := by
    intro t ht
    have := ((h2 t ht).inner ℝ (h2 t ht)).add (((h1 t ht).inner ℝ (h1 t ht)).const_mul (k ^ 2))
    convert this using 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (z t)]
    ring
  have h4 : ∀ t ∈ I, z' t = 0 := fun t ht => by
    have := const_of_deriv hI h3 hs ht
    simp only [hz, hz', inner_zero_left, mul_zero, add_zero] at this
    have a := real_inner_self_nonneg (x := z' t)
    have b := mul_nonneg (sq_nonneg k) (real_inner_self_nonneg (x := z t))
    exact inner_self_eq_zero (𝕜 := ℝ).1 (by linarith)
  intro t ht
  exact (const_of_deriv hI (fun t ht => by simpa [h4 t ht] using h1 t ht) hs ht).trans hz

/-- There is a unit vector perpendicular to `u`. -/
theorem exists_perp (hF : 2 ≤ Module.finrank ℝ F) {u : F} (hu : u ≠ 0) :
    ∃ e : F, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 := by
  have h5 := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at h5
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_ne (0 : (ℝ ∙ u)ᗮ)
  have he' : (e : F) ≠ 0 := fun h => he (Subtype.ext h)
  refine ⟨‖(e : F)‖⁻¹ • (e : F), norm_smul_inv_norm (𝕜 := ℝ) he', ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 e.2, mul_zero]

section geodesics

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  {ι : M → F} {ϱ : ℝ} (h : IsSphere (E := E) ι ϱ) {c : ℝ → M} {I : Set ℝ}
include h

/-- Great circles with constant speed are geodesics. -/
theorem IsSphere.circ_geodesic (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I)
    {a : ℝ} {u e : F} (hce : ∀ t ∈ I, ι (c t) = circ ϱ a u e t) : Geodesic (E := E) c I := by
  refine (h.geodesic_iff hc hI).2 fun t ht => ?_
  have h1 : ∀ r ∈ I, derivWithin (fun r => ι (c r)) I r = _ := fun r hr =>
    (derivWithin_congr hce (hce r hr)).trans
      ((circ_deriv h.pos.ne' a u e r).hasDerivWithinAt.derivWithin (hI r hr))
  rw [derivWithin_congr h1 (h1 t ht),
    (circ_deriv₂ h.pos.ne' a u e t).hasDerivWithinAt.derivWithin (hI t ht), ← hce t ht, h.tan_smul,
    h.tan_self, smul_zero]

/-- There are no other geodesics: a geodesic is, with the time measured from any `s` in `I`, the
great circle with the same initial values. -/
theorem IsSphere.geodesic_circ (hg : Geodesic (E := E) c I) (hI : UniqueDiffOn ℝ I)
    (hI' : I.OrdConnected) (hF : 2 ≤ Module.finrank ℝ F) {s : ℝ} (hs : s ∈ I) :
    ∃ (a : ℝ) (u e : F), 0 ≤ a ∧ ‖u‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧
      ∀ t ∈ I, ι (c t) = circ ϱ a u e (t - s) := by
  have hc := hg.1
  have hϱ := h.pos.ne'
  set y : ℝ → F := fun r => ι (c r) with hy
  have hys : ContDiffOn ℝ ∞ y I := contMDiffOn_iff_contDiffOn.1
    (h.smooth.comp_contMDiffOn hc)
  have hys' : ContDiffOn ℝ ∞ (derivWithin y I) I := hys.derivWithin hI (by simp)
  have d1 : ∀ t ∈ I, HasDerivWithinAt y (derivWithin y I t) I t := fun t ht =>
    ((hys t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have d2 : ∀ t ∈ I, HasDerivWithinAt (derivWithin y I) (derivWithin (derivWithin y I) I t) I t :=
    fun t ht => ((hys' t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  -- `⟨c', c⟩ = 0`
  have h1 : ∀ t ∈ I, ⟪y t, derivWithin y I t⟫ = 0 := fun t ht => by
    rw [hy, chain h ((h.smooth _).mdifferentiableAt (by simp))
      ((hc t ht).mdifferentiableWithinAt (by simp)) (hI t ht)]
    exact h.perp _ _
  -- `c''` is normal
  have h2 : ∀ t ∈ I, derivWithin (derivWithin y I) I t =
      (⟪y t, derivWithin (derivWithin y I) I t⟫ / ϱ ^ 2) • y t := fun t ht => by
    have := (h.geodesic_iff hc hI).1 hg t ht
    have h3 := h.df_tan (c t) (derivWithin (derivWithin y I) I t)
    rw [this, map_zero] at h3
    exact sub_eq_zero.1 h3.symm
  -- so the speed is constant
  have h3 : ∀ t ∈ I, ⟪derivWithin y I t, derivWithin y I t⟫ =
      ⟪derivWithin y I s, derivWithin y I s⟫ := fun t ht => by
    refine const_of_deriv hI' (g := fun t => ⟪derivWithin y I t, derivWithin y I t⟫)
      (fun t ht => ?_) hs ht
    convert (d2 t ht).inner ℝ (d2 t ht) using 1
    rw [h2 t ht, real_inner_smul_left, real_inner_smul_right, real_inner_comm (y t), h1 t ht]
    simp
  -- and `⟨c'', c⟩ = -|c'|²`
  have h4 : ∀ t ∈ I, ⟪y t, derivWithin (derivWithin y I) I t⟫ =
      -⟪derivWithin y I s, derivWithin y I s⟫ := fun t ht => by
    have e1 := (d1 t ht).inner ℝ (d2 t ht)
    have e2 : HasDerivWithinAt (fun t => ⟪y t, derivWithin y I t⟫) 0 I t :=
      (hasDerivWithinAt_const t I (0 : ℝ)).congr h1 (h1 t ht)
    have e3 := (hI t ht).eq_deriv _ e1 e2
    rw [h3 t ht] at e3
    linarith
  set a := ‖derivWithin y I s‖ with ha
  -- the initial values
  obtain ⟨e, he1, he2, he3⟩ : ∃ e : F, ‖e‖ = 1 ∧ ⟪y s, e⟫ = 0 ∧ derivWithin y I s = a • e := by
    by_cases h0 : derivWithin y I s = 0
    · have hy0 : y s ≠ 0 := fun h0 => hϱ (by rw [← h.norm (c s)]; exact norm_eq_zero.2 h0)
      obtain ⟨e, he1, he2⟩ := exists_perp hF hy0
      exact ⟨e, he1, he2, by rw [ha, h0, norm_zero, zero_smul]⟩
    · refine ⟨a⁻¹ • derivWithin y I s, norm_smul_inv_norm (𝕜 := ℝ) h0, ?_, ?_⟩
      · rw [real_inner_smul_right, h1 s hs, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  refine ⟨a, ϱ⁻¹ • y s, e, norm_nonneg _, ?_, he1, ?_, fun t ht => ?_⟩
  · rw [norm_smul, h.norm, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_cancel₀ hϱ]
  · rw [real_inner_smul_left, he2, mul_zero]
  -- the difference solves the equation with the initial values `0`
  have g1 : ∀ t, HasDerivAt (fun t => circ ϱ a (ϱ⁻¹ • y s) e (t - s)) _ t := fun t =>
    (circ_deriv hϱ a (ϱ⁻¹ • y s) e (t - s)).comp_sub_const t s
  have g2 := fun t => (circ_deriv₂ hϱ a (ϱ⁻¹ • y s) e (t - s)).comp_sub_const t s
  refine sub_eq_zero.1 (ode_unique hI' (k := a / ϱ)
    (fun t ht => (d1 t ht).sub (g1 t).hasDerivWithinAt)
    (fun t ht => ?_) hs ?_ ?_ t ht)
  · convert (d2 t ht).sub (g2 t).hasDerivWithinAt using 1
    rw [h2 t ht, h4 t ht, real_inner_self_eq_norm_sq, Pi.sub_apply]
    module
  · simp [circ, smul_smul, mul_inv_cancel₀ hϱ]
  · simp [he3]

/-- The velocity of a curve on `S` that is a great circle in `F`. -/
theorem IsSphere.circ_vel {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) {a : ℝ} {u e : F}
    (hce : ∀ t, ι (c t) = circ ϱ a u e t) (t : ℝ) : df (E := E) ι (c t) (vel c univ t) =
      (-a * Real.sin (a * t / ϱ)) • u + (a * Real.cos (a * t / ϱ)) • e := by
  rw [← chain h ((h.smooth _).mdifferentiableAt (by simp))
    ((hc t).contMDiffWithinAt.mdifferentiableWithinAt (by simp)) uniqueDiffWithinAt_univ,
    funext hce, derivWithin_univ]
  exact (circ_deriv h.pos.ne' a u e t).deriv

/-! ### Opposite points -/

/-- The derivative of `⟨x, w⟩ / ϱ` in the direction `v` has at most the size
`|v| (1 - (⟨x, w⟩ / ϱ)²)^{1/2} / ϱ`, if `w` is a unit vector. -/
theorem IsSphere.height_bound (x : M) (v : TangentSpace 𝓘(ℝ, E) x) {w : F} (hw : ‖w‖ = 1) :
    ⟪df (E := E) ι x v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * (1 - (⟪ι x, w⟫ / ϱ) ^ 2) := by
  have h1 := real_inner_mul_inner_self_le (df (E := E) ι x v) (w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x)
  have h2 : ⟪df (E := E) ι x v, w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x⟫ = ⟪df (E := E) ι x v, w⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (ι x) (df (E := E) ι x v),
      h.perp, mul_zero, sub_zero]
  have h3 : ⟪w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x, w - (⟪ι x, w⟫ / ϱ ^ 2) • ι x⟫ =
      1 - (⟪ι x, w⟫ / ϱ) ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.sq,
      real_inner_self_eq_norm_sq w, hw, real_inner_comm (ι x) w]
    have := h.pos.ne'
    field_simp
    ring
  rw [h2, h3, ← h.metric, real_inner_self_eq_norm_sq] at h1
  rw [pow_two]
  exact h1

/-- A curve from `x` to `-x` has at least the length `πϱ`: for `l < 1` the function
`arcsin (l ⟨·, x⟩ / ϱ²)` grows along a curve of the length `L` by at most `L / ϱ`. -/
theorem IsSphere.dist_ge {p q : M} (hpq : ι q = -ι p) :
    ENNReal.ofReal (Real.pi * ϱ) ≤ riemannianEDist 𝓘(ℝ, E) p q := by
  have hϱ := h.pos
  set w : F := ϱ⁻¹ • ι p with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, h.norm, norm_inv, Real.norm_of_nonneg hϱ.le, inv_mul_cancel₀ hϱ.ne']
  have key : ∀ l : ℝ, 0 < l → l < 1 →
      ENNReal.ofReal (ϱ * (2 * Real.arcsin l)) ≤ riemannianEDist 𝓘(ℝ, E) p q := by
    intro l hl0 hl1
    let z : M → ℝ := fun x => ⟪ι x, (l / ϱ) • w⟫
    have hz : ∀ x, z x = l * (⟪ι x, w⟫ / ϱ) := fun x => by
      change ⟪ι x, (l / ϱ) • w⟫ = _
      rw [real_inner_smul_right]
      ring
    have hzs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ z :=
      (contDiff_id.inner ℝ contDiff_const).contMDiff.comp h.smooth
    have hf : ∀ x, (⟪ι x, w⟫ / ϱ) ^ 2 ≤ 1 := fun x => by
      have h1 := abs_real_inner_le_norm (ι x) w
      rw [h.norm, hw1, mul_one] at h1
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hϱ]
      exact (div_le_one hϱ).2 h1
    have hz1 : ∀ x, 0 < 1 - z x ^ 2 := fun x => by
      rw [hz, mul_pow]
      nlinarith [hf x, sq_nonneg (⟪ι x, w⟫ / ϱ), mul_pos hl0 (sub_pos.2 hl1)]
    have hz2 : ∀ x, z x ≠ -1 ∧ z x ≠ 1 := fun x =>
      ⟨fun h0 => (hz1 x).ne' (by rw [h0]; norm_num), fun h0 => (hz1 x).ne' (by rw [h0]; norm_num)⟩
    have hgs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => Real.arcsin (z x)) := fun x =>
      (Real.contDiffAt_arcsin (hz2 x).1 (hz2 x).2).contMDiffAt.comp x (hzs x)
    have hb : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
        ‖mvfderiv 𝓘(ℝ, E) (fun x => Real.arcsin (z x)) x v‖ ≤ ϱ⁻¹ * ‖v‖ := by
      intro x v
      obtain ⟨X, -, rfl⟩ := exists_smoothAt v
      have h1 : der X (fun x => Real.arcsin (z x)) x =
          1 / Real.sqrt (1 - z x ^ 2) * der X z x := by
        obtain ⟨e, he, u, hu, rfl⟩ := in_chart (E := E) x
        have h2 : DifferentiableAt ℝ (fun v => z (e.symm v)) u :=
          (chart_diff he hu (hzs (e.symm u))).differentiableAt (by simp)
        have h3 : HasFDerivAt (Real.arcsin ∘ fun v => z (e.symm v))
            ((1 / Real.sqrt (1 - z (e.symm u) ^ 2)) • fderiv ℝ (fun v => z (e.symm v)) u) u :=
          HasDerivAt.comp_hasFDerivAt u
            (Real.hasDerivAt_arcsin (hz2 (e.symm u)).1 (hz2 (e.symm u)).2) h2.hasFDerivAt
        have h4 : fderiv ℝ (fun v => Real.arcsin (z (e.symm v))) u = _ := h3.fderiv
        rw [der_eq he hu ((hgs _).mdifferentiableAt (by simp)),
          der_eq he hu ((hzs _).mdifferentiableAt (by simp)),
          h4]
        rfl
      have h2 : der X z x = l / ϱ * ⟪df (E := E) ι x (X x), w⟫ := by
        have h3 := der_inner (h.smooth x)
          (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (n := ∞) (c := (l / ϱ) • w)) X
        have h4 : dd X (fun _ => (l / ϱ) • w) x = 0 := by
          rw [dd, df, mvfderiv_const]
          rfl
        rw [h4, inner_zero_right, add_zero, real_inner_smul_right] at h3
        exact h3
      have h5 := h.height_bound x (X x) hw1
      change |der X (fun x => Real.arcsin (z x)) x| ≤ _
      rw [h1, abs_mul, abs_of_pos (by have := hz1 x; positivity), one_div, inv_mul_le_iff₀
        (Real.sqrt_pos.2 (hz1 x))]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (hz1 x).le, h2, mul_pow, mul_pow, div_pow, hz, inv_pow]
      have h6 : l ^ 2 * (‖X x‖ ^ 2 * (1 - (⟪ι x, w⟫ / ϱ) ^ 2)) ≤
          (1 - (l * (⟪ι x, w⟫ / ϱ)) ^ 2) * ‖X x‖ ^ 2 := by
        have : l ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖X x‖]
      have h7 := (mul_le_mul_of_nonneg_left h5 (sq_nonneg l)).trans h6
      have h8 := mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (sq_nonneg ϱ))
      calc _ = (ϱ ^ 2)⁻¹ * (l ^ 2 * ⟪df (E := E) ι x (X x), w⟫ ^ 2) := by ring
        _ ≤ _ := h8
        _ = _ := by ring
    have hC : (Real.toNNReal ϱ⁻¹) ≠ 0 := by simpa using hϱ
    have h1 := TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓘(ℝ, E))
      (hgs.of_le (n := ∞) (m := 1) (by simp)) hC (fun x v => ?_) p q
    · have hp : z p = l := by
        rw [hz, hw, real_inner_smul_right, h.sq]
        field_simp
      have hq : z q = -l := by
        rw [hz, hpq, inner_neg_left, hw, real_inner_smul_right, h.sq]
        field_simp
      have ha : 0 ≤ Real.arcsin l := Real.arcsin_nonneg.2 hl0.le
      rw [hp, hq, Real.arcsin_neg, edist_dist, Real.dist_eq, sub_neg_eq_add,
        abs_of_nonneg (by linarith)] at h1
      calc ENNReal.ofReal (ϱ * (2 * Real.arcsin l))
          = ENNReal.ofReal ϱ * ENNReal.ofReal (Real.arcsin l + Real.arcsin l) := by
            rw [← ENNReal.ofReal_mul hϱ.le, two_mul]
        _ ≤ ENNReal.ofReal ϱ * (ENNReal.ofReal ϱ⁻¹ * riemannianEDist 𝓘(ℝ, E) p q) := by gcongr; exact h1
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hϱ.le, mul_inv_cancel₀ hϱ.ne', ENNReal.ofReal_one,
              one_mul]
    · have := ENNReal.ofReal_le_ofReal (hb x v)
      rw [ENNReal.ofReal_mul (inv_pos.2 hϱ).le, ofReal_norm, ofReal_norm] at this
      exact this
  -- `l → 1`
  have hlim : Tendsto (fun l => ENNReal.ofReal (ϱ * (2 * Real.arcsin l))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (Real.pi * ϱ))) := by
    have h1 : Continuous fun l => ENNReal.ofReal (ϱ * (2 * Real.arcsin l)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul Real.continuous_arcsin))
    have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [Real.arcsin_one, show ϱ * (2 * (Real.pi / 2)) = Real.pi * ϱ by ring] at h2
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with l hl
  exact key l hl.1 hl.2

/-- Half a great circle has the length `πϱ`. -/
theorem IsSphere.dist_le {p q : M} (hinj : Function.Injective ι) (hpq : ι q = -ι p)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) {e : F} (he : ‖e‖ = 1) (hue : ⟪ι p, e⟫ = 0)
    (hce : ∀ t, ι (c t) = circ ϱ 1 (ϱ⁻¹ • ι p) e t) :
    riemannianEDist 𝓘(ℝ, E) p q ≤ ENNReal.ofReal (Real.pi * ϱ) := by
  have hϱ := h.pos
  have h0 : c 0 = p := hinj (by simp [hce, circ, smul_smul, mul_inv_cancel₀ hϱ.ne'])
  have h1 : c (Real.pi * ϱ) = q := hinj (by
    rw [hce, hpq, circ, one_mul, mul_div_cancel_right₀ _ hϱ.ne', Real.cos_pi, Real.sin_pi]
    simp [smul_smul, mul_inv_cancel₀ hϱ.ne'])
  have h2 : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t (1 : ℝ)‖ₑ = 1 := fun t => by
    have h3 := h.circ_vel hc hce t
    rw [vel, mfderivWithin_univ] at h3
    have h4 : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, h.metric, h3]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.sq,
        real_inner_self_eq_norm_sq e, he, hue, real_inner_comm (ι p) e]
      have := Real.sin_sq_add_cos_sq (1 * t / ϱ)
      field_simp
      field_simp at this
      linear_combination ϱ * this
    have h5 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
    rw [← ofReal_norm, h5, ENNReal.ofReal_one]
  refine (riemannianEDist_le_pathELength ((hc.of_le (by simp)).contMDiffOn) h0 h1
    (by positivity)).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine (MeasureTheory.lintegral_congr h2).trans ?_
  simp

end geodesics

/-! ### The sphere itself -/

section model

/-- The sphere `S = {x ∈ F : |x| = ϱ}` as a manifold: the point `x` of `S` is written as `ϱ y` with
`|y| = 1`, and `y` is a point of Mathlib's manifold of unit vectors. -/
def Sph (F : Type*) [NormedAddCommGroup F] (_ϱ : ℝ) : Type _ := Metric.sphere (0 : F) 1

/-- The inclusion of `S` in `F`. -/
def incl (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ϱ : ℝ) (x : Sph F ϱ) : F :=
  ϱ • (show Metric.sphere (0 : F) 1 from x : F)

variable {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] {ϱ : ℝ}

instance : TopologicalSpace (Sph F ϱ) := inferInstanceAs (TopologicalSpace (Metric.sphere (0 : F) 1))

instance : T2Space (Sph F ϱ) := inferInstanceAs (T2Space (Metric.sphere (0 : F) 1))

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Sph F ϱ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : F) 1))

instance : IsManifold (𝓡 n) ∞ (Sph F ϱ) :=
  inferInstanceAs (IsManifold (𝓡 n) ∞ (Metric.sphere (0 : F) 1))

theorem incl_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ (incl F ϱ) :=
  (contDiff_const_smul ϱ).contMDiff.comp (contMDiff_coe_sphere (E := F) (n := n) (m := ∞))

variable [hϱ : Fact (0 < ϱ)]

theorem incl_inj (x : Sph F ϱ) : Function.Injective (mvfderiv (𝓡 n) (incl F ϱ) x) := by
  have h1 : ∀ y : Metric.sphere (0 : F) 1,
      mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : F) 1 => ϱ • (q : F)) y =
        ϱ • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) y := fun y => by
    simp [mvfderiv_fun_smul mdifferentiableAt_const
      ((contMDiff_coe_sphere (E := F) (n := n) (m := ∞) y).mdifferentiableAt (by simp)),
      mvfderiv_const]
  have h2 : ∀ v, mvfderiv (𝓡 n) (incl F ϱ) x v =
      ϱ • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : F) 1 → F) x v := fun v =>
    congrArg (fun L => L v) (h1 x)
  intro v w hvw
  rw [h2, h2] at hvw
  exact injective_mvfderiv_subtypeVal_sphere (n := n) x (smul_right_injective F hϱ.out.ne' hvw)

/-- The inner product of `F` on each tangent space. -/
def sphMetric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Sph F ϱ => TangentSpace (𝓡 n) x) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (incl F ϱ) incl_smooth incl_inj

instance : RiemannianBundle (fun x : Sph F ϱ => TangentSpace (𝓡 n) x) :=
  ⟨(sphMetric (F := F) (n := n) (ϱ := ϱ)).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Sph F ϱ => TangentSpace (𝓡 n) x) :=
  ⟨⟨(sphMetric (F := F) (n := n) (ϱ := ϱ)).inner, sphMetric.contMDiff, fun _ _ _ => rfl⟩⟩

theorem isSphere : IsSphere (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) ϱ where
  pos := hϱ.out
  smooth := incl_smooth
  norm x := by
    have h1 : ‖(show Metric.sphere (0 : F) 1 from x : F)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (show Metric.sphere (0 : F) 1 from x).2
    rw [incl, norm_smul, h1, mul_one, Real.norm_of_nonneg hϱ.out.le]
  metric x v w := rfl
  dim := by rw [finrank_euclideanSpace_fin]; exact Fact.out

omit [FiniteDimensional ℝ F] in
theorem incl_injective : Function.Injective (incl F ϱ) := fun _ _ h =>
  Subtype.ext (smul_right_injective F hϱ.out.ne' h)

omit [FiniteDimensional ℝ F] in
theorem incl_surj {w : F} (hw : ‖w‖ = ϱ) : ∃ x, incl F ϱ x = w := by
  refine ⟨(⟨ϱ⁻¹ • w, ?_⟩ : Metric.sphere (0 : F) 1), ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, hw, norm_inv, Real.norm_of_nonneg hϱ.out.le,
      inv_mul_cancel₀ hϱ.out.ne']
  · change ϱ • ϱ⁻¹ • w = w
    rw [smul_smul, mul_inv_cancel₀ hϱ.out.ne', one_smul]

theorem incl_embedding : Topology.IsEmbedding (incl F ϱ) := by
  have : CompactSpace (Sph F ϱ) := inferInstanceAs (CompactSpace (Metric.sphere (0 : F) 1))
  have hc : Continuous (incl F ϱ) := continuous_const.smul continuous_subtypeVal
  exact (hc.isClosedEmbedding incl_injective).isEmbedding

omit [FiniteDimensional ℝ F] in
theorem circ_norm {a : ℝ} {u e : F} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫ = 0) (t : ℝ) :
    ‖circ ϱ a u e t‖ = ϱ := by
  refine (pow_left_inj₀ (norm_nonneg _) hϱ.out.le two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, circ]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq e, hu, he, hue, real_inner_comm u e]
  linear_combination ϱ ^ 2 * Real.sin_sq_add_cos_sq (a * t / ϱ)

/-- The great circles are smooth curves on `S`. -/
theorem exists_circ (a : ℝ) {u e : F} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫ = 0) :
    ∃ c : ℝ → Sph F ϱ, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c ∧ ∀ t, incl F ϱ (c t) = circ ϱ a u e t := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun t => ϱ⁻¹ • circ ϱ a u e t) := by
    refine contMDiff_iff_contDiff.2 ?_
    unfold circ
    fun_prop
  have h2 : ∀ t, ϱ⁻¹ • circ ϱ a u e t ∈ Metric.sphere (0 : F) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_smul, circ_norm hu he hue, norm_inv,
      Real.norm_of_nonneg hϱ.out.le, inv_mul_cancel₀ hϱ.out.ne']
  refine ⟨_, ContMDiff.codRestrict_sphere (n := n) h1 h2, fun t => ?_⟩
  change ϱ • ϱ⁻¹ • circ ϱ a u e t = _
  rw [smul_smul, mul_inv_cancel₀ hϱ.out.ne', one_smul]

/-- Great circles have all possible initial values. -/
theorem exists_geodesic (hn : 1 ≤ n) (p : Sph F ϱ) (v : TangentSpace (𝓡 n) p) :
    ∃ (c : ℝ → Sph F ϱ) (a : ℝ) (u e : F), 0 ≤ a ∧ ‖u‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧
      (∀ t, incl F ϱ (c t) = circ ϱ a u e t) ∧ Geodesic (E := EuclideanSpace ℝ (Fin n)) c univ ∧
      c 0 = p ∧ df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) (c 0) (vel c univ 0) =
        df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) p v := by
  have h := isSphere (F := F) (n := n) (ϱ := ϱ)
  have h0 := h.pos.ne'
  have hp : incl F ϱ p ≠ 0 := fun h1 => h0 (by rw [← h.norm p, h1, norm_zero])
  set w := df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) p v with hw
  have hF : 2 ≤ Module.finrank ℝ F := by
    rw [(Fact.out : Module.finrank ℝ F = n + 1)]; omega
  obtain ⟨e, he1, he2, he3⟩ : ∃ e : F, ‖e‖ = 1 ∧ ⟪incl F ϱ p, e⟫ = 0 ∧ w = ‖w‖ • e := by
    by_cases hw0 : w = 0
    · obtain ⟨e, he1, he2⟩ := exists_perp hF hp
      exact ⟨e, he1, he2, by rw [hw0, norm_zero, zero_smul]⟩
    · refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw0, ?_, ?_⟩
      · rw [real_inner_smul_right, hw, h.perp, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
  have hu : ‖ϱ⁻¹ • incl F ϱ p‖ = 1 := by
    rw [norm_smul, h.norm, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_cancel₀ h0]
  have hue : ⟪ϱ⁻¹ • incl F ϱ p, e⟫ = 0 := by rw [real_inner_smul_left, he2, mul_zero]
  obtain ⟨c, hc, hce⟩ := exists_circ (F := F) (n := n) (ϱ := ϱ) ‖w‖ hu he1 hue
  refine ⟨c, ‖w‖, _, e, norm_nonneg _, hu, he1, hue, hce,
    h.circ_geodesic hc.contMDiffOn uniqueDiffOn_univ fun t _ => hce t, ?_, ?_⟩
  · refine incl_injective ?_
    rw [hce]
    simp [circ, smul_smul, mul_inv_cancel₀ h0]
  · rw [h.circ_vel hc hce, he3]
    simp [norm_smul, he1]

/-- **geo.riemannian.eg-sphere**. Let `S = {x ∈ F : |x| = ϱ}` with `dim F = n + 1`, `n ≥ 1`, and let
`D` be the connection of Levi-Civita of `S`. *The connection*: `∇_X Y` is the tangential part of the
ordinary derivative `D_X Y`, and `D_X Y = ∇_X Y - (⟨X, Y⟩ / ϱ²) x`. *The geodesics*: the great circles
with constant speed are geodesics, they have all possible initial values, and there are no other
geodesics on any interval. *The curvature*: `R(X, Y)Z = (⟨Y, Z⟩ X - ⟨X, Z⟩ Y) / ϱ²`, each sectional
curvature is `1 / ϱ²`, and `Ric(v) = (n - 1) / ϱ² |v|²`. *Numbers*: opposite points have the distance
`πϱ`, and the values of the text. -/
theorem eg_sphere (hn : 1 ≤ n) {D : VF (EuclideanSpace ℝ (Fin n)) (Sph F ϱ) →
      VF (EuclideanSpace ℝ (Fin n)) (Sph F ϱ) → VF (EuclideanSpace ℝ (Fin n)) (Sph F ϱ)}
    (hD : IsLeviCivita D) :
    -- the sphere, its tangent spaces and its metric
    (Topology.IsEmbedding (incl F ϱ) ∧ range (incl F ϱ) = Metric.sphere (0 : F) ϱ ∧
      (∀ x : Sph F ϱ, range (df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) x) =
        {v : F | ⟪v, incl F ϱ x⟫ = 0}) ∧
      ∀ (x : Sph F ϱ) (v w : TangentSpace (𝓡 n) x), (inner ℝ v w : ℝ) =
        ⟪df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) x v,
          df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) x w⟫) ∧
    -- the connection
    (∀ X Y x, emb (incl F ϱ) (D X Y).1 x = dd X.1 (emb (incl F ϱ) Y.1) x -
        (⟪incl F ϱ x, dd X.1 (emb (incl F ϱ) Y.1) x⟫ / ϱ ^ 2) • incl F ϱ x ∧
      dd X.1 (emb (incl F ϱ) Y.1) x = emb (incl F ϱ) (D X Y).1 x -
        ((inner ℝ (X.1 x) (Y.1 x) : ℝ) / ϱ ^ 2) • incl F ϱ x) ∧
    -- the geodesics
    (∀ (a : ℝ) (u e : F), ‖u‖ = 1 → ‖e‖ = 1 → ⟪u, e⟫ = 0 → ∃ c : ℝ → Sph F ϱ,
      (∀ t, incl F ϱ (c t) = circ ϱ a u e t) ∧ Geodesic (E := EuclideanSpace ℝ (Fin n)) c univ) ∧
    (∀ (p : Sph F ϱ) (v : TangentSpace (𝓡 n) p), ∃ (c : ℝ → Sph F ϱ) (a : ℝ) (u e : F),
      0 ≤ a ∧ ‖u‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧
      (∀ t, incl F ϱ (c t) = circ ϱ a u e t) ∧ Geodesic (E := EuclideanSpace ℝ (Fin n)) c univ ∧
      c 0 = p ∧ df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) (c 0) (vel c univ 0) =
        df (E := EuclideanSpace ℝ (Fin n)) (incl F ϱ) p v) ∧
    (∀ (c : ℝ → Sph F ϱ) (I : Set ℝ), I.OrdConnected → I.Nontrivial →
      Geodesic (E := EuclideanSpace ℝ (Fin n)) c I → ∀ s ∈ I, ∃ (a : ℝ) (u e : F),
        0 ≤ a ∧ ‖u‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ ∀ t ∈ I, incl F ϱ (c t) = circ ϱ a u e (t - s)) ∧
    -- the curvature
    (∀ p (x y z : TangentSpace (𝓡 n) p), Rm hD p x y z =
      (1 / ϱ ^ 2) • ((inner ℝ y z : ℝ) • x - (inner ℝ x z : ℝ) • y)) ∧
    (∀ p (x y : TangentSpace (𝓡 n) p), LinearIndependent ℝ ![x, y] →
      sec (Rm hD p) x y = 1 / ϱ ^ 2) ∧
    (∀ p (v : TangentSpace (𝓡 n) p) {κ : Type} [Fintype κ]
      (b : OrthonormalBasis κ ℝ (TangentSpace (𝓡 n) p)),
      ∑ i, (inner ℝ (Rm hD p (b i) v v) (b i) : ℝ) = ((n : ℝ) - 1) / ϱ ^ 2 * ‖v‖ ^ 2) ∧
    -- numbers
    (∀ p q : Sph F ϱ, incl F ϱ q = -incl F ϱ p →
      riemannianEDist (𝓡 n) p q = ENNReal.ofReal (Real.pi * ϱ)) ∧
    (ϱ = 2 → 1 / ϱ ^ 2 = 1 / 4 ∧ Real.pi * ϱ = 2 * Real.pi ∧
      (n = 2 → ((n : ℝ) - 1) / ϱ ^ 2 = 1 / 4)) ∧
    (ϱ = 6371 → |1 / ϱ ^ 2 - 2.5e-8| < 0.05e-8) := by
  have h := isSphere (F := F) (n := n) (ϱ := ϱ)
  have hF : 2 ≤ Module.finrank ℝ F := by
    rw [(Fact.out : Module.finrank ℝ F = n + 1)]; omega
  refine ⟨⟨incl_embedding, ?_, fun x => ?_, h.metric⟩,
    fun X Y x => ⟨?_, h.gauss hD X Y x⟩, fun a u e hu he hue => ?_, exists_geodesic hn,
    fun c I hI hI' hg s hs => h.geodesic_circ hg (uniqueDiff_interval hI hI') hI hF hs,
    h.curv hD, fun p x y hl => h.sec hD p hl, fun p v κ _ b => ?_, fun p q hpq => ?_, ?_, ?_⟩
  · ext w
    rw [mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ h.norm x, incl_surj⟩
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact (real_inner_comm _ _).trans (h.perp x v)
    · exact fun hw => h.surj x ((real_inner_comm _ _).trans hw)
  · exact (congrArg _ (h.lc_eq hD X Y x)).trans (h.df_tan x _)
  · obtain ⟨c, hc, hce⟩ := exists_circ (F := F) (n := n) (ϱ := ϱ) a hu he hue
    exact ⟨c, hce, h.circ_geodesic hc.contMDiffOn uniqueDiffOn_univ fun t _ => hce t⟩
  · rw [h.ric hD, finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq]
  · refine le_antisymm ?_ (h.dist_ge hpq)
    have hp : incl F ϱ p ≠ 0 := fun h1 => h.pos.ne' (by rw [← h.norm p, h1, norm_zero])
    obtain ⟨e, he1, he2⟩ := exists_perp hF hp
    have hu : ‖ϱ⁻¹ • incl F ϱ p‖ = 1 := by
      rw [norm_smul, h.norm, norm_inv, Real.norm_of_nonneg h.pos.le, inv_mul_cancel₀ h.pos.ne']
    obtain ⟨c, hc, hce⟩ := exists_circ (F := F) (n := n) (ϱ := ϱ) 1 hu he1
      (by rw [real_inner_smul_left, he2, mul_zero])
    exact h.dist_le incl_injective hpq hc he1 he2 hce
  · rintro rfl
    refine ⟨by norm_num, by ring, ?_⟩
    rintro rfl
    norm_num
  · rintro rfl
    rw [abs_lt]
    constructor <;> norm_num

end model

end Arche.Lessons.Riemannian.Sphere
