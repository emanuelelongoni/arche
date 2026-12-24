import Arche.Lessons.Riemannian.Parallel
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# The curvature tensor

In `R(X, Y)Z` the derivatives of the factors cancel, so that it is a tensor. Its symmetries and its
meaning for fields along a surface follow.
-/

open Set Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Arche.Lessons.Riemannian.Curvature

set_option linter.unusedSectionVars false

open Connection Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-! ### Smooth fields and functions on `M` -/

instance : Sub (VF E M) := ⟨fun X Y => ⟨X.1 - Y.1, fun x => ContMDiffAt.sub_section (X.2 x) (Y.2 x)⟩⟩

instance : IsManifold 𝓘(ℝ, E) (∞ + 1) M := inferInstanceAs (IsManifold 𝓘(ℝ, E) ∞ M)

/-- The bracket of two smooth fields. -/
def brV (X Y : VF E M) : VF E M := ⟨br X.1 Y.1, fun x =>
  ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (X.2 x) (Y.2 x) (by simp)⟩

/-- `X f` is smooth. -/
theorem der_smooth (X : VF E M) (f : Fn E M) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (der X.1 f.1) := by
  intro x
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  have hx := mem_chart_source E x
  generalize chartAt E x = e at he hx
  have hu := e.map_source hx
  have hF : ContDiffAt ℝ ∞ (fun v => f.1 (e.symm v)) (e x) :=
    contMDiffAt_iff_contDiffAt.1 ((f.2 _).comp _ (symm_smoothAt he hu))
  have h1 := (hF.fderiv_right (m := ∞) (by simp)).clm_apply (comp_smooth he hu (X.2 _))
  refine ((contMDiffAt_iff_contDiffAt.2 h1).comp x (chart_smoothAt he hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  have := der_eq he (e.map_source hy) ((f.2 _).mdifferentiableAt (by simp)) X.1
  rwa [e.left_inv hy] at this

/-- `[X, Y] f = X(Y f) - Y(X f)`. -/
theorem der_br (X Y : VF E M) (f : Fn E M) (x : M) :
    der (br X.1 Y.1) f.1 x = der X.1 (der Y.1 f.1) x - der Y.1 (der X.1 f.1) x := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  have hx := mem_chart_source E x
  generalize chartAt E x = e at he hx
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have hfd : ∀ y, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f.1 y := fun y =>
    (f.2 y).mdifferentiableAt (by simp)
  let F : E → ℝ := fun v => f.1 (e.symm v)
  have hF : ContDiffAt ℝ ∞ F u :=
    contMDiffAt_iff_contDiffAt.1 ((f.2 _).comp u (symm_smoothAt he hu))
  have hF' := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  -- `X f` in the chart
  have key : ∀ X Y : VF E M, der X.1 (der Y.1 f.1) (e.symm u) =
      fderiv ℝ (fderiv ℝ F) u (comp e X.1 u) (comp e Y.1 u) +
        fderiv ℝ F u (fderiv ℝ (comp e Y.1) u (comp e X.1 u)) := by
    intro X Y
    have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (der Y.1 f.1) (e.symm u) :=
      (der_smooth Y f _).mdifferentiableAt (by simp)
    have hY := (comp_smooth he hu (Y.2 _)).differentiableAt (by simp)
    have hE : (fun v => der Y.1 f.1 (e.symm v)) =ᶠ[𝓝 u] fun v => fderiv ℝ F v (comp e Y.1 v) := by
      filter_upwards [e.open_target.mem_nhds hu] with v hv using der_eq he hv (hfd _) _
    rw [der_eq he hu hs, hE.fderiv_eq, (hF'.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv]
    simp [add_comm]
  have hsym := (hF.isSymmSndFDerivAt (by simp)).eq (comp e X.1 u) (comp e Y.1 u)
  rw [key X Y, key Y X, der_eq he hu (hfd _), comp_br he hu (X.2 _) (Y.2 _), map_sub, hsym]
  ring

/-- `X f` as a smooth function on `M`. -/
def derF (X : VF E M) (f : Fn E M) : Fn E M :=
  ⟨der X.1 f.1, der_smooth X f⟩

/-- A constant function. -/
def cst (r : ℝ) : Fn E M := ⟨fun _ => r, contMDiff_const⟩

theorem brV_swap (X Y : VF E M) : brV X Y = (cst (-1) : Fn E M) • brV Y X := Subtype.ext (funext fun x => by
  change br X.1 Y.1 x = (-1 : ℝ) • br Y.1 X.1 x
  rw [neg_one_smul]
  exact mlieBracket_swap_apply)

/-- `[f X, Y] = f [X, Y] - (Y f) X`. -/
theorem brV_smul (f : Fn E M) (X Y : VF E M) :
    brV (f • X) Y = f • brV X Y + ((cst (-1) : Fn E M) • derF Y f • X) := Subtype.ext (funext fun x => by
  change br (f.1 • X.1) Y.1 x = f.1 x • br X.1 Y.1 x + (-1 : ℝ) • (der Y.1 f.1 x • X.1 x)
  rw [br, mlieBracket_smul_left ((f.2 x).mdifferentiableAt (by simp))
    ((X.2 x).mdifferentiableAt (by simp)), add_comm, neg_one_smul, neg_smul]
  rfl)

variable [T2Space M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
def R (D : VF E M → VF E M → VF E M) (X Y Z : VF E M) : VF E M :=
  D X (D Y Z) - D Y (D X Z) - D (brV X Y) Z

theorem R_val (D : VF E M → VF E M → VF E M) (X Y Z : VF E M) (p : M) : (R D X Y Z).1 p =
    (D X (D Y Z)).1 p - (D Y (D X Z)).1 p - (D (brV X Y) Z).1 p := rfl

/-! ### Step 1: functions can be taken out -/

section step1

variable {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
include hD

theorem D_smul (f : Fn E M) (X Y : VF E M) (p : M) :
    (D (f • X) Y).1 p = f.1 p • (D X Y).1 p := by rw [hD.isConnection.smul_left]; rfl

theorem D_add_left (X X' Y : VF E M) (p : M) :
    (D (X + X') Y).1 p = (D X Y).1 p + (D X' Y).1 p := by rw [hD.isConnection.add_left]; rfl

theorem D_add_right (X Y Y' : VF E M) (p : M) :
    (D X (Y + Y')).1 p = (D X Y).1 p + (D X Y').1 p := by rw [hD.isConnection.add_right]; rfl

theorem R_antisymm (X Y Z : VF E M) (p : M) : (R D X Y Z).1 p = -(R D Y X Z).1 p := by
  rw [R_val, R_val, brV_swap, D_smul hD]
  change _ - _ - (-1 : ℝ) • _ = _
  module

theorem R_smul₁ (f : Fn E M) (X Y Z : VF E M) (p : M) :
    (R D (f • X) Y Z).1 p = f.1 p • (R D X Y Z).1 p := by
  have h2 : D (f • X) Z = f • D X Z := hD.isConnection.smul_left f X Z
  rw [R_val, R_val, brV_smul, D_smul hD, h2, hD.isConnection.leibniz, D_add_left hD, D_smul hD, D_smul hD,
    D_smul hD]
  change _ - _ - (_ + (-1 : ℝ) • (der Y.1 f.1 p • _)) = _
  module

theorem R_smul₂ (f : Fn E M) (X Y Z : VF E M) (p : M) :
    (R D X (f • Y) Z).1 p = f.1 p • (R D X Y Z).1 p := by
  rw [R_antisymm hD, R_smul₁ hD, R_antisymm hD X Y, smul_neg]

theorem R_smul₃ (f : Fn E M) (X Y Z : VF E M) (p : M) :
    (R D X Y (f • Z)).1 p = f.1 p • (R D X Y Z).1 p := by
  have h : ∀ Y : VF E M, D Y (f • Z) = derF Y f • Z + f • D Y Z := fun Y =>
    Subtype.ext (funext fun x => hD.isConnection.leibniz f Y Z x)
  -- `∇_X ∇_Y (f Z) = (X Y f) Z + (Y f) ∇_X Z + (X f) ∇_Y Z + f ∇_X ∇_Y Z`
  have h2 : ∀ X Y : VF E M, (D X (D Y (f • Z))).1 p = der X.1 (der Y.1 f.1) p • Z.1 p +
      der Y.1 f.1 p • (D X Z).1 p + (der X.1 f.1 p • (D Y Z).1 p + f.1 p • (D X (D Y Z)).1 p) := by
    intro X Y
    rw [h, D_add_right hD, hD.isConnection.leibniz, hD.isConnection.leibniz]
    rfl
  rw [R_val, R_val, h2, h2, hD.isConnection.leibniz]
  change _ - _ - (der (br X.1 Y.1) f.1 p • _ + _) = _
  rw [der_br]
  module

theorem R_add₁ (X X' Y Z : VF E M) (p : M) :
    (R D (X + X') Y Z).1 p = (R D X Y Z).1 p + (R D X' Y Z).1 p := by
  have h : brV (X + X') Y = brV X Y + brV X' Y := Subtype.ext (funext fun x =>
    mlieBracket_add_left ((X.2 x).mdifferentiableAt (by simp)) ((X'.2 x).mdifferentiableAt (by simp)))
  rw [R_val, R_val, R_val, h, D_add_left hD, D_add_left hD, hD.isConnection.add_left, D_add_right hD]
  abel

theorem R_add₂ (X Y Y' Z : VF E M) (p : M) :
    (R D X (Y + Y') Z).1 p = (R D X Y Z).1 p + (R D X Y' Z).1 p := by
  rw [R_antisymm hD, R_add₁ hD, R_antisymm hD X Y, R_antisymm hD X Y']
  abel

theorem R_add₃ (X Y Z Z' : VF E M) (p : M) :
    (R D X Y (Z + Z')).1 p = (R D X Y Z).1 p + (R D X Y Z').1 p := by
  have h : ∀ Y, D Y (Z + Z') = D Y Z + D Y Z' := fun Y => hD.isConnection.add_right Y Z Z'
  rw [R_val, R_val, R_val, h, h, D_add_right hD, D_add_right hD, D_add_right hD]
  abel

/-! ### Step 2: a tensor -/

/-- By the first step, in a chart `(R(X, Y)Z)(p) = X^i(p) Y^j(p) Z^k(p) (R(∂_i, ∂_j)∂_k)(p)`, and so
the value depends only on `X(p)`, `Y(p)` and `Z(p)`. -/
theorem R_congr {X X' Y Y' Z Z' : VF E M} {p : M} (hX : X.1 p = X'.1 p) (hY : Y.1 p = Y'.1 p)
    (hZ : Z.1 p = Z'.1 p) : (R D X Y Z).1 p = (R D X' Y' Z').1 p := by
  have h1 := local_left (A := fun X => R D X Y Z) (fun X X' => Subtype.ext (funext (R_add₁ hD X X' Y Z)))
    (fun f X => Subtype.ext (funext (R_smul₁ hD f X Y Z))) hX
  have h2 := local_left (A := fun Y => R D X' Y Z) (fun Y Y' => Subtype.ext (funext (R_add₂ hD X' Y Y' Z)))
    (fun f Y => Subtype.ext (funext (R_smul₂ hD f X' Y Z))) hY
  have h3 := local_left (A := fun Z => R D X' Y' Z) (fun Z Z' => Subtype.ext (funext (R_add₃ hD X' Y' Z Z')))
    (fun f Z => Subtype.ext (funext (R_smul₃ hD f X' Y' Z))) hZ
  exact h1.trans (h2.trans h3)

end step1

/-- A smooth field on `M` with a given value at `p`. -/
def ext {p : M} (v : TangentSpace 𝓘(ℝ, E) p) : VF E M := (exists_VF v).choose

theorem ext_val {p : M} (v : TangentSpace 𝓘(ℝ, E) p) : (ext v).1 p = v := (exists_VF v).choose_spec

/-- The vector `R(x, y)z`. -/
def Rm {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E) p :=
  LinearMap.mk₂ ℝ (fun x y =>
    { toFun := fun z => (R D (ext x) (ext y) (ext z)).1 p
      map_add' := fun z z' => by
        rw [← R_add₃ hD]
        exact R_congr hD rfl rfl (by
          change _ = (ext z).1 p + (ext z').1 p
          rw [ext_val, ext_val, ext_val])
      map_smul' := fun r z => by
        refine Eq.trans ?_ (R_smul₃ hD (cst r) (ext x) (ext y) (ext z) p)
        exact R_congr hD rfl rfl (by
          change _ = r • (ext z).1 p
          rw [ext_val, ext_val]) })
    (fun x x' y => LinearMap.ext fun z => by
      refine Eq.trans ?_ (R_add₁ hD (ext x) (ext x') (ext y) (ext z) p)
      exact R_congr hD (by
          change _ = (ext x).1 p + (ext x').1 p
          rw [ext_val, ext_val, ext_val]) rfl rfl)
    (fun r x y => LinearMap.ext fun z => by
      refine Eq.trans ?_ (R_smul₁ hD (cst r) (ext x) (ext y) (ext z) p)
      exact R_congr hD (by
          change _ = r • (ext x).1 p
          rw [ext_val, ext_val]) rfl rfl)
    (fun x y y' => LinearMap.ext fun z => by
      refine Eq.trans ?_ (R_add₂ hD (ext x) (ext y) (ext y') (ext z) p)
      exact R_congr hD rfl (by
          change _ = (ext y).1 p + (ext y').1 p
          rw [ext_val, ext_val, ext_val]) rfl)
    (fun r x y => LinearMap.ext fun z => by
      refine Eq.trans ?_ (R_smul₂ hD (cst r) (ext x) (ext y) (ext z) p)
      exact R_congr hD rfl (by
          change _ = r • (ext y).1 p
          rw [ext_val, ext_val]) rfl)

theorem Rm_apply {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D) (X Y Z : VF E M) (p : M) :
    Rm hD p (X.1 p) (Y.1 p) (Z.1 p) = (R D X Y Z).1 p :=
  R_congr hD (ext_val _) (ext_val _) (ext_val _)

/-! ### Step 3: the symmetries -/

/-- A field with constant components near `p`. -/
theorem exists_const {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ e.source) (a : E) :
    ∃ X : VF E M, X.1 =ᶠ[𝓝 p] field e fun _ => a := by
  obtain ⟨φ, h1, hφ⟩ := exists_bump (E := E) (e.open_source.mem_nhds hp)
  refine ⟨⟨φ.1 • field e fun _ => a, cut_smooth φ fun x hx => ?_⟩, ?_⟩
  · have := field_smooth he (e.map_source (hφ hx)) (V := fun _ => a) contDiffAt_const
    rwa [e.left_inv (hφ hx)] at this
  · filter_upwards [h1] with x hx
    change φ.1 x • (field e fun _ => a) x = _
    rw [hx, Pi.one_apply, one_smul]

theorem comp_const {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ e.source) {a : E} {X : Field E M}
    (hX : X =ᶠ[𝓝 p] field e fun _ => a) : comp e X =ᶠ[𝓝 (e p)] fun _ => a := by
  have hc := (e.continuousAt_symm (e.map_source hp))
  rw [ContinuousAt, e.left_inv hp] at hc
  filter_upwards [hc.eventually hX, e.open_target.mem_nhds (e.map_source hp)] with u h1 h2
  refine (symm_invertible he h2).injective ?_
  exact (vec_comp he h2 X).trans (h1.trans (field_symm he h2 _))

/-- The bracket of fields with constant components is `0`. -/
theorem br_const {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} (hp : p ∈ e.source) {a b : E}
    {X Y : VF E M} (hX : X.1 =ᶠ[𝓝 p] field e fun _ => a) (hY : Y.1 =ᶠ[𝓝 p] field e fun _ => b) :
    ∀ᶠ q in 𝓝 p, br X.1 Y.1 q = 0 := by
  filter_upwards [eventually_eventually_nhds.2 hX, eventually_eventually_nhds.2 hY,
    e.open_source.mem_nhds hp] with q h1 h2 hq
  have c1 := comp_const he hq h1
  have c2 := comp_const he hq h2
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = q := ⟨e q, e.map_source hq, e.left_inv hq⟩
  rw [e.right_inv hu] at c1 c2
  rw [← vec_comp he hu (br X.1 Y.1), comp_br he hu (X.2 _) (Y.2 _), c1.fderiv_eq, c2.fderiv_eq, fderiv_fun_const,
    fderiv_fun_const]
  simp

section step3

variable {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
include hD

/-- For fields with commuting directions the last term of `R(X, Y)Z` is `0`. -/
theorem R_comm {X Y : VF E M} (Z : VF E M) {p : M} (h : br X.1 Y.1 p = 0) :
    (R D X Y Z).1 p = (D X (D Y Z)).1 p - (D Y (D X Z)).1 p := by
  have h1 : (D (brV X Y) Z).1 p = (D ((cst 0 : Fn E M) • X) Z).1 p :=
    connection_local hD.isConnection (h.trans (zero_smul ℝ (X.1 p)).symm) (EventuallyEq.refl _ _)
  have h2 : (cst 0 : Fn E M).1 p = 0 := rfl
  rw [R_val, h1, D_smul hD, h2, zero_smul, sub_zero]

/-- As the brackets are `0`, `∇_X Y = ∇_Y X`. -/
theorem D_comm {X Y : VF E M} {p : M} (h : ∀ᶠ q in 𝓝 p, br X.1 Y.1 q = 0) :
    (D X Y).1 =ᶠ[𝓝 p] (D Y X).1 := by
  filter_upwards [h] with q hq
  exact sub_eq_zero.1 ((hD.torsion X Y q).trans hq)

variable (p : M) (x y z w : TangentSpace 𝓘(ℝ, E) p)

/-- Fields with constant components in a chart that extend given vectors. -/
theorem exists_ext : ∃ (a : TangentSpace 𝓘(ℝ, E) p → VF E M), (∀ v, (a v).1 p = v) ∧
    ∀ v w, ∀ᶠ q in 𝓝 p, br (a v).1 (a w).1 q = 0 := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p
  have hp := mem_chart_source E p
  generalize chartAt E p = e at he hp
  choose a ha using fun v : TangentSpace 𝓘(ℝ, E) p => exists_const he hp (dn e p v)
  refine ⟨a, fun v => ?_, fun v w => br_const he hp (ha v) (ha w)⟩
  rw [(ha v).self_of_nhds]
  exact up_dn he hp v

theorem Rm_antisymm : Rm hD p x y z = -Rm hD p y x z := R_antisymm hD _ _ _ _

/-- `⟨R(X, Y)Z, Z⟩ = 0`. -/
theorem Rm_self : (inner ℝ (Rm hD p x y z) z : ℝ) = 0 := by
  obtain ⟨a, ha, hbr⟩ := exists_ext hD p
  rw [← ha x, ← ha y, ← ha z, Rm_apply]
  generalize hZ : a z = Z
  have hb := hbr x y
  generalize a x = X at *
  generalize a y = Y at *
  let g : Fn E M := ⟨ip Z.1 Z.1, fun q => ip_smooth (Z.2 q) (Z.2 q)⟩
  -- `X Y |Z|² / 2 = ⟨∇_X ∇_Y Z, Z⟩ + ⟨∇_Y Z, ∇_X Z⟩`
  have key : ∀ X Y : VF E M, der X.1 (der Y.1 g.1) p =
      2 * (inner ℝ ((D X (D Y Z)).1 p) (Z.1 p) + inner ℝ ((D Y Z).1 p) ((D X Z).1 p)) := by
    intro X Y
    have h1 : der Y.1 g.1 = ip (D Y Z + D Y Z).1 Z.1 := funext fun q => by
      refine (hD.metric Y Z Z q).trans ?_
      change _ = (inner ℝ ((D Y Z).1 q + (D Y Z).1 q) (Z.1 q) : ℝ)
      rw [inner_add_left, real_inner_comm]
    rw [h1, hD.metric X (D Y Z + D Y Z) Z p, D_add_right hD]
    change _ + (inner ℝ ((D Y Z).1 p + (D Y Z).1 p) _ : ℝ) = _
    rw [inner_add_left, inner_add_left]
    ring
  -- as `[X, Y] = 0`, the left side does not change if `X` and `Y` are exchanged
  have h0 : der (br X.1 Y.1) g.1 p = 0 := by
    rw [der, hb.self_of_nhds]
    exact map_zero _
  rw [der_br, key, key] at h0
  rw [R_comm hD Z hb.self_of_nhds, inner_sub_left]
  rw [real_inner_comm ((D X Z).1 p) ((D Y Z).1 p)] at h0
  linarith

theorem Rm_skew : (inner ℝ (Rm hD p x y z) w : ℝ) = -inner ℝ (Rm hD p x y w) z := by
  have h := Rm_self hD p x y (z + w)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, Rm_self, Rm_self] at h
  linarith

theorem Rm_cyclic : Rm hD p x y z + Rm hD p y z x + Rm hD p z x y = 0 := by
  obtain ⟨a, ha, hbr⟩ := exists_ext hD p
  rw [← ha x, ← ha y, ← ha z, Rm_apply, Rm_apply, Rm_apply, R_comm hD _ (hbr x y).self_of_nhds,
    R_comm hD _ (hbr y z).self_of_nhds, R_comm hD _ (hbr z x).self_of_nhds]
  have h1 := connection_local hD.isConnection (X := a x) rfl (D_comm hD (hbr y z))
  have h2 := connection_local hD.isConnection (X := a y) rfl (D_comm hD (hbr z x))
  have h3 := connection_local hD.isConnection (X := a z) rfl (D_comm hD (hbr x y))
  rw [h1, h2, h3]
  abel

end step3

/-! ### Step 4: derivatives along a surface -/

/-- The components of `R(x, y)z` in a chart, for fields with constant components:
`∇_x ∇_y ∂_z - ∇_y ∇_x ∂_z`. -/
def Rc (e : OpenPartialHomeomorph M E) (u x y z : E) : E :=
  fderiv ℝ (christ e) u x y z + christ e u x (christ e u y z) -
    (fderiv ℝ (christ e) u y x z + christ e u y (christ e u x z))

set_option synthInstance.maxHeartbeats 200000 in
theorem Rm_chart {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M}
    (hp : p ∈ e.source) (x y z : TangentSpace 𝓘(ℝ, E) p) :
    Rm hD p x y z = up e p (Rc e (e p) (dn e p x) (dn e p y) (dn e p z)) := by
  obtain ⟨X, hX⟩ := exists_const he hp (dn e p x)
  obtain ⟨Y, hY⟩ := exists_const he hp (dn e p y)
  obtain ⟨Z, hZ⟩ := exists_const he hp (dn e p z)
  have val : ∀ {v : TangentSpace 𝓘(ℝ, E) p} {V : VF E M},
      V.1 =ᶠ[𝓝 p] (field e fun _ => dn e p v) → V.1 p = v := fun h =>
    h.self_of_nhds.trans (up_dn he hp _)
  have hu := e.map_source hp
  have hcd := (christ_smooth he hu).differentiableAt (by simp)
  -- `∇_{∂_i} ∇_{∂_j} ∂_k`
  have key : ∀ {a b : E} {X Y : VF E M}, X.1 =ᶠ[𝓝 p] (field e fun _ => a) →
      Y.1 =ᶠ[𝓝 p] (field e fun _ => b) → (D X (D Y Z)).1 p =
        up e p (fderiv ℝ (christ e) (e p) a b (dn e p z) +
          christ e (e p) a (christ e (e p) b (dn e p z))) := by
    intro a b X Y hX hY
    have c1 : comp e (D Y Z).1 =ᶠ[𝓝 (e p)] fun u => christ e u b (dn e p z) := by
      filter_upwards [eventually_eventually_nhds.2 (comp_const he hp hY),
        eventually_eventually_nhds.2 (comp_const he hp hZ), e.open_target.mem_nhds hu] with u h1 h2 h3
      have h4 : comp e (D Y Z).1 u = comp e (conn e Y.1 Z.1) u := by
        refine (symm_invertible he h3).injective ?_
        exact (vec_comp he h3 _).trans ((hD.eq_conn he (e.map_target h3) Y Z).trans
          (vec_comp he h3 (conn e Y.1 Z.1)).symm)
      have h2' : comp e Z.1 =ᶠ[𝓝 u] fun _ => dn e p z := h2
      rw [h4, conn, comp_field he h3, h2'.fderiv_eq, h1.self_of_nhds, h2.self_of_nhds,
        fderiv_fun_const]
      simp
    rw [hD.eq_conn he hp, conn_eq_nab he hp, nab, c1.fderiv_eq, c1.self_of_nhds,
      ← comp_chart he hp X.1, (comp_const he hp hX).self_of_nhds]
    have d := (hcd.hasFDerivAt.clm_apply (hasFDerivAt_const b (e p))).clm_apply
      (hasFDerivAt_const (dn e p z) (e p))
    rw [d.fderiv]
    simp
  rw [← val hX, ← val hY]
  conv_lhs => rw [← val hZ]
  rw [Rm_apply, R_comm hD Z (br_const he hp hX hY).self_of_nhds, key hX hY, key hY hX, ← map_sub,
    val hX, val hY, Rc]

/-- The derivative `V'` of a field along a curve, at the time `t`. -/
def along (c : ℝ → M) (I : Set ℝ) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) :
    TangentSpace 𝓘(ℝ, E) (c t) :=
  up (chartAt E (c t)) (c t) (cd c I (chartAt E (c t)) V t)

omit [T2Space M] in
/-- `along` is the derivative of `geo.riemannian.parallel`. -/
theorem along_eq_deriv {c : ℝ → M} {I : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I)
    (hI : UniqueDiffOn ℝ I) {D : FA (E := E) c I → FA (E := E) c I} (hD : IsDerivAlong c I D)
    (V : FA (E := E) c I) {t : ℝ} (ht : t ∈ I) : along c I V.1 t = (D V).1 t :=
  ((hD t ht).eq_cd (IsManifold.chart_mem_maximalAtlas _) hc hI ht (mem_chart_source E _) V).symm

omit [T2Space M] in
theorem along_eq_cd {c : ℝ → M} {I : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I)
    (hI : UniqueDiffOn ℝ I) {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} {t : ℝ} (ht : t ∈ I)
    (hV : ∀ᶠ r in 𝓝[I] t, Sm c I V r) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hx : c t ∈ e.source) :
    along c I V t = up e (c t) (cd c I e V t) := by
  obtain ⟨W, hW⟩ := exists_FA hc hV
  have he' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
  have := (rules_cd he' hc hI ht (mem_chart_source E _)).eq_cd he hc hI ht hx W
  rw [along, cd_congr ht hW, cd_congr ht hW]
  exact this

section plane

/-- The formula for `D_d W`, `d` a direction in the plane, for the components `W` of a field along
the surface with the coordinates `F`. -/
def Pd (e : OpenPartialHomeomorph M E) (F : ℝ × ℝ → E) (d : ℝ × ℝ) (W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ W p d + christ e (F p) (fderiv ℝ F p d) (W p)

/-- `ΔW = D_s D_t W - D_t D_s W`. -/
def Δ (e : OpenPartialHomeomorph M E) (F : ℝ × ℝ → E) (W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  Pd e F (1, 0) (Pd e F (0, 1) W) p - Pd e F (0, 1) (Pd e F (1, 0) W) p

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
  (hT : ∀ p ∈ O, F p ∈ e.target)
include he hO hF hT

theorem Pd_smooth (d : ℝ × ℝ) {W : ℝ × ℝ → E} (hW : ContDiffOn ℝ ∞ W O) :
    ContDiffOn ℝ ∞ (Pd e F d W) O := by
  intro p hp
  have h1 := hF.contDiffAt (hO.mem_nhds hp)
  have h2 := hW.contDiffAt (hO.mem_nhds hp)
  exact (((h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((((christ_smooth he (hT p hp)).comp p h1).clm_apply
      ((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).clm_apply h2)).contDiffWithinAt

theorem Pd_smul (d : ℝ × ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) {W : ℝ × ℝ → E}
    (hW : ContDiffOn ℝ ∞ W O) {p : ℝ × ℝ} (hp : p ∈ O) :
    Pd e F d (fun q => φ q • W q) p = fderiv ℝ φ p d • W p + φ p • Pd e F d W p := by
  have h1 := (hφ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have h2 := (hW.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  rw [Pd, Pd, (h1.hasFDerivAt.fun_smul h2.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  module

theorem Pd_add (d : ℝ × ℝ) {W W' : ℝ × ℝ → E} (hW : ContDiffOn ℝ ∞ W O)
    (hW' : ContDiffOn ℝ ∞ W' O) {p : ℝ × ℝ} (hp : p ∈ O) :
    Pd e F d (fun q => W q + W' q) p = Pd e F d W p + Pd e F d W' p := by
  have h1 := (hW.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have h2 := (hW'.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  rw [Pd, Pd, Pd, (h1.hasFDerivAt.fun_add h2.hasFDerivAt).fderiv]
  simp only [add_apply, map_add]
  abel

omit he hF hT in
theorem Pd_congr (d : ℝ × ℝ) {W W' : ℝ × ℝ → E} (h : ∀ q ∈ O, W q = W' q) {p : ℝ × ℝ} (hp : p ∈ O) :
    Pd e F d W p = Pd e F d W' p := by
  have : W =ᶠ[𝓝 p] W' := by filter_upwards [hO.mem_nhds hp] with q hq using h q hq
  rw [Pd, Pd, this.fderiv_eq, h p hp]

theorem Δ_add {W W' : ℝ × ℝ → E} (hW : ContDiffOn ℝ ∞ W O) (hW' : ContDiffOn ℝ ∞ W' O)
    {p : ℝ × ℝ} (hp : p ∈ O) : Δ e F (fun q => W q + W' q) p = Δ e F W p + Δ e F W' p := by
  have key : ∀ d d' : ℝ × ℝ, Pd e F d (Pd e F d' fun q => W q + W' q) p =
      Pd e F d (Pd e F d' W) p + Pd e F d (Pd e F d' W') p := fun d d' => by
    rw [Pd_congr hO d (fun q hq => Pd_add he hO hF hT d' hW hW' hq) hp,
      Pd_add he hO hF hT d (Pd_smooth he hO hF hT d' hW) (Pd_smooth he hO hF hT d' hW') hp]
  rw [Δ, key, key, Δ, Δ]
  abel

/-- As in the first step `Δ(φ V) = φ ΔV`, since `∂_s ∂_t φ = ∂_t ∂_s φ`. -/
theorem Δ_smul {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) {W : ℝ × ℝ → E} (hW : ContDiffOn ℝ ∞ W O)
    {p : ℝ × ℝ} (hp : p ∈ O) : Δ e F (fun q => φ q • W q) p = φ p • Δ e F W p := by
  have hφp := hφ.contDiffAt (hO.mem_nhds hp)
  have hφ' : ∀ d : ℝ × ℝ, ContDiffOn ℝ ∞ (fun q => fderiv ℝ φ q d) O := fun d q hq =>
    (((hφ.contDiffAt (hO.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hdd : ∀ d d' : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ φ q d') p d =
      fderiv ℝ (fderiv ℝ φ) p d d' := fun d d' => by
    have h := ((hφp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const d' p)
    rw [h.fderiv]
    simp
  have key : ∀ d d' : ℝ × ℝ, Pd e F d (Pd e F d' fun q => φ q • W q) p =
      fderiv ℝ (fderiv ℝ φ) p d d' • W p + fderiv ℝ φ p d' • Pd e F d W p +
        (fderiv ℝ φ p d • Pd e F d' W p + φ p • Pd e F d (Pd e F d' W) p) := fun d d' => by
    have hP := Pd_smooth he hO hF hT d' hW
    have h := Pd_add he hO hF hT d (W := fun q => fderiv ℝ φ q d' • W q)
      (W' := fun q => φ q • Pd e F d' W q) ((hφ' d').smul hW) (hφ.smul hP) hp
    rw [Pd_congr hO d (fun q hq => Pd_smul he hO hF hT d' hφ hW hq) hp, h,
      Pd_smul he hO hF hT d (hφ' d') hW hp, Pd_smul he hO hF hT d hφ hP hp, hdd]
  have hs := (hφp.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  rw [Δ, key, key, Δ, hs]
  module

/-- For the field `∂_k` at the points of the surface: `D_t ∂_k = ∂_t f^j ∇_{∂_j} ∂_k`, and
`D_s D_t ∂_k = ∂_s ∂_t f^j ∇_{∂_j} ∂_k + ∂_s f^i ∂_t f^j ∇_{∂_i} ∇_{∂_j} ∂_k`. -/
theorem Δ_const (z : E) {p : ℝ × ℝ} (hp : p ∈ O) :
    Δ e F (fun _ => z) p = Rc e (F p) (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, 1)) z := by
  have hFp := hF.contDiffAt (hO.mem_nhds hp)
  have hF1 := hFp.differentiableAt (by simp)
  have hF2 := (hFp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hc := (christ_smooth he (hT p hp)).differentiableAt (by simp)
  have h1 : ∀ d' : ℝ × ℝ, Pd e F d' (fun _ => z) = fun q => christ e (F q) (fderiv ℝ F q d') z :=
    fun d' => funext fun q => by rw [Pd, fderiv_fun_const]; simp
  have key : ∀ d d' : ℝ × ℝ, Pd e F d (Pd e F d' fun _ => z) p =
      christ e (F p) (fderiv ℝ (fderiv ℝ F) p d d') z +
        (fderiv ℝ (christ e) (F p) (fderiv ℝ F p d) (fderiv ℝ F p d') z +
          christ e (F p) (fderiv ℝ F p d) (christ e (F p) (fderiv ℝ F p d') z)) := fun d d' => by
    have h2 := ((hc.hasFDerivAt.comp p hF1.hasFDerivAt).clm_apply
      (hF2.hasFDerivAt.clm_apply (hasFDerivAt_const d' p))).clm_apply (hasFDerivAt_const z p)
    rw [h1, Pd]
    have h3 := congrArg (fun L => L d) h2.fderiv
    refine (congrArg (· + _) h3).trans ?_
    simp
    abel
  have hs := (hFp.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  rw [Δ, key, key, hs, Rc]
  abel

/-- So `ΔV = R(∂_s f, ∂_t f)V` in the chart. -/
theorem Δ_eq {W : ℝ × ℝ → E} (hW : ContDiffOn ℝ ∞ W O) {p : ℝ × ℝ} (hp : p ∈ O) :
    Δ e F W p = Rc e (F p) (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, 1)) (W p) := by
  classical
  let b := Module.finBasis ℝ E
  have hc : ∀ k, ContDiffOn ℝ ∞ (fun q => b.repr (W q) k) O := fun k =>
    (b.coord k).toContinuousLinearMap.contDiff.comp_contDiffOn hW
  have h1 : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      ContDiffOn ℝ ∞ (fun q => ∑ k ∈ s, b.repr (W q) k • b k) O ∧
      Δ e F (fun q => ∑ k ∈ s, b.repr (W q) k • b k) p =
        ∑ k ∈ s, b.repr (W p) k • Δ e F (fun _ => b k) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using contDiffOn_const, ?_⟩
      simp [Δ_const he hO hF hT 0 hp, Rc]
    | insert i s hi ih =>
      have h2 : ContDiffOn ℝ ∞ (fun q => b.repr (W q) i • b i) O := (hc i).smul contDiffOn_const
      simp only [Finset.sum_insert hi]
      exact ⟨h2.add ih.1, by
        rw [Δ_add he hO hF hT h2 ih.1 hp, ih.2, Δ_smul he hO hF hT (hc i) contDiffOn_const hp]⟩
  have h2 := (h1 Finset.univ).2
  have h3 : (fun q => ∑ k, b.repr (W q) k • b k) = W := funext fun q => b.sum_repr _
  rw [h3] at h2
  rw [h2]
  conv_rhs => rw [← b.sum_repr (W p)]
  simp only [Δ_const he hO hF hT _ hp]
  simp only [Rc, map_sum, map_smul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end plane

section surface

variable {f : ℝ → ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
  (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
include hU hf

/-- The part of the surface in the chart. -/
def dom (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ)) (e : OpenPartialHomeomorph M E) : Set (ℝ × ℝ) :=
  U ∩ (fun p : ℝ × ℝ => f p.1 p.2) ⁻¹' e.source

omit [T2Space M] in
theorem dom_open : IsOpen (dom f U e) := hf.continuousOn.isOpen_inter_preimage hU e.open_source

include he

omit [T2Space M] in
theorem F_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => e (f p.1 p.2)) (dom f U e) := fun _ hp =>
  (coord_surface hU hf he hp.1 hp.2).contDiffWithinAt

omit [T2Space M] in
/-- The components of a smooth field along the surface are smooth. -/
theorem V_smooth {V : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : ℝ × ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) (f p.1 p.2) (V p.1 p.2)) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => dn e (f p.1 p.2) (V p.1 p.2)) (dom f U e) := by
  intro p hp
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e)
      (⟨f p.1 p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    ContMDiffAt.contMDiffAt_tangentMap (n := ∞) (chart_smoothAt he hp.2) (by simp)
  have h2 := h1.comp_contMDiffWithinAt p (hV p hp.1)
  have h3 := ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)) _).comp_contMDiffWithinAt
    p h2
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h3).mono inter_subset_left

variable {A : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t)} {W : ℝ × ℝ → E}
  (hW : ContDiffOn ℝ ∞ W (dom f U e)) (hA : ∀ p ∈ dom f U e, dn e (f p.1 p.2) (A p.1 p.2) = W p)
include hW hA

omit [T2Space M] in
/-- `D_s` of a field with the components `W`. -/
theorem along_s {s t : ℝ} (hp : (s, t) ∈ dom f U e) :
    Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => A s t) s ∧
    along (fun s => f s t) {s | (s, t) ∈ U} (fun s => A s t) s =
      up e (f s t) (Pd e (fun p : ℝ × ℝ => e (f p.1 p.2)) (1, 0) W (s, t)) := by
  have hO := dom_open hU hf (e := e)
  have ho := open_s hU hf t
  have hc := smooth_s hU hf t
  have hsub : ∀ s, (s, t) ∈ dom f U e → ∀ᶠ r in 𝓝 s, (r, t) ∈ dom f U e := fun s hs =>
    (hO.preimage (by fun_prop : Continuous fun r : ℝ => (r, t))).mem_nhds hs
  have hcp : ∀ s, (s, t) ∈ dom f U e →
      cp (fun s => f s t) e (fun s => A s t) =ᶠ[𝓝[{s | (s, t) ∈ U}] s] fun s => W (s, t) :=
    fun s hs => nhdsWithin_le_nhds ((hsub s hs).mono fun r hr => hA (r, t) hr)
  have hSm : ∀ s, (s, t) ∈ dom f U e → Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => A s t) s := by
    intro s hs
    have h1 : ContDiffAt ℝ ∞ (fun s => W (s, t)) s :=
      (hW.contDiffAt (hO.mem_nhds hs)).comp s (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => (s, t)) s)
    exact (sm_iff he hc hs.1 hs.2).2 (h1.contDiffWithinAt.congr_of_eventuallyEq (hcp s hs)
      ((hcp s hs).self_of_nhdsWithin hs.1))
  refine ⟨hSm s hp, ?_⟩
  rw [along_eq_cd hc ho.uniqueDiffOn hp.1 (nhdsWithin_le_nhds ((hsub s hp).mono hSm)) he hp.2]
  have hg : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hu : UniqueDiffWithinAt ℝ {s | (s, t) ∈ U} s := ho.uniqueDiffOn s hp.1
  have d0 : HasDerivWithinAt (fun s => W (s, t)) (fderiv ℝ W (s, t) (1, 0)) {s | (s, t) ∈ U} s :=
    (((hW.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s hg).hasDerivWithinAt
  have d1 : HasDerivWithinAt (cp (fun s => f s t) e (fun s => A s t)) (fderiv ℝ W (s, t) (1, 0))
      {s | (s, t) ∈ U} s := d0.congr_of_eventuallyEq (hcp s hp) ((hcp s hp).self_of_nhdsWithin hp.1)
  have d2 : HasDerivWithinAt (fun s => e (f s t))
      (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0)) {s | (s, t) ∈ U} s :=
    HasDerivAt.hasDerivWithinAt (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => e (f p.1 p.2)) s
      ((coord_surface hU hf he hp.1 hp.2).differentiableAt (by simp)).hasFDerivAt hg)
  have e1 := d1.derivWithin hu
  have e2 : derivWithin (fun s => e (f s t)) {s | (s, t) ∈ U} s = _ := d2.derivWithin hu
  have e3 : cd (fun s => f s t) {s | (s, t) ∈ U} e (fun s => A s t) s =
      derivWithin (cp (fun s => f s t) e (fun s => A s t)) {s | (s, t) ∈ U} s +
      christ e (e (f s t)) (derivWithin (fun s => e (f s t)) {s | (s, t) ∈ U} s)
        (dn e (f s t) (A s t)) := rfl
  exact congrArg (up e (f s t)) (by rw [e3, e1, e2, hA (s, t) hp]; rfl)

omit [T2Space M] in
/-- `D_t` of a field with the components `W`. -/
theorem along_t {s t : ℝ} (hp : (s, t) ∈ dom f U e) :
    Sm (f s) {t | (s, t) ∈ U} (fun t => A s t) t ∧
    along (f s) {t | (s, t) ∈ U} (fun t => A s t) t =
      up e (f s t) (Pd e (fun p : ℝ × ℝ => e (f p.1 p.2)) (0, 1) W (s, t)) := by
  have hO := dom_open hU hf (e := e)
  have ho := open_t hU hf s
  have hc := smooth_t hU hf s
  have hsub : ∀ t, (s, t) ∈ dom f U e → ∀ᶠ r in 𝓝 t, (s, r) ∈ dom f U e := fun t hs =>
    (hO.preimage (by fun_prop : Continuous fun r : ℝ => (s, r))).mem_nhds hs
  have hcp : ∀ t, (s, t) ∈ dom f U e →
      cp (f s) e (fun t => A s t) =ᶠ[𝓝[{t | (s, t) ∈ U}] t] fun t => W (s, t) :=
    fun t hs => nhdsWithin_le_nhds ((hsub t hs).mono fun r hr => hA (s, r) hr)
  have hSm : ∀ t, (s, t) ∈ dom f U e → Sm (f s) {t | (s, t) ∈ U} (fun t => A s t) t := by
    intro t hs
    have h1 : ContDiffAt ℝ ∞ (fun t => W (s, t)) t :=
      (hW.contDiffAt (hO.mem_nhds hs)).comp t (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => (s, t)) t)
    exact (sm_iff he hc hs.1 hs.2).2 (h1.contDiffWithinAt.congr_of_eventuallyEq (hcp t hs)
      ((hcp t hs).self_of_nhdsWithin hs.1))
  refine ⟨hSm t hp, ?_⟩
  rw [along_eq_cd hc ho.uniqueDiffOn hp.1 (nhdsWithin_le_nhds ((hsub t hp).mono hSm)) he hp.2]
  have hg : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hu : UniqueDiffWithinAt ℝ {t | (s, t) ∈ U} t := ho.uniqueDiffOn t hp.1
  have d0 : HasDerivWithinAt (fun t => W (s, t)) (fderiv ℝ W (s, t) (0, 1)) {t | (s, t) ∈ U} t :=
    (((hW.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t hg).hasDerivWithinAt
  have d1 : HasDerivWithinAt (cp (f s) e (fun t => A s t)) (fderiv ℝ W (s, t) (0, 1))
      {t | (s, t) ∈ U} t := d0.congr_of_eventuallyEq (hcp t hp) ((hcp t hp).self_of_nhdsWithin hp.1)
  have d2 : HasDerivWithinAt (fun t => e (f s t))
      (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1)) {t | (s, t) ∈ U} t :=
    HasDerivAt.hasDerivWithinAt (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => e (f p.1 p.2)) t
      ((coord_surface hU hf he hp.1 hp.2).differentiableAt (by simp)).hasFDerivAt hg)
  have e1 := d1.derivWithin hu
  have e2 : derivWithin (fun t => e (f s t)) {t | (s, t) ∈ U} t = _ := d2.derivWithin hu
  have e3 : cd (f s) {t | (s, t) ∈ U} e (fun t => A s t) t =
      derivWithin (cp (f s) e (fun t => A s t)) {t | (s, t) ∈ U} t +
      christ e (e (f s t)) (derivWithin (fun t => e (f s t)) {t | (s, t) ∈ U} t)
        (dn e (f s t) (A s t)) := rfl
  exact congrArg (up e (f s t)) (by rw [e3, e1, e2, hA (s, t) hp]; rfl)

end surface

/-- `D_t V` and `D_s V` for a field along a surface. -/
def Dt (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ)) (V : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t)) (s t : ℝ) :
    TangentSpace 𝓘(ℝ, E) (f s t) := along (f s) {t | (s, t) ∈ U} (V s) t

@[inherit_doc Dt]
def Ds (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ)) (V : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t)) (s t : ℝ) :
    TangentSpace 𝓘(ℝ, E) (f s t) := along (fun s => f s t) {s | (s, t) ∈ U} (fun s => V s t) s

/-- Part (c). The derivatives `D_s V` and `D_t V` are again smooth along the curves in question. -/
theorem surface_formula {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D)
    {f : ℝ → ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    {V : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : ℝ × ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) (f p.1 p.2) (V p.1 p.2)) U)
    {s t : ℝ} (hp : (s, t) ∈ U) :
    Sm (f s) {t | (s, t) ∈ U} (V s) t ∧
    Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => V s t) s ∧
    Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => Dt f U V s t) s ∧
    Sm (f s) {t | (s, t) ∈ U} (fun t => Ds f U V s t) t ∧
    Ds f U (Dt f U V) s t - Dt f U (Ds f U V) s t =
      Rm hD (f s t) (ds f U s t) (dt f U s t) (V s t) := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (f s t)
  have hx := mem_chart_source E (f s t)
  generalize chartAt E (f s t) = e at he hx
  have hpd : (s, t) ∈ dom f U e := ⟨hp, hx⟩
  have hO := dom_open hU hf (e := e)
  have hF := F_smooth hU hf he
  have hT : ∀ p ∈ dom f U e, e (f p.1 p.2) ∈ e.target := fun p hp => e.map_source hp.2
  have hW := V_smooth hU hf he hV
  have h1 := Pd_smooth he hO hF hT (0, 1) hW
  have h2 := Pd_smooth he hO hF hT (1, 0) hW
  have k1 := along_s hU hf he (A := Dt f U V) h1 (fun p hp => by
    rw [Dt]
    exact (congrArg _ (along_t hU hf he (A := V) hW (fun _ _ => rfl) (s := p.1) (t := p.2) hp).2).trans
      (dn_up he hp.2 _)) hpd
  have k2 := along_t hU hf he (A := Ds f U V) h2 (fun p hp => by
    rw [Ds]
    exact (congrArg _ (along_s hU hf he (A := V) hW (fun _ _ => rfl) (s := p.1) (t := p.2) hp).2).trans
      (dn_up he hp.2 _)) hpd
  refine ⟨(along_t hU hf he (A := V) hW (fun _ _ => rfl) hpd).1,
    (along_s hU hf he (A := V) hW (fun _ _ => rfl) hpd).1, k1.1, k2.1, ?_⟩
  have k3 := Δ_eq he hO hF hT hW hpd
  rw [Rm_chart hD he hx, dn_ds hU hf he hp hx, dn_dt hU hf he hp hx]
  refine Eq.trans ?_ (congrArg (up e (f s t)) k3)
  rw [Δ, map_sub]
  exact congrArg₂ (· - ·) k1.2 k2.2

/-! ### Derived quantities -/

/-- `sec(x, y) = R(x, y, y, x) / (|x|² |y|² - ⟨x, y⟩²)`. -/
def sec {p : M} (T : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) (x y : TangentSpace 𝓘(ℝ, E) p) : ℝ :=
  inner ℝ (T x y y) x / (inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2)

/-- By (b) the sectional curvature depends only on the plane. -/
theorem sec_plane {p : M} {T : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p}
    (h1 : ∀ x y z, T x y z = -T y x z)
    (h2 : ∀ x y z w, (inner ℝ (T x y z) w : ℝ) = -inner ℝ (T x y w) z)
    {x y x' y' : TangentSpace 𝓘(ℝ, E) p} (hl : LinearIndependent ℝ ![x', y'])
    (hs : Submodule.span ℝ {x, y} = Submodule.span ℝ {x', y'}) : sec T x y = sec T x' y' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1
    (hs ▸ Submodule.subset_span (by simp) : x' ∈ Submodule.span ℝ {x, y})
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1
    (hs ▸ Submodule.subset_span (by simp) : y' ∈ Submodule.span ℝ {x, y})
  have hδ : a * d - b * c ≠ 0 := by
    intro h
    have e1 := LinearIndependent.pair_iff.1 hl d (-b) (by
      have : d • (a • x + b • y) + -b • (c • x + d • y) = (a * d - b * c) • x := by module
      rw [this, h, zero_smul])
    have e2 := LinearIndependent.pair_iff.1 hl (-c) a (by
      have : -c • (a • x + b • y) + a • (c • x + d • y) = (a * d - b * c) • y := by module
      rw [this, h, zero_smul])
    have e3 := LinearIndependent.pair_iff.1 hl 1 0 (by
      rw [e2.2, neg_eq_zero.1 e1.2]
      simp)
    exact one_ne_zero e3.1
  have s0 : ∀ x z, T x x z = 0 := fun x z => by
    have h : (2 : ℝ) • T x x z = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (h1 x x z)
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have s1 := s0 x
  have s2 := s0 y
  have s3 : (inner ℝ (T x y x) x : ℝ) = 0 := by linarith [h2 x y x x]
  have s4 : (inner ℝ (T x y y) y : ℝ) = 0 := by linarith [h2 x y y y]
  have num : (inner ℝ (T (a • x + b • y) (c • x + d • y) (c • x + d • y)) (a • x + b • y) : ℝ) =
      (a * d - b * c) ^ 2 * inner ℝ (T x y y) x := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, s1, s2, h1 y x,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
      s3, s4, inner_zero_left, smul_zero, h2 x y x y, smul_neg]
    ring
  have den : (inner ℝ (a • x + b • y) (a • x + b • y) * inner ℝ (c • x + d • y) (c • x + d • y) -
      inner ℝ (a • x + b • y) (c • x + d • y) ^ 2 : ℝ) =
      (a * d - b * c) ^ 2 * (inner ℝ x x * inner ℝ y y - inner ℝ x y ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y]
    ring
  rw [sec, sec, num, den, mul_div_mul_left _ _ (pow_ne_zero 2 hδ)]

/-- The linear map `x ↦ R(x, v)v`. -/
def ricMap {p : M} (T : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) (v : TangentSpace 𝓘(ℝ, E) p) :
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p :=
  (LinearMap.applyₗ v).comp (T.flip v)

theorem ricMap_apply {p : M} (T : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) (v x : TangentSpace 𝓘(ℝ, E) p) :
    ricMap T v x = T x v v := rfl

/-- `Σ R(e_i, v, v, e_i)` is the trace of `x ↦ R(x, v)v`. -/
theorem ric_trace {p : M} (T : TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) (v : TangentSpace 𝓘(ℝ, E) p)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)) :
    ∑ i, (inner ℝ (T (b i) v v) (b i) : ℝ) = LinearMap.trace ℝ _ (ricMap T v) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

/-- **geo.riemannian.curvature.proof**. Let `D` be the Levi-Civita connection. (a) There are
trilinear maps `R(x, y)z` on the tangent spaces that give the values of
`∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` for all smooth fields. (b) They have the three symmetries.
(c) For a smooth field `V` along a smooth surface `f`, `D_s D_t V - D_t D_s V = R(∂_s f, ∂_t f)V`;
the fields to be differentiated are smooth. Derived quantities: the sectional curvature depends only
on the plane, and the sum that defines the Ricci curvature is a trace. -/
theorem curvature {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D) :
    ∃ T : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p,
      (∀ (X Y Z : VF E M) p, T p (X.1 p) (Y.1 p) (Z.1 p) =
        (D X (D Y Z)).1 p - (D Y (D X Z)).1 p - (D (brV X Y) Z).1 p) ∧
      (∀ p x y z w, (inner ℝ (T p x y z) w : ℝ) = -inner ℝ (T p y x z) w ∧
        (inner ℝ (T p x y z) w : ℝ) = -inner ℝ (T p x y w) z ∧
        T p x y z + T p y z x + T p z x y = 0) ∧
      (∀ (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ)), IsOpen U →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => f p.1 p.2) U →
        ∀ V : ∀ s t, TangentSpace 𝓘(ℝ, E) (f s t),
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : ℝ × ℝ =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) (f p.1 p.2) (V p.1 p.2)) U →
        ∀ s t, (s, t) ∈ U →
        Sm (f s) {t | (s, t) ∈ U} (V s) t ∧
        Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => V s t) s ∧
        Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => Dt f U V s t) s ∧
        Sm (f s) {t | (s, t) ∈ U} (fun t => Ds f U V s t) t ∧
        Ds f U (Dt f U V) s t - Dt f U (Ds f U V) s t =
          T (f s t) (ds f U s t) (dt f U s t) (V s t)) ∧
      (∀ p (x y x' y' : TangentSpace 𝓘(ℝ, E) p), LinearIndependent ℝ ![x, y] →
        LinearIndependent ℝ ![x', y'] → Submodule.span ℝ {x, y} = Submodule.span ℝ {x', y'} →
        sec (T p) x y = sec (T p) x' y') ∧
      ∀ p (v : TangentSpace 𝓘(ℝ, E) p) {ι : Type} [Fintype ι]
        (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) p)),
        ∑ i, (inner ℝ (T p (b i) v v) (b i) : ℝ) = LinearMap.trace ℝ _ (ricMap (T p) v) := by
  refine ⟨Rm hD, fun X Y Z p => Rm_apply hD X Y Z p, fun p x y z w => ⟨?_, Rm_skew hD p x y z w,
    Rm_cyclic hD p x y z⟩, fun f U hU hf V hV s t hp => surface_formula hD hU hf hV hp,
    fun p x y x' y' _ hl hs => sec_plane (Rm_antisymm hD p) (Rm_skew hD p) hl hs,
    fun p v ι _ b => ric_trace _ v b⟩
  rw [Rm_antisymm, inner_neg_left]

end Arche.Lessons.Riemannian.Curvature
