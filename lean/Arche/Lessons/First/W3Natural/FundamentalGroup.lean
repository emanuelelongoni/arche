import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Tactic

/-!
The fundamental group as a functor on pointed spaces.

Mathlib multiplies in `FundamentalGroup X b` so that `p * q` runs first through `q`. In the prose
`[α][β] = [α · β]` runs first through `α`. So the group of the prose is the opposite of Mathlib's
group, and `Pi1` below is this opposite group; `cls_mul` checks the order.
-/

set_option autoImplicit false

open CategoryTheory

namespace Arche.Lessons.First.W3Natural.FundamentalGroup

universe u

section Loops

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `π₁(X, b)`, multiplied as in the prose. -/
abbrev Pi1 (X : Type u) [TopologicalSpace X] (b : X) : Type u := (_root_.FundamentalGroup X b)ᵐᵒᵖ

/-- The class `[α]` of a loop. -/
noncomputable def cls {b : X} (α : Path b b) : Pi1 X b :=
  MulOpposite.op (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))

theorem cls_surjective {b : X} : Function.Surjective (cls : Path b b → Pi1 X b) := by
  intro p
  obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective p.unop.toPath
  exact ⟨α, congrArg (fun q => MulOpposite.op (_root_.FundamentalGroup.fromPath q)) hα⟩

/-- Two loops have the same class exactly if they are homotopic with fixed ends. -/
theorem cls_eq_iff {b : X} (α β : Path b b) : cls α = cls β ↔ α.Homotopic β := by
  rw [← Path.Homotopic.Quotient.eq]
  exact ⟨fun h => congrArg (fun p : Pi1 X b => p.unop.toPath) h,
    fun h => congrArg (fun q => MulOpposite.op (_root_.FundamentalGroup.fromPath q)) h⟩

/-- `[α][β] = [α · β]`, first `α` and then `β`. -/
theorem cls_mul {b : X} (α β : Path b b) : cls α * cls β = cls (α.trans β) := rfl

/-- The loop `f ∘ α` at `c = f(b)`. -/
def image (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) (α : Path b b) : Path c c :=
  (α.map f.continuous).cast h.symm h.symm

theorem image_apply (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) (α : Path b b)
    (t : unitInterval) : image f h α t = f (α t) := rfl

/-- The homomorphism `f_*`. That it is well defined belongs to its definition. -/
noncomputable def star (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) : Pi1 X b →* Pi1 Y c :=
  MonoidHom.op (_root_.FundamentalGroup.mapOfEq f h)

/-- `f_*[α] = [f ∘ α]`. -/
theorem star_cls (f : C(X, Y)) {b : X} {c : Y} (h : f b = c) (α : Path b b) :
    star f h (cls α) = cls (image f h α) := by
  change MulOpposite.op (_root_.FundamentalGroup.mapOfEq f h _) = _
  rw [_root_.FundamentalGroup.mapOfEq_apply]
  rfl

end Loops

/-! ### Pointed spaces -/

/-- A pointed space `(X, b)`. -/
structure PointedSpace : Type (u + 1) where
  space : Type u
  [topology : TopologicalSpace space]
  base : space

attribute [instance] PointedSpace.topology

/-- An arrow `(X, b) → (Y, c)` is a continuous map with `f(b) = c`. -/
@[ext]
structure Arrow (P Q : PointedSpace.{u}) : Type u where
  map : C(P.space, Q.space)
  base : map P.base = Q.base

instance : Category.{u} PointedSpace.{u} where
  Hom := Arrow
  id P := ⟨ContinuousMap.id P.space, rfl⟩
  comp f g := ⟨g.map.comp f.map, (congrArg g.map f.base).trans g.base⟩

/-! ### Step 1: the two laws -/

/-- `(1_X)_*[α] = [1_X ∘ α] = [α]`. -/
theorem star_id (P : PointedSpace.{u}) :
    star (𝟙 P : Arrow P P).map (𝟙 P : Arrow P P).base = MonoidHom.id (Pi1 P.space P.base) := by
  ext x
  obtain ⟨α, rfl⟩ := cls_surjective x
  rw [star_cls]
  rfl

/-- `(g ∘ f)_*[α] = [g ∘ f ∘ α] = g_*[f ∘ α] = g_*(f_*[α])`. -/
theorem star_comp {P Q R : PointedSpace.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    star (f ≫ g : Arrow P R).map (f ≫ g : Arrow P R).base =
      (star (Arrow.map g) (Arrow.base g)).comp (star (Arrow.map f) (Arrow.base f)) := by
  ext x
  obtain ⟨α, rfl⟩ := cls_surjective x
  rw [MonoidHom.comp_apply, star_cls, star_cls, star_cls]
  rfl

/-- The functor `(X, b) ↦ π₁(X, b)`, `f ↦ f_*`. -/
noncomputable def pi1 : PointedSpace.{u} ⥤ GrpCat.{u} where
  obj P := GrpCat.of (Pi1 P.space P.base)
  map f := GrpCat.ofHom (star (Arrow.map f) (Arrow.base f))
  map_id P := congrArg GrpCat.ofHom (star_id P)
  map_comp f g := congrArg GrpCat.ofHom (star_comp f g)

/-! ### Steps 2 and 3 -/

attribute [local irreducible] star

/-- What is used of `cat.natural.preserves`: if `r ∘ s = 1`, then `F(r) ∘ F(s) = 1`, here for `pi1`
and read at an element. -/
theorem pi1_retraction {P Q : PointedSpace.{u}} (s : P ⟶ Q) (r : Q ⟶ P) (h : s ≫ r = 𝟙 P)
    (x : Pi1 P.space P.base) :
    star (Arrow.map r) (Arrow.base r) (star (Arrow.map s) (Arrow.base s) x) = x := by
  have e : pi1.map s ≫ pi1.map r = 𝟙 (pi1.obj P) := by
    rw [← pi1.map_comp, h, pi1.map_id]
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom e) x

section Consequences

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism as a continuous map. -/
def cmap (f : X ≃ₜ Y) : C(X, Y) := ⟨f, f.continuous⟩

/-- Step 2. A homeomorphism is an isomorphism `(X, b) → (Y, f(b))` of pointed spaces. -/
def pointedIso (f : X ≃ₜ Y) (b : X) : (⟨X, b⟩ : PointedSpace.{u}) ≅ ⟨Y, f b⟩ where
  hom := (⟨cmap f, rfl⟩ : Arrow ⟨X, b⟩ ⟨Y, f b⟩)
  inv := (⟨cmap f.symm, f.symm_apply_apply b⟩ : Arrow ⟨Y, f b⟩ ⟨X, b⟩)
  hom_inv_id := Arrow.ext (ContinuousMap.ext f.symm_apply_apply)
  inv_hom_id := Arrow.ext (ContinuousMap.ext f.apply_symm_apply)

/-- Step 2. `f_*` is an isomorphism of groups, and its inverse is `(f⁻¹)_*`. -/
noncomputable def homeoEquiv (f : X ≃ₜ Y) (b : X) : Pi1 X b ≃* Pi1 Y (f b) where
  toFun := star (cmap f) rfl
  invFun := star (cmap f.symm) (f.symm_apply_apply b)
  left_inv := pi1_retraction (pointedIso f b).hom (pointedIso f b).inv (pointedIso f b).hom_inv_id
  right_inv := pi1_retraction (pointedIso f b).inv (pointedIso f b).hom (pointedIso f b).inv_hom_id
  map_mul' := map_mul _

variable {A : Set X}

/-- The inclusion `i : A → X` of a subspace. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- Step 3. `r_* ∘ i_*` is the identity of `π₁(A, b)`, because `r ∘ i = 1_A` and `r(b) = b`. -/
theorem retract (r : C(X, A)) (hr : ∀ a : A, r a = a) (b : A) (x : Pi1 A b) :
    star r (hr b) (star (incl A) (rfl : incl A b = (b : X)) x) = x := by
  let i : (⟨A, b⟩ : PointedSpace.{u}) ⟶ ⟨X, (b : X)⟩ :=
    (⟨incl A, rfl⟩ : Arrow ⟨A, b⟩ ⟨X, (b : X)⟩)
  let ρ : (⟨X, (b : X)⟩ : PointedSpace.{u}) ⟶ ⟨A, b⟩ := (⟨r, hr b⟩ : Arrow ⟨X, (b : X)⟩ ⟨A, b⟩)
  have h : i ≫ ρ = 𝟙 _ := Arrow.ext (ContinuousMap.ext hr)
  exact pi1_retraction i ρ h x

end Consequences

/-- `cat.natural.fundamental-group.proof`, for the statement `cat.natural.fundamental-group`.

(a) There is a functor from pointed spaces to groups that sends `(X, b)` to `π₁(X, b)` and `f` to
`f_*`, where `f_*[α] = [f ∘ α]`. The two equations say that `pi1` is this functor.
(b) For a homeomorphism `f`, `f_*` is an isomorphism of groups for every `b`.
(c) For a retraction `r : X → A` of a subspace, `i_*` is injective and `r_*` is surjective. -/
theorem fundamental_group :
    ((∀ P : PointedSpace.{u}, pi1.obj P = GrpCat.of (Pi1 P.space P.base)) ∧
      (∀ (P Q : PointedSpace.{u}) (f : P ⟶ Q),
        pi1.map f = GrpCat.ofHom (star (Arrow.map f) (Arrow.base f))) ∧
      ∀ (P Q : PointedSpace.{u}) (f : Arrow P Q) (α : Path P.base P.base),
        star f.map f.base (cls α) = cls (image f.map f.base α)) ∧
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (b : X),
      ∃ e : Pi1 X b ≃* Pi1 Y (f b), ∀ x, e x = star (cmap f) rfl x) ∧
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (r : C(X, A)) (hr : ∀ a : A, r a = a) (b : A),
      Function.Injective (star (incl A) (rfl : incl A b = (b : X))) ∧
        Function.Surjective (star r (hr b)) := by
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ f α => star_cls f.map f.base α⟩, ?_, ?_⟩
  · intro X Y _ _ f b
    exact ⟨homeoEquiv f b, fun _ => rfl⟩
  · intro X _ A r hr b
    refine ⟨fun x y h => ?_, fun x => ⟨_, retract r hr b x⟩⟩
    -- If `i_*(x) = i_*(y)`, apply `r_*`.
    rw [← retract r hr b x, h, retract r hr b y]

end Arche.Lessons.First.W3Natural.FundamentalGroup
