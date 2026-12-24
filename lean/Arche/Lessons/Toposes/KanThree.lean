import Arche.Lessons.Toposes.KanAdjoint
import Arche.Lessons.Modules.TensorHom
import Arche.Lessons.SimplicialSets.Realisation

/-!
Induced and coinduced representations and the realisation of simplicial sets as extensions along a
functor. `Lan` and `Ran` are those of cat.adjunction.kan-adjoint, with their colimits and limits. The
tensor product over `k[H]` is the one of mod.tensor.product, and the realisation is the quotient of
cat.simplicial.realisation. Mathlib's induced and coinduced representations and its realisation are not
used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.KanThree

open CategoryTheory CategoryTheory.Limits Opposite KanAdjoint

noncomputable section

universe u

/-! ### Representations as functors -/

section Reps

variable {k : Type u} [Field k] {G : Type u} [Group G] (H : Subgroup G)

/-- A group as a category with one object. The composite `f ≫ g` is the product `g f`. -/
def One (_ : Type u) : Type u := PUnit

instance (G : Type u) [Group G] : SmallCategory (One G) where
  Hom _ _ := G
  id _ := 1
  comp f g := g * f
  id_comp := mul_one
  comp_id := one_mul
  assoc _ _ _ := (mul_assoc _ _ _).symm

/-- The object `*`. -/
abbrev pt (G : Type u) : One G := PUnit.unit

/-- The inclusion `K` of `H` as a functor. -/
def incl : One H ⥤ One G where
  obj _ := pt G
  map h := (show H from h).1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A representation as a functor. -/
def rep {W : Type u} [AddCommGroup W] [Module k W] (ρ : Representation k G W) : One G ⥤ ModuleCat.{u} k where
  obj _ := ModuleCat.of k W
  map g := ModuleCat.ofHom (ρ g)
  map_id _ := by
    change ModuleCat.ofHom (ρ 1) = _
    rw [map_one]; rfl
  map_comp g h := by
    change ModuleCat.ofHom (ρ (h * g)) = _
    rw [map_mul]; rfl

/-- The action of `g` on the space of a functor. -/
def act (V : One G ⥤ ModuleCat.{u} k) (g : G) : V.obj (pt G) →ₗ[k] V.obj (pt G) :=
  (V.map (X := pt G) (Y := pt G) g).hom

theorem act_mul (V : One G ⥤ ModuleCat.{u} k) (g h : G) (v : V.obj (pt G)) :
    act V (g * h) v = act V g (act V h v) :=
  congrArg (fun f => ModuleCat.Hom.hom f v) (V.map_comp (X := pt G) (Y := pt G) (Z := pt G) h g)

theorem act_one (V : One G ⥤ ModuleCat.{u} k) (v : V.obj (pt G)) : act V 1 v = v :=
  congrArg (fun f => ModuleCat.Hom.hom f v) (V.map_id (pt G))

/-- The representation on the space of a functor. -/
def actRep (V : One G ⥤ ModuleCat.{u} k) : Representation k G (V.obj (pt G)) where
  toFun := act V
  map_one' := LinearMap.ext (act_one V)
  map_mul' g h := LinearMap.ext (act_mul V g h)

/-- Every functor is a representation. -/
theorem every (V : One G ⥤ ModuleCat.{u} k) : V = rep (actRep V) := rfl

/-- An equivariant linear isomorphism is an isomorphism of functors. -/
def isoOf {V V' : One G ⥤ ModuleCat.{u} k} (e : V.obj (pt G) ≃ₗ[k] V'.obj (pt G))
    (h : ∀ g v, e (act V g v) = act V' g (e v)) : V ≅ V' :=
  NatIso.ofComponents (fun _ => e.toModuleIso) fun g => ModuleCat.hom_ext (LinearMap.ext fun v => h g v)

/-! ### The arrows `K(*) → *` -/

/-- The elements `g` of `G` are the objects, there is an arrow `g → g'` if and only if `gH = g'H`, and
then there is only one. -/
theorem arrows (g g' : G) :
    (∀ h : H, (∃ m : CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
      CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g', m.left = h) ↔ g' * h = g) ∧
    (Nonempty (CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
      CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g') ↔ (g : G ⧸ H) = g') ∧
    Subsingleton (CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
      CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g') := by
  have law (m : CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
      CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g') : g' * (show H from m.left) = g :=
    CostructuredArrow.w m
  have make (h : H) (e : g' * h = g) : ∃ m : CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
      CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g', m.left = h :=
    ⟨CostructuredArrow.homMk (show pt H ⟶ pt H from h) e, rfl⟩
  refine ⟨fun h => ⟨fun ⟨m, hm⟩ => hm ▸ law m, make h⟩, ⟨fun ⟨m⟩ => ?_, fun e => ?_⟩, ⟨fun m m' => ?_⟩⟩
  · rw [← law m]
    exact QuotientGroup.mk_mul_of_mem g' (show H from m.left).2
  · obtain ⟨m, _⟩ := make ⟨g'⁻¹ * g, QuotientGroup.eq.mp e.symm⟩ (mul_inv_cancel_left g' g)
    exact ⟨m⟩
  · refine CostructuredArrow.hom_ext _ _ (Subtype.ext ?_)
    exact mul_left_cancel ((law m).trans (law m').symm)

/-! ### Induction -/

variable {H} {W : Type u} [AddCommGroup W] [Module k W] (ρ : Representation k H W)

/-- `Lan_K W`. -/
abbrev Ind : One G ⥤ ModuleCat.{u} k := (Lan (incl H)).obj (rep ρ)

/-- The arrow of the colimit that belongs to `g`. Its image is `gW`. -/
def leg (g : G) : W →ₗ[k] (Ind ρ).obj (pt G) :=
  (act (Ind ρ) g) ∘ₗ (((lanAdj (incl H)).unit.app (rep ρ)).app (pt H)).hom

theorem act_leg (x g : G) (w : W) : act (Ind ρ) x (leg ρ g w) = leg ρ (x * g) w := (act_mul _ _ _ _).symm

theorem leg_mul (g : G) (h : H) (w : W) : leg ρ (g * h) w = leg ρ g (ρ h w) := by
  have nat := congrArg (fun f => ModuleCat.Hom.hom f w)
    (((lanAdj (incl H)).unit.app (rep ρ)).naturality (X := pt H) (Y := pt H) h)
  exact (act_mul _ _ _ _).trans (congrArg (act (Ind ρ) g) nat.symm)

/-- The property of the colimit. -/
theorem desc {U : Type u} [AddCommGroup U] [Module k U] (φ : G → W →ₗ[k] U)
    (hφ : ∀ g (h : H) w, φ (g * h) w = φ g (ρ h w)) :
    ∃ f : (Ind ρ).obj (pt G) →ₗ[k] U, ∀ g w, f (leg ρ g w) = φ g w := by
  have col := lanValue (incl H) (rep ρ) (pt G)
  let c : Cocone (CostructuredArrow.proj (incl H) (pt G) ⋙ rep ρ) :=
    { pt := ModuleCat.of k U
      ι :=
        { app j := ModuleCat.ofHom (φ j.hom)
          naturality i j m := by
            refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
            have e : (show G from j.hom) * (show H from m.left) = i.hom := CostructuredArrow.w m
            change φ j.hom (ρ m.left w) = φ i.hom w
            rw [← e]
            exact (hφ _ _ _).symm } }
  exact ⟨(col.desc c).hom, fun g w => congrArg (fun f => ModuleCat.Hom.hom f w)
    (col.fac c (CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g))⟩

theorem ind_ext {U : Type u} [AddCommGroup U] [Module k U] {f f' : (Ind ρ).obj (pt G) →ₗ[k] U}
    (h : ∀ g w, f (leg ρ g w) = f' (leg ρ g w)) : f = f' := by
  have col := lanValue (incl H) (rep ρ) (pt G)
  have : ModuleCat.ofHom f = ModuleCat.ofHom f' := col.hom_ext fun j =>
    ModuleCat.hom_ext (LinearMap.ext fun w => h j.hom w)
  exact congrArg ModuleCat.Hom.hom this

/-- The colimit takes one copy of `W` for each coset, with a chosen element `σ(c)` of each coset `c`. -/
def copies (σ : G ⧸ H → G) (hσ : ∀ c, (σ c : G ⧸ H) = c) :
    {e : ((G ⧸ H) →₀ W) ≃ₗ[k] (Ind ρ).obj (pt G) // ∀ c w, e (Finsupp.single c w) = leg ρ (σ c) w} := by
  let Φ : ((G ⧸ H) →₀ W) →ₗ[k] (Ind ρ).obj (pt G) := Finsupp.lsum k fun c => leg ρ (σ c)
  have hΦ (c w) : Φ (Finsupp.single c w) = leg ρ (σ c) w := by simp [Φ]
  have part (g : G) : (σ (g : G ⧸ H))⁻¹ * g ∈ H := QuotientGroup.eq.mp (hσ g)
  let φ (g : G) : W →ₗ[k] ((G ⧸ H) →₀ W) := Finsupp.lsingle (g : G ⧸ H) ∘ₗ ρ ⟨_, part g⟩
  have hφ (g : G) (h : H) (w : W) : φ (g * h) w = φ g (ρ h w) := by
    have e : ((g * h : G) : G ⧸ H) = g := QuotientGroup.mk_mul_of_mem g h.2
    have e' : (⟨_, part (g * h)⟩ : H) = ⟨_, part g⟩ * h := Subtype.ext (by
      change (σ ((g * h : G) : G ⧸ H))⁻¹ * (g * h) = (σ (g : G ⧸ H))⁻¹ * g * h
      rw [e, mul_assoc])
    change Finsupp.single ((g * h : G) : G ⧸ H) (ρ _ w) = Finsupp.single (g : G ⧸ H) (ρ _ (ρ h w))
    rw [e', map_mul, e]
    rfl
  let Ψ := (desc ρ φ hφ).choose
  have hΨ : ∀ g w, Ψ (leg ρ g w) = φ g w := (desc ρ φ hφ).choose_spec
  have one : Φ ∘ₗ Ψ = LinearMap.id := ind_ext ρ fun g w => by
    change Φ (Ψ (leg ρ g w)) = leg ρ g w
    rw [hΨ]
    change Φ (Finsupp.single _ _) = _
    rw [hΦ, ← leg_mul]
    change leg ρ (σ (g : G ⧸ H) * ((σ (g : G ⧸ H))⁻¹ * g)) w = _
    rw [mul_inv_cancel_left]
  have two : Ψ ∘ₗ Φ = LinearMap.id := Finsupp.lhom_ext fun c w => by
    change Ψ (Φ (Finsupp.single c w)) = Finsupp.single c w
    rw [hΦ, hΨ]
    change Finsupp.single ((σ c : G) : G ⧸ H) (ρ _ w) = _
    have e : (⟨_, part (σ c)⟩ : H) = 1 := Subtype.ext (by
      change (σ ((σ c : G) : G ⧸ H))⁻¹ * σ c = 1
      rw [hσ, inv_mul_cancel])
    rw [e, map_one, hσ]
    rfl
  exact ⟨LinearEquiv.ofLinearMap Φ Ψ one two, hΦ⟩

/-! The tensor product `k[G] ⊗_{k[H]} W`. -/

section Tensor

open Modules.TensorHom MulOpposite

/-- `k[H] → k[G]`. -/
abbrev inside (k : Type u) [Field k] (H : Subgroup G) : MonoidAlgebra k H →+* MonoidAlgebra k G :=
  MonoidAlgebra.mapDomainRingHom k H.subtype

/-- `k[G]` as a right module over `k[H]`. -/
abbrev rightModule (k : Type u) [Field k] (H : Subgroup G) : Module (MonoidAlgebra k H)ᵐᵒᵖ (MonoidAlgebra k G) :=
  Module.compHom _ (inside k H).op

attribute [local instance] rightModule

/-- `k[G] ⊗_{k[H]} W`, the group of mod.tensor.product. -/
abbrev Ten := Tensor (MonoidAlgebra k H) (MonoidAlgebra k G) ρ.asModule

theorem act_right (a : MonoidAlgebra k G) (h : H) (c : k) :
    MulOpposite.op (MonoidAlgebra.single h c) • a = a * MonoidAlgebra.single (h : G) c := by
  change a * inside k H (MonoidAlgebra.single h c) = _
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- `g ⊗ w`, for `g ∈ k[G]`. -/
def ten (a : MonoidAlgebra k G) (w : W) : Ten ρ :=
  Modules.TensorHom.pure (MonoidAlgebra k H) a (ρ.asModuleEquiv.symm w)

theorem ten_add (a b : MonoidAlgebra k G) (w : W) : ten ρ (a + b) w = ten ρ a w + ten ρ b w :=
  (pure_rules _).1 _ _ _

theorem ten_add' (a : MonoidAlgebra k G) (w w' : W) : ten ρ a (w + w') = ten ρ a w + ten ρ a w' :=
  (pure_rules _).2.1 _ _ _

theorem ten_move (a : MonoidAlgebra k G) (h : H) (c : k) (w : W) :
    ten ρ (a * MonoidAlgebra.single (h : G) c) w = ten ρ a (c • ρ h w) := by
  have e := (pure_rules (MonoidAlgebra k H)).2.2 a (MonoidAlgebra.single h c) (ρ.asModuleEquiv.symm w)
  rw [act_right, Representation.single_smul] at e
  exact e

/-- Multiplication by `b` on the left. -/
def lmul (b : MonoidAlgebra k G) : Ten ρ →+ Ten ρ :=
  descend
    { toFun := fun a w => Modules.TensorHom.pure (MonoidAlgebra k H) (b * a) w
      left := fun a a' w => by rw [mul_add, (pure_rules _).1]
      right := fun a w w' => (pure_rules _).2.1 _ _ _
      balance := fun a r w => by
        rw [← (pure_rules _).2.2]
        exact congrArg (fun z => Modules.TensorHom.pure (MonoidAlgebra k H) z w)
          (mul_assoc b a (inside k H r)).symm }

theorem lmul_ten (a b : MonoidAlgebra k G) (w : W) : lmul ρ b (ten ρ a w) = ten ρ (b * a) w :=
  descend_pure _ _ _

theorem ten_ext {A : Type u} [AddCommGroup A] {f f' : Ten ρ →+ A}
    (h : ∀ a w, f (ten ρ a w) = f' (ten ρ a w)) : f = f' :=
  hom_ext fun a w => h a (ρ.asModuleEquiv w)

/-- The left module `k[G] ⊗_{k[H]} W` over `k[G]`. -/
instance : Module (MonoidAlgebra k G) (Ten ρ) where
  smul b t := lmul ρ b t
  one_smul t := DFunLike.congr_fun (f := lmul ρ 1) (g := AddMonoidHom.id _)
    (ten_ext ρ fun a w => by rw [lmul_ten, one_mul]; rfl) t
  mul_smul b c t := DFunLike.congr_fun (f := lmul ρ (b * c)) (g := (lmul ρ b).comp (lmul ρ c))
    (ten_ext ρ fun a w => by
      rw [lmul_ten, AddMonoidHom.comp_apply, lmul_ten, lmul_ten, mul_assoc]) t
  smul_zero b := map_zero (lmul ρ b)
  smul_add b := map_add (lmul ρ b)
  add_smul b c t := DFunLike.congr_fun (f := lmul ρ (b + c)) (g := lmul ρ b + lmul ρ c)
    (ten_ext ρ fun a w => by
      rw [lmul_ten, AddMonoidHom.add_apply, lmul_ten, lmul_ten, add_mul, ten_add]) t
  zero_smul t := DFunLike.congr_fun (f := lmul ρ 0) (g := 0)
    (ten_ext ρ fun a w => by
      have e : ten ρ (0 : MonoidAlgebra k G) w = 0 := by
        have := ten_add ρ 0 0 w
        rwa [add_zero, left_eq_add] at this
      rw [lmul_ten, zero_mul, e]; rfl) t

theorem smul_ten (a b : MonoidAlgebra k G) (w : W) : b • ten ρ a w = ten ρ (b * a) w := lmul_ten ρ a b w

/-- `k` acts through `k → k[G]`. -/
instance : Module k (Ten ρ) := Module.compHom _ (algebraMap k (MonoidAlgebra k G))

theorem scalar (c : k) (t : Ten ρ) : c • t = (MonoidAlgebra.single (1 : G) c : MonoidAlgebra k G) • t := rfl

/-- `Lan_K W ≅ k[G] ⊗_{k[H]} W`, where the copy `gW` goes to `g ⊗ W`. -/
def tensor : {e : (Ind ρ).obj (pt G) ≃ₗ[k] Ten ρ //
    (∀ g w, e (leg ρ g w) = ten ρ (MonoidAlgebra.single g 1) w) ∧
    ∀ x v, e (act (Ind ρ) x v) = (MonoidAlgebra.single x 1 : MonoidAlgebra k G) • e v} := by
  let φ (g : G) : W →ₗ[k] Ten ρ :=
    { toFun := ten ρ (MonoidAlgebra.single g 1)
      map_add' := ten_add' ρ _
      map_smul' := fun c w => by
        have e := ten_move ρ (MonoidAlgebra.single g 1) 1 c w
        rw [map_one] at e
        rw [RingHom.id_apply, scalar, smul_ten]
        refine Eq.trans e.symm (congrArg (fun a => ten ρ a w) ?_)
        simp [MonoidAlgebra.single_mul_single] }
  have hφ (g : G) (h : H) (w : W) : φ (g * h) w = φ g (ρ h w) := by
    have e := ten_move ρ (MonoidAlgebra.single g 1) h 1 w
    rw [one_smul, MonoidAlgebra.single_mul_single, one_mul] at e
    exact e
  let Φ := (desc ρ φ hφ).choose
  have hΦ : ∀ g w, Φ (leg ρ g w) = φ g w := (desc ρ φ hφ).choose_spec
  let A : MonoidAlgebra k G →ₐ[k] Module.End k ((Ind ρ).obj (pt G)) := (actRep (Ind ρ)).asAlgebraHom
  have hA (g : G) (c : k) (v) : A (MonoidAlgebra.single g c) v = c • act (Ind ρ) g v := by
    change (actRep (Ind ρ)).asAlgebraHom _ v = _
    rw [Representation.asAlgebraHom_single]
    rfl
  have bal (r : MonoidAlgebra k H) (w : ρ.asModule) :
      A (inside k H r) (leg ρ 1 (ρ.asModuleEquiv w)) = leg ρ 1 (ρ.asModuleEquiv (r • w)) := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul, map_add, map_add]
    | single h c =>
      rw [Representation.single_smul, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, hA]
      refine Eq.trans ?_ (map_smul (leg ρ 1) c (ρ h (ρ.asModuleEquiv w))).symm
      rw [← leg_mul, act_leg, mul_one, one_mul]
      rfl
  let Ψ : Ten ρ →+ (Ind ρ).obj (pt G) := descend
    { toFun := fun a w => A a (leg ρ 1 (ρ.asModuleEquiv w))
      left := fun a b w => by rw [map_add]; rfl
      right := fun a w w' => by rw [map_add, map_add, map_add]
      balance := fun a r w => by
        change A (a * inside k H r) _ = _
        rw [map_mul, ← bal]
        rfl }
  have hΨ (a w) : Ψ (ten ρ a w) = A a (leg ρ 1 w) := descend_pure _ _ _
  have legs (g : G) (w : W) : Ψ (Φ (leg ρ g w)) = leg ρ g w := by
    rw [hΦ]
    refine (hΨ _ _).trans ?_
    rw [hA, one_smul, act_leg, mul_one]
  have hsm (c : k) (g : G) (w : W) : c • ten ρ (MonoidAlgebra.single g 1) w = ten ρ (MonoidAlgebra.single g c) w := by
    rw [scalar, smul_ten, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have two (t : Ten ρ) : Φ (Ψ t) = t := by
    refine DFunLike.congr_fun (f := Φ.toAddMonoidHom.comp Ψ) (g := AddMonoidHom.id _)
      (ten_ext ρ fun a w => ?_) t
    change Φ (Ψ (ten ρ a w)) = ten ρ a w
    rw [hΨ]
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      have := ten_add ρ 0 0 w
      rw [add_zero, left_eq_add] at this
      rw [this, map_zero, LinearMap.zero_apply, map_zero]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, ten_add]
    | single g c =>
      rw [hA, map_smul, act_leg, mul_one, hΦ]
      exact hsm c g w
  have inj : Function.Injective Φ := by
    -- `Ψ` is linear because `Φ` is linear and injective on its image
    have lin (c : k) (t : Ten ρ) : Ψ (c • t) = c • Ψ t := by
      refine DFunLike.congr_fun (f := Ψ.comp (DistribSMul.toAddMonoidHom (Ten ρ) c))
        (g := (DistribSMul.toAddMonoidHom _ c).comp Ψ) (ten_ext ρ fun a w => ?_) t
      change Ψ (c • ten ρ a w) = c • Ψ (ten ρ a w)
      rw [scalar, smul_ten, hΨ, hΨ, map_mul]
      change A (MonoidAlgebra.single 1 c) (A a _) = _
      rw [hA, act_one]
    let Ψ' : Ten ρ →ₗ[k] (Ind ρ).obj (pt G) := { Ψ with map_smul' := lin }
    have one : Ψ' ∘ₗ Φ = LinearMap.id := ind_ext ρ legs
    exact Function.LeftInverse.injective (g := Ψ') fun v => LinearMap.congr_fun one v
  let e := LinearEquiv.ofBijective Φ ⟨inj, fun t => ⟨Ψ t, two t⟩⟩
  refine ⟨e, hΦ, fun x v => ?_⟩
  let m : Ten ρ →ₗ[k] Ten ρ :=
    { lmul ρ (MonoidAlgebra.single x 1) with
      map_smul' := fun c t => by
        change (MonoidAlgebra.single x 1 : MonoidAlgebra k G) • (c • t) = c • ((MonoidAlgebra.single x 1 : MonoidAlgebra k G) • t)
        rw [scalar, scalar, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, one_mul, mul_one, one_mul, mul_one] }
  refine LinearMap.congr_fun (f := Φ ∘ₗ act (Ind ρ) x) (g := m ∘ₗ Φ) (ind_ext ρ fun g w => ?_) v
  change Φ (act (Ind ρ) x (leg ρ g w)) = lmul ρ _ (Φ (leg ρ g w))
  rw [act_leg, hΦ, hΦ]
  refine Eq.trans ?_ (lmul_ten ρ _ _ w).symm
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

end Tensor

/-! ### Coinduction -/

/-- `Ran_K W`. -/
abbrev Coind : One G ⥤ ModuleCat.{u} k := (Ran (incl H)).obj (rep ρ)

/-- The counit at `*`, evaluation at `1`. -/
def eps : (Coind ρ).obj (pt G) →ₗ[k] W :=
  ModuleCat.Hom.hom (((ranAdj (incl H)).counit.app (rep ρ)).app (pt H))

theorem eps_nat (h : H) (r : (Coind ρ).obj (pt G)) : eps ρ (act (Coind ρ) (h : G) r) = ρ h (eps ρ r) :=
  congrArg (fun f => ModuleCat.Hom.hom f r)
    (((ranAdj (incl H)).counit.app (rep ρ)).naturality (X := pt H) (Y := pt H) h)

/-- The arrow of the limit that belongs to `g`. -/
def coleg (g : G) : (Coind ρ).obj (pt G) →ₗ[k] W := eps ρ ∘ₗ act (Coind ρ) g

theorem coleg_act (g x : G) (r : (Coind ρ).obj (pt G)) : coleg ρ g (act (Coind ρ) x r) = coleg ρ (g * x) r :=
  congrArg (eps ρ) (act_mul _ _ _ _).symm

theorem coleg_mul (h : H) (g : G) (r : (Coind ρ).obj (pt G)) : coleg ρ (h * g) r = ρ h (coleg ρ g r) :=
  (congrArg (eps ρ) (act_mul _ _ _ _)).trans (eps_nat ρ h _)

/-- The functions `f : G → W` with `f(hg) = h f(g)`. -/
def Fun : Submodule k (G → W) where
  carrier := {f | ∀ (h : H) g, f (h * g) = ρ h (f g)}
  add_mem' ha hb h g := by simp only [Pi.add_apply, map_add, ha h g, hb h g]
  zero_mem' h g := by simp
  smul_mem' c f hf h g := by simp only [Pi.smul_apply, map_smul, hf h g]

/-- `Ran_K W` is the space of these functions, and `x` acts by `(xf)(g) = f(gx)`. -/
def functions : {e : (Coind ρ).obj (pt G) ≃ₗ[k] Fun ρ // ∀ r g, (e r).1 g = coleg ρ g r} := by
  have lim := ranValue (incl H) (rep ρ) (pt G)
  let Φ : (Coind ρ).obj (pt G) →ₗ[k] Fun ρ :=
    LinearMap.codRestrict (Fun ρ) (LinearMap.pi fun g => coleg ρ g) fun r h g => coleg_mul ρ h g r
  let c : Cone (StructuredArrow.proj (pt G) (incl H) ⋙ rep ρ) :=
    { pt := ModuleCat.of k (Fun ρ)
      π :=
        { app j := ModuleCat.ofHom (LinearMap.proj (show G from j.hom) ∘ₗ (Fun ρ).subtype)
          naturality i j m := by
            refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
            have e : (show H from m.right : G) * (show G from i.hom) = j.hom := StructuredArrow.w m
            change f.1 j.hom = ρ m.right (f.1 i.hom)
            rw [← e]
            exact f.2 _ _ } }
  let Ψ : Fun ρ →ₗ[k] (Coind ρ).obj (pt G) := (lim.lift c).hom
  have hΨ (f : Fun ρ) (g : G) : coleg ρ g (Ψ f) = f.1 g := congrArg (fun m => ModuleCat.Hom.hom m f)
    (lim.fac c (StructuredArrow.mk (S := pt G) (Y := pt H) (T := incl H) g))
  have one : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext fun f => Subtype.ext (funext fun g => hΨ f g)
  have two : Ψ ∘ₗ Φ = LinearMap.id := by
    have : ModuleCat.ofHom (Ψ ∘ₗ Φ) = 𝟙 ((Coind ρ).obj (pt G)) := lim.hom_ext fun j =>
      ModuleCat.hom_ext (LinearMap.ext fun r => hΨ (Φ r) j.hom)
    exact congrArg ModuleCat.Hom.hom this
  exact ⟨LinearEquiv.ofLinearMap Φ Ψ one two, fun _ _ => rfl⟩

/-! ### Reciprocity -/

/-- `Hom_G(Lan_K W, V) ≅ Hom_H(W, V)`: composition with `w ↦ 1·w` is bijective on equivariant maps. -/
theorem reciprocity {V : Type u} [AddCommGroup V] [Module k V] (π : Representation k G V)
    (f : W →ₗ[k] V) (hf : ∀ (h : H) w, f (ρ h w) = π h (f w)) :
    ∃! F : (Ind ρ).obj (pt G) →ₗ[k] V, (∀ x v, F (act (Ind ρ) x v) = π x (F v)) ∧
      ∀ w, F (leg ρ 1 w) = f w := by
  let s : rep ρ ⟶ (res (incl H) _).obj (rep π) :=
    { app := fun _ => ModuleCat.ofHom f
      naturality := fun _ _ h => ModuleCat.hom_ext (LinearMap.ext fun w => hf h w) }
  let τ : Ind ρ ⟶ rep π := ((lanAdj (incl H)).homEquiv (rep ρ) (rep π)).symm s
  have hτ : (lanAdj (incl H)).unit.app (rep ρ) ≫ (res (incl H) _).map τ = s :=
    (Adjunction.homEquiv_unit (adj := lanAdj (incl H)) (f := τ)).symm.trans (Equiv.apply_symm_apply _ s)
  let T : (Ind ρ).obj (pt G) →ₗ[k] V := ModuleCat.Hom.hom (τ.app (pt G))
  have eq (x : G) (v) : T (act (Ind ρ) x v) = π x (T v) :=
    congrArg (fun f => ModuleCat.Hom.hom f v) (τ.naturality (X := pt G) (Y := pt G) x)
  have one (w : W) : T (leg ρ 1 w) = f w := (congrArg T (act_one _ _)).trans
    (congrArg (fun f => ModuleCat.Hom.hom f w) (NatTrans.congr_app hτ (pt H)))
  refine ⟨T, ⟨eq, one⟩, fun F ⟨hF, hw⟩ => ind_ext ρ fun g w => ?_⟩
  have e : leg ρ g w = act (Ind ρ) g (leg ρ 1 w) := by rw [act_leg, mul_one]
  rw [e, hF, hw, eq, one]

/-- `Hom_G(V, Ran_K W) ≅ Hom_H(V, W)`: composition with the evaluation at `1`. -/
theorem coreciprocity {V : Type u} [AddCommGroup V] [Module k V] (π : Representation k G V)
    (f : V →ₗ[k] W) (hf : ∀ (h : H) v, f (π h v) = ρ h (f v)) :
    ∃! F : V →ₗ[k] (Coind ρ).obj (pt G), (∀ x v, F (π x v) = act (Coind ρ) x (F v)) ∧
      ∀ v, coleg ρ 1 (F v) = f v := by
  let s : (res (incl H) _).obj (rep π) ⟶ rep ρ :=
    { app := fun _ => ModuleCat.ofHom f
      naturality := fun _ _ h => ModuleCat.hom_ext (LinearMap.ext fun w => hf h w) }
  let τ : rep π ⟶ Coind ρ := (ranAdj (incl H)).homEquiv (rep π) (rep ρ) s
  have hτ : (res (incl H) _).map τ ≫ (ranAdj (incl H)).counit.app (rep ρ) = s :=
    (Adjunction.homEquiv_counit (adj := ranAdj (incl H)) (g := τ)).symm.trans (Equiv.symm_apply_apply _ s)
  let T : V →ₗ[k] (Coind ρ).obj (pt G) := ModuleCat.Hom.hom (τ.app (pt G))
  have eq (x : G) (v : V) : T (π x v) = act (Coind ρ) x (T v) :=
    congrArg (fun f => ModuleCat.Hom.hom f v) (τ.naturality (X := pt G) (Y := pt G) x)
  have val (v : V) : coleg ρ 1 (T v) = f v :=
    (congrArg (eps ρ) (act_one _ _)).trans
      (congrArg (fun f => ModuleCat.Hom.hom f v) (NatTrans.congr_app hτ (pt H)))
  refine ⟨T, ⟨eq, val⟩, fun F ⟨hF, hw⟩ => LinearMap.ext fun v => ?_⟩
  apply (functions ρ).1.injective
  refine Subtype.ext (funext fun g => ?_)
  rw [(functions ρ).2, (functions ρ).2]
  have e (r) : coleg ρ g r = coleg ρ 1 (act (Coind ρ) g r) := by rw [coleg_act, one_mul]
  rw [e, e, ← hF, hw, ← eq, val]

/-! ### Finite index -/

open Classical in
/-- The function on `G` that is `y ↦ y w` on `H` and `0` elsewhere. -/
def bump (y : G) : W →ₗ[k] W := if h : y ∈ H then ρ ⟨y, h⟩ else 0

theorem bump_mem (h : H) (w : W) : bump ρ (h : G) w = ρ h w := by simp [bump]

theorem bump_not {y : G} (h : y ∉ H) (w : W) : bump ρ y w = 0 := by simp [bump, h]

theorem bump_left (h : H) (y : G) (w : W) : bump ρ (h * y) w = ρ h (bump ρ y w) := by
  by_cases hy : y ∈ H
  · rw [bump_mem ρ ⟨y, hy⟩]
    refine (bump_mem ρ (h * ⟨y, hy⟩) w).trans ?_
    rw [map_mul]; rfl
  · rw [bump_not ρ hy, map_zero, bump_not ρ]
    exact fun e => hy ((Subgroup.mul_mem_cancel_left H h.2).mp e)

theorem bump_right (y : G) (h : H) (w : W) : bump ρ (y * h) w = bump ρ y (ρ h w) := by
  by_cases hy : y ∈ H
  · rw [bump_mem ρ ⟨y, hy⟩]
    refine (bump_mem ρ (⟨y, hy⟩ * h) w).trans ?_
    rw [map_mul]; rfl
  · rw [bump_not ρ hy, bump_not ρ]
    exact fun e => hy ((Subgroup.mul_mem_cancel_right H h.2).mp e)

/-- If the index is finite, the sum over the cosets is also their product, and the two extensions are
isomorphic. -/
theorem finite_index [Finite (G ⧸ H)] : Nonempty (Ind ρ ≅ Coind ρ) := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  let σ : G ⧸ H → G := Quotient.out
  have hσ (c) : (σ c : G ⧸ H) = c := QuotientGroup.out_eq' c
  let φ (g : G) : W →ₗ[k] Fun ρ :=
    LinearMap.codRestrict (Fun ρ) (LinearMap.pi fun x => bump ρ (x * g)) fun w h x => by
      change bump ρ (h * x * g) w = ρ h (bump ρ (x * g) w)
      rw [mul_assoc, bump_left]
  have hφ (g : G) (h : H) (w : W) : φ (g * h) w = φ g (ρ h w) := Subtype.ext (funext fun x => by
    change bump ρ (x * (g * h)) w = bump ρ (x * g) (ρ h w)
    rw [← mul_assoc, bump_right])
  obtain ⟨Φ, hΦ⟩ := desc ρ φ hφ
  let Ψ : Fun ρ →ₗ[k] (Ind ρ).obj (pt G) :=
    ∑ c : G ⧸ H, leg ρ (σ c) ∘ₗ LinearMap.proj (σ c)⁻¹ ∘ₗ (Fun ρ).subtype
  have hΨ (f : Fun ρ) : Ψ f = ∑ c : G ⧸ H, leg ρ (σ c) (f.1 (σ c)⁻¹) := by
    simp only [Ψ, LinearMap.sum_apply]; rfl
  have one : Ψ ∘ₗ Φ = LinearMap.id := ind_ext ρ fun g w => by
    change Ψ (Φ (leg ρ g w)) = leg ρ g w
    rw [hΦ, hΨ, Finset.sum_eq_single (g : G ⧸ H)]
    · have m : (σ (g : G ⧸ H))⁻¹ * g ∈ H := QuotientGroup.eq.mp (hσ g)
      change leg ρ _ (bump ρ ((σ (g : G ⧸ H))⁻¹ * g) w) = _
      rw [bump_mem ρ ⟨_, m⟩, ← leg_mul]
      exact congrArg (fun x => leg ρ x w) (mul_inv_cancel_left _ g)
    · intro c _ hc
      change leg ρ _ (bump ρ ((σ c)⁻¹ * g) w) = 0
      rw [bump_not ρ, map_zero]
      exact fun m => hc ((hσ c).symm.trans (QuotientGroup.eq.mpr m))
    · exact fun h => absurd (Finset.mem_univ _) h
  have two : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    change (Φ (Ψ f)).1 x = f.1 x
    have e : (Φ (Ψ f)).1 x = ∑ c : G ⧸ H, bump ρ (x * σ c) (f.1 (σ c)⁻¹) := by
      rw [hΨ, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [hΦ]; rfl
    rw [e, Finset.sum_eq_single ((x⁻¹ : G) : G ⧸ H)]
    · have m : x * σ ((x⁻¹ : G) : G ⧸ H) ∈ H := by
        have := QuotientGroup.eq.mp (hσ (x⁻¹ : G)).symm
        rwa [inv_inv] at this
      rw [bump_mem ρ ⟨_, m⟩, ← f.2]
      exact congrArg f.1 (mul_inv_cancel_right x _)
    · intro c _ hc
      refine bump_not ρ (fun m => hc ?_) _
      refine (hσ c).symm.trans (QuotientGroup.eq.mpr ?_).symm
      rwa [inv_inv]
    · exact fun h => absurd (Finset.mem_univ _) h)
  let e₀ : (Ind ρ).obj (pt G) ≃ₗ[k] Fun ρ := LinearEquiv.ofLinearMap Φ Ψ two one
  let e := e₀.trans (functions ρ).1.symm
  refine ⟨isoOf e fun x v => ?_⟩
  change (functions ρ).1.symm (Φ _) = act _ x ((functions ρ).1.symm (Φ v))
  apply (functions ρ).1.injective
  rw [LinearEquiv.apply_symm_apply]
  refine Subtype.ext (funext fun y => ?_)
  rw [(functions ρ).2, coleg_act, ← (functions ρ).2, LinearEquiv.apply_symm_apply]
  refine LinearMap.congr_fun
    (f := LinearMap.proj y ∘ₗ (Fun ρ).subtype ∘ₗ Φ ∘ₗ act (Ind ρ) x)
    (g := LinearMap.proj (y * x) ∘ₗ (Fun ρ).subtype ∘ₗ Φ) (ind_ext ρ fun g w => ?_) v
  change (Φ (act (Ind ρ) x (leg ρ g w))).1 y = (Φ (leg ρ g w)).1 (y * x)
  rw [act_leg, hΦ, hΦ]
  change bump ρ (y * (x * g)) w = bump ρ (y * x * g) w
  rw [mul_assoc]

/-! ### The trivial subgroup -/

/-- For `H = 1` and `W = k` the left extension is `k[G]`. -/
theorem group_algebra (ρ : Representation k (⊥ : Subgroup G) k) :
    ∃ e : (Ind ρ).obj (pt G) ≃ₗ[k] MonoidAlgebra k G,
      (∀ g c, e (leg ρ g c) = MonoidAlgebra.single g c) ∧
      ∀ x v, e (act (Ind ρ) x v) = MonoidAlgebra.single x 1 * e v := by
  let φ (g : G) : k →ₗ[k] MonoidAlgebra k G := MonoidAlgebra.lsingle g
  have hφ (g : G) (h : (⊥ : Subgroup G)) (c : k) : φ (g * h) c = φ g (ρ h c) := by
    obtain rfl : h = 1 := Subsingleton.elim _ _
    rw [map_one, Subgroup.coe_one, mul_one]; rfl
  obtain ⟨Φ, hΦ⟩ := desc ρ φ hφ
  let A := (actRep (Ind ρ)).asAlgebraHom
  let Ψ : MonoidAlgebra k G →ₗ[k] (Ind ρ).obj (pt G) := (LinearMap.applyₗ (leg ρ 1 1)) ∘ₗ A.toLinearMap
  have hΨ (g : G) (c : k) : Ψ (MonoidAlgebra.single g c) = leg ρ g c := by
    change (actRep (Ind ρ)).asAlgebraHom (MonoidAlgebra.single g c) (leg ρ 1 1) = _
    rw [Representation.asAlgebraHom_single]
    change c • act (Ind ρ) g (leg ρ 1 1) = _
    rw [act_leg, mul_one, ← map_smul, smul_eq_mul, mul_one]
  have one : Ψ ∘ₗ Φ = LinearMap.id := ind_ext ρ fun g c => by
    change Ψ (Φ (leg ρ g c)) = _
    rw [hΦ]; exact hΨ g c
  have two : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext fun a => by
    change Φ (Ψ a) = a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g c => rw [hΨ, hΦ]; rfl
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ two one, hΦ, fun x v => ?_⟩
  refine LinearMap.congr_fun (f := Φ ∘ₗ act (Ind ρ) x)
    (g := LinearMap.mulLeft k (MonoidAlgebra.single x 1) ∘ₗ Φ) (ind_ext ρ fun g c => ?_) v
  change Φ (act (Ind ρ) x (leg ρ g c)) = MonoidAlgebra.single x 1 * Φ (leg ρ g c)
  rw [act_leg, hΦ, hΦ]
  change MonoidAlgebra.single (x * g) c = MonoidAlgebra.single x 1 * MonoidAlgebra.single g c
  rw [MonoidAlgebra.single_mul_single, one_mul]

/-- For `H = 1` the condition on the functions is empty. -/
theorem all_functions (ρ : Representation k (⊥ : Subgroup G) W) : Fun ρ = ⊤ := by
  refine top_unique fun f _ h g => ?_
  obtain rfl : h = 1 := Subsingleton.elim _ _
  rw [map_one, Subgroup.coe_one, one_mul]; rfl

/-- For infinite `G` the two extensions of `k` from `H = 1` are not isomorphic, not even as spaces. -/
theorem differ [Infinite G] (ρ : Representation k (⊥ : Subgroup G) k) :
    IsEmpty ((Ind ρ).obj (pt G) ≃ₗ[k] (Coind ρ).obj (pt G)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, _⟩ := group_algebra ρ
  have b : (Coind ρ).obj (pt G) ≃ₗ[k] (G → k) :=
    (functions ρ).1.trans ((LinearEquiv.ofEq _ _ (all_functions ρ)).trans Submodule.topEquiv)
  have r := ((a.symm.trans e).trans b).rank_eq
  rw [(MonoidAlgebra.coeffLinearEquiv k).rank_eq, rank_finsupp_self', rank_fun_infinite] at r
  have big : Cardinal.mk G < Cardinal.mk (G → k) := by
    refine (Cardinal.cantor _).trans_le ?_
    rw [← Cardinal.mk_set]
    refine Cardinal.mk_le_of_injective (f := fun s : Set G => s.indicator (1 : G → k)) fun s t h => ?_
    exact Set.indicator_one_inj k h
  exact big.ne r

end Reps

/-! ### Realisation -/

section Real

open SimplicialSets.Realisation SimplicialSets.Simplices

/-- `[n] ↦ |Δ^n|`. -/
def Simp : SimplexCategory ⥤ TopCat.{0} where
  obj n := TopCat.of (Simplex n.len)
  map {m n} α := TopCat.ofHom (push (m := m.len) (n := n.len) α)
  map_id n := by
    refine TopCat.hom_ext (ContinuousMap.ext fun t => ?_)
    exact push_id (n := n.len) t
  map_comp {l m n} α β := by
    refine TopCat.hom_ext (ContinuousMap.ext fun t => ?_)
    exact (push_push (l := l.len) (m := m.len) (n := n.len) α β t).symm

/-- `X ↦ |X|`, with the space of cat.simplicial.realisation. -/
def Real : SSet.{0} ⥤ TopCat.{0} where
  obj X := TopCat.of (Space X)
  map h := TopCat.ofHom (realMap h)
  map_id X := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep p
    rfl
  map_comp g h := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep p
    rfl

/-- The `n`-simplex `x` of `X` as an arrow `Δ[n] → X`. -/
abbrev name {X : SSet.{0}} {n : ℕ} (x : X.obj (op (SimplexCategory.mk n))) :
    SSet.stdSimplex.obj (SimplexCategory.mk n) ⟶ X := SSet.yonedaEquiv.symm x

/-- `|Δ^n| → |X|` for each arrow `Δ[n] → X`. -/
def pieces (X : SSet.{0}) : Cocone (CostructuredArrow.proj SSet.stdSimplex X ⋙ Simp) where
  pt := Real.obj X
  ι :=
    { app j := TopCat.ofHom ⟨SimplicialSets.Realisation.pt (n := j.left.len) (SSet.yonedaEquiv j.hom),
        continuous_pt _⟩
      naturality i j m := by
        refine TopCat.hom_ext (ContinuousMap.ext fun t => ?_)
        change SimplicialSets.Realisation.pt (n := j.left.len) (SSet.yonedaEquiv j.hom)
          (push (m := i.left.len) (n := j.left.len) m.left t) =
            SimplicialSets.Realisation.pt (n := i.left.len) (SSet.yonedaEquiv i.hom) t
        refine (pt_pull (m := i.left.len) (n := j.left.len) m.left _ t).symm.trans ?_
        refine congrArg (fun x => SimplicialSets.Realisation.pt (n := i.left.len) x t) ?_
        rw [← CostructuredArrow.w m]
        refine SSet.yonedaEquiv.symm.injective ?_
        rw [Equiv.symm_apply_apply]
        refine (SSet.yonedaEquiv_symm_map m.left _).trans ?_
        rw [Equiv.symm_apply_apply] }

/-- `|X|` is the colimit of the simplices of `X`. -/
def piecesColimit (X : SSet.{0}) : IsColimit (pieces X) where
  desc s := TopCat.ofHom (glue
    (fun n x => (s.ι.app (CostructuredArrow.mk (S := SSet.stdSimplex) (name x))).hom)
    fun m n α x t => by
      have w := s.w (CostructuredArrow.homMk (f' := CostructuredArrow.mk (S := SSet.stdSimplex) (name (pull α x)))
        (f := CostructuredArrow.mk (S := SSet.stdSimplex) (name x)) α
        (SSet.yonedaEquiv_symm_map α x).symm)
      exact (congrArg (fun f => TopCat.Hom.hom f t) w).symm)
  fac s j := by
    refine TopCat.hom_ext (ContinuousMap.ext fun t => ?_)
    change (s.ι.app (CostructuredArrow.mk (S := SSet.stdSimplex) (name (SSet.yonedaEquiv j.hom)))).hom t = _
    rw [name, Equiv.symm_apply_apply]
    rfl
  uniq s m hm := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep p
    have e := congrArg (fun f => TopCat.Hom.hom f t)
      (hm (CostructuredArrow.mk (S := SSet.stdSimplex) (name x)))
    refine Eq.trans ?_ e
    change m.hom _ = m.hom (SimplicialSets.Realisation.pt (n := n) (SSet.yonedaEquiv (name x)) t)
    rw [name, Equiv.apply_symm_apply]
    rfl

/-- `Lan_K F` for `K[n] = Δ[n]` and `F[n] = |Δ^n|`. -/
abbrev LanReal : SSet.{0} ⥤ TopCat.{0} := (Lan SSet.stdSimplex).obj Simp

/-- The arrow of the colimit that belongs to the simplex `x`. -/
abbrev piece {X : SSet.{0}} {n : ℕ} (x : X.obj (op (SimplexCategory.mk n))) :
    Simp.obj (SimplexCategory.mk n) ⟶ LanReal.obj X :=
  ((lanAdj SSet.stdSimplex).unit.app Simp).app (SimplexCategory.mk n) ≫ LanReal.map (name x)

/-- `Lan_K F` is the realisation, as a functor, and the piece of `x` goes to the points `(x, t)`. -/
theorem realises : ∃ e : LanReal ≅ Real, ∀ (X : SSet.{0}) (n : ℕ) (x : X.obj (op (SimplexCategory.mk n)))
    (t : Simplex n), (piece x ≫ e.hom.app X).hom t = SimplicialSets.Realisation.pt x t := by
  let c (X : SSet.{0}) := lanValue SSet.stdSimplex Simp X
  let i (X : SSet.{0}) : LanReal.obj X ≅ Real.obj X := (c X).coconePointUniqueUpToIso (piecesColimit X)
  have hi (X : SSet.{0}) (j : CostructuredArrow SSet.stdSimplex X) :
      (((lanAdj SSet.stdSimplex).unit.app Simp).app j.left ≫ LanReal.map j.hom) ≫ (i X).hom =
        (pieces X).ι.app j := (c X).comp_coconePointUniqueUpToIso_hom (piecesColimit X) j
  refine ⟨NatIso.ofComponents i fun {X Y} h => (c X).hom_ext fun j => ?_, fun X n x t => ?_⟩
  · change (((lanAdj SSet.stdSimplex).unit.app Simp).app j.left ≫ LanReal.map j.hom) ≫
      LanReal.map h ≫ (i Y).hom =
        (((lanAdj SSet.stdSimplex).unit.app Simp).app j.left ≫ LanReal.map j.hom) ≫
          (i X).hom ≫ Real.map h
    rw [← Category.assoc _ (i X).hom, hi X j, ← Category.assoc _ (LanReal.map h), Category.assoc _ (LanReal.map j.hom),
      ← Functor.map_comp]
    exact (hi Y (CostructuredArrow.mk (j.hom ≫ h))).trans rfl
  · refine (congrArg (fun f => TopCat.Hom.hom f t)
      (hi X (CostructuredArrow.mk (S := SSet.stdSimplex) (name x)))).trans ?_
    change SimplicialSets.Realisation.pt (n := n) (SSet.yonedaEquiv (name x)) t = _
    rw [name, Equiv.apply_symm_apply]

/-- As `K` is full and faithful, `|Δ^n|` is the value at `Δ[n]`, by the unit. -/
theorem standard : IsIso ((lanAdj SSet.stdSimplex).unit.app Simp) := by
  rw [lan_unit]
  exact (Adjunctions.Kan.kan SSet.stdSimplex Simp).2

end Real

/-- cat.adjunction.eg-kan-three. `Ind ρ` is `Lan_K W`, `Coind ρ` is `Ran_K W`, `leg ρ g w` is the element
`g w` of the copy `gW`, `coleg ρ g` is the component at `g` of the limit, `act` is the action of `G`, and
`Fun ρ` is the space of the `f : G → W` with `f(hg) = h f(g)`. -/
theorem kan_three :
    -- the elements of `G` as arrows `K(*) → *`, and the parts, one for each coset
    (∀ {G : Type u} [Group G] (H : Subgroup G) (g g' : G),
      (∀ h : H, (∃ m : CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
        CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g', m.left = h) ↔ g' * h = g) ∧
      (Nonempty (CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
        CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g') ↔ (g : G ⧸ H) = g') ∧
      Subsingleton (CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g ⟶
        CostructuredArrow.mk (S := incl H) (Y := pt H) (T := pt G) g')) ∧
    (∀ {k : Type u} [Field k] {G : Type u} [Group G],
      -- functors are representations, and `K^*` is the restriction
      (∀ V : One G ⥤ ModuleCat.{u} k, V = rep (actRep V)) ∧
      (∀ (H : Subgroup G) {V : Type u} [AddCommGroup V] [Module k V] (π : Representation k G V),
        (res (incl H) _).obj (rep π) = rep (π.comp H.subtype)) ∧
      (∀ {H : Subgroup G} {W : Type u} [AddCommGroup W] [Module k W] (ρ : Representation k H W),
        -- one copy of `W` for each coset
        (∀ σ : G ⧸ H → G, (∀ c, (σ c : G ⧸ H) = c) →
          ∃ e : ((G ⧸ H) →₀ W) ≃ₗ[k] (Ind ρ).obj (pt G), ∀ c w, e (Finsupp.single c w) = leg ρ (σ c) w) ∧
        (∀ x g w, act (Ind ρ) x (leg ρ g w) = leg ρ (x * g) w) ∧
        -- the tensor product
        (∃ e : (Ind ρ).obj (pt G) ≃ₗ[k] Ten ρ,
          (∀ g w, e (leg ρ g w) = ten ρ (MonoidAlgebra.single g 1) w) ∧
          ∀ x v, e (act (Ind ρ) x v) = (MonoidAlgebra.single x 1 : MonoidAlgebra k G) • e v) ∧
        -- Frobenius reciprocity
        (∀ {V : Type u} [AddCommGroup V] [Module k V] (π : Representation k G V) (f : W →ₗ[k] V),
          (∀ (h : H) w, f (ρ h w) = π h (f w)) →
          ∃! F : (Ind ρ).obj (pt G) →ₗ[k] V, (∀ x v, F (act (Ind ρ) x v) = π x (F v)) ∧
            ∀ w, F (leg ρ 1 w) = f w) ∧
        -- the functions `f : G → W` with `f(hg) = h f(g)`, and `(xf)(g) = f(gx)`
        (∃ e : (Coind ρ).obj (pt G) ≃ₗ[k] Fun ρ, (∀ r g, (e r).1 g = coleg ρ g r) ∧
          ∀ x r g, (e (act (Coind ρ) x r)).1 g = (e r).1 (g * x)) ∧
        (∀ {V : Type u} [AddCommGroup V] [Module k V] (π : Representation k G V) (f : V →ₗ[k] W),
          (∀ (h : H) v, f (π h v) = ρ h (f v)) →
          ∃! F : V →ₗ[k] (Coind ρ).obj (pt G), (∀ x v, F (π x v) = act (Coind ρ) x (F v)) ∧
            ∀ v, coleg ρ 1 (F v) = f v) ∧
        -- finite index
        (Finite (G ⧸ H) → Nonempty (Ind ρ ≅ Coind ρ))) ∧
      -- `H = 1` and `W = k`
      ∀ ρ : Representation k (⊥ : Subgroup G) k,
        (∃ e : (Ind ρ).obj (pt G) ≃ₗ[k] MonoidAlgebra k G,
          (∀ g c, e (leg ρ g c) = MonoidAlgebra.single g c) ∧
          ∀ x v, e (act (Ind ρ) x v) = MonoidAlgebra.single x 1 * e v) ∧
        Fun ρ = ⊤ ∧
        (Infinite G → IsEmpty ((Ind ρ).obj (pt G) ≃ₗ[k] (Coind ρ).obj (pt G)))) ∧
    -- realisation
    (∃ e : LanReal ≅ Real, ∀ (X : SSet.{0}) (n : ℕ) (x : X.obj (op (SimplexCategory.mk n)))
      (t : SimplicialSets.Realisation.Simplex n),
      (piece x ≫ e.hom.app X).hom t = SimplicialSets.Realisation.pt x t) ∧
    IsIso ((lanAdj SSet.stdSimplex).unit.app Simp) := by
  refine ⟨fun H g g' => arrows H g g', fun {k _ G _} => ⟨every, fun _ _ _ _ _ => rfl,
    fun {H W _ _} ρ => ⟨fun σ hσ => ⟨(copies ρ σ hσ).1, (copies ρ σ hσ).2⟩, act_leg ρ,
      ⟨(tensor ρ).1, (tensor ρ).2⟩, reciprocity ρ, ⟨(functions ρ).1, (functions ρ).2, fun x r g => ?_⟩,
      coreciprocity ρ, fun _ => finite_index ρ⟩,
    fun ρ => ⟨group_algebra ρ, all_functions ρ, fun _ => differ ρ⟩⟩, realises, standard⟩
  rw [(functions ρ).2, (functions ρ).2, coleg_act]

end

end Arche.Lessons.Toposes.KanThree
