import Arche.Lessons.Morita.Shared

/-! The centre of a ring is the ring of natural transformations of the identity functor of its
category of modules. -/

namespace Arche.Lessons.Morita.Centre

open CategoryTheory MulOpposite Arche.Lessons.Morita.Shared

universe u v₁ v₂ u₁ u₂

noncomputable section

section StepsOneTwo
variable (R : Type u) [Ring R]

/-! ### Step 1 -/

/-- The map `ζ_M : m ↦ m z` for a central element `z`. It is linear since `z` commutes with `r`. -/
def zetaMap (z : Subring.center R) (M : RightMod R) : M →ₗ[Rᵐᵒᵖ] M where
  toFun m := op (z : R) • m
  map_add' := smul_add _
  map_smul' r m := by
    rw [RingHom.id_apply, ← mul_smul, ← mul_smul]
    congr 1
    exact congrArg op (Subring.mem_center_iff.1 z.2 r.unop)

/-- The maps `ζ_M` are natural: `f(m z) = f(m) z`. -/
def zeta (z : Subring.center R) : 𝟭 (RightMod R) ⟶ 𝟭 (RightMod R) where
  app M := ModuleCat.ofHom (zetaMap R z M)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun m => (map_smul f.hom _ m).symm)

lemma zeta_apply (z : Subring.center R) (M : RightMod R) (m : M) :
    (zeta R z).app M m = op (z : R) • m := rfl

lemma trans_ext {a b : 𝟭 (RightMod R) ⟶ 𝟭 (RightMod R)} (h : ∀ (M : RightMod R) (m : M),
    a.app M m = b.app M m) : a = b :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext (h M)))

/-- Products go to compositions, sums to sums, and `1` to the identity. -/
def zetaHom : Subring.center R →+* End (𝟭 (RightMod R)) where
  toFun z := .of (zeta R z)
  map_one' := End.ext <| trans_ext R fun _ m => one_smul _ m
  map_mul' z z' := End.ext <| trans_ext R fun M m => by
    have h : (z : R) * z' = z' * z := (Subring.mem_center_iff.1 z.2 z').symm
    change op ((z : R) * z') • m = op (z : R) • op (z' : R) • m
    rw [h, op_mul, mul_smul]
  map_zero' := End.ext <| trans_ext R fun _ m => zero_smul _ m
  map_add' z z' := End.ext <| trans_ext R fun _ m => add_smul (op (z : R)) (op (z' : R)) m

/-! ### Step 2 -/

/-- The ring as a right module over itself. -/
abbrev self : RightMod R := ModuleCat.of Rᵐᵒᵖ R

variable {R}

/-- `λ_r : x ↦ r x` is linear for right modules. -/
def leftMul (r : R) : self R ⟶ self R := ModuleCat.ofHom
  { toFun := fun x => r * x
    map_add' := mul_add r
    map_smul' := fun s x => (mul_assoc r x s.unop).symm }

/-- The map `r ↦ m r`. -/
def orbit {M : RightMod R} (m : M) : self R ⟶ M := ModuleCat.ofHom
  { toFun := fun r => op r • m
    map_add' := fun a b => add_smul (op a) (op b) m
    map_smul' := fun r a => mul_smul r (op a) m }

variable (t : 𝟭 (RightMod R) ⟶ 𝟭 (RightMod R))

/-- `z = θ_R(1)`. -/
def value : R := (t.app (self R)).hom (1 : R)

/-- Naturality for `λ_r` gives `θ_R(r) = r z`. -/
lemma by_naturality (r : R) : (t.app (self R)).hom r = r * value t := by
  have h : (t.app (self R)).hom (r * (1 : R)) = r * value t :=
    congrArg (fun k : self R ⟶ self R => k.hom (1 : R)) (t.naturality (leftMul r))
  rwa [mul_one] at h

/-- Linearity of `θ_R` gives `θ_R(r) = z r`. -/
lemma by_linearity (r : R) : (t.app (self R)).hom r = value t * r := by
  have h : (t.app (self R)).hom ((1 : R) * r) = value t * r :=
    map_smul (t.app (self R)).hom (op r) (1 : R)
  rwa [one_mul] at h

lemma value_mem : value t ∈ Subring.center R :=
  Subring.mem_center_iff.2 fun r => (by_naturality t r).symm.trans (by_linearity t r)

/-- `θ_M(m) = m z`. -/
lemma app_eq (M : RightMod R) (m : M) : (t.app M).hom m = op (value t) • m := by
  have h : (t.app M).hom (op (1 : R) • m) = op (value t) • m :=
    congrArg (fun k : self R ⟶ M => k.hom (1 : R)) (t.naturality (orbit m))
  rwa [op_one, one_smul] at h

variable (R)

/-- Each `θ` is `ζ` for exactly one `z`. -/
lemma zeta_bijective : Function.Bijective (zetaHom R) := by
  refine ⟨fun z z' h => Subtype.ext ?_, fun t =>
    ⟨⟨value t.asHom, value_mem t.asHom⟩,
      End.ext <| trans_ext R fun M m => (app_eq t.asHom M m).symm⟩⟩
  have h1 : (1 : R) * (z : R) = 1 * z' :=
    congrArg (fun t : End (𝟭 (RightMod R)) => (t.asHom.app (self R)).hom (1 : R)) h
  simpa using h1

/-- Part (a). -/
def centreIso : Subring.center R ≃+* End (𝟭 (RightMod R)) :=
  RingEquiv.ofBijective (zetaHom R) (zeta_bijective R)

end StepsOneTwo

/-! ### Step 3 -/

section Transport
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (T : C ⥤ D)

/-- `a T(θ_C) a⁻¹` for an isomorphism `a : T C → D`. -/
def conj (t : 𝟭 C ⟶ 𝟭 C) {X : C} {Y : D} (a : T.obj X ≅ Y) : Y ⟶ Y :=
  a.inv ≫ T.map (t.app X) ≫ a.hom

/-- For `a : T C → D`, `b : T C₁ → D₁` and `g : D → D₁` one has `g θ'_D = θ'_{D₁} g`. -/
lemma conj_natural [T.Full] (t : 𝟭 C ⟶ 𝟭 C) {X X₁ : C} {Y Y₁ : D} (a : T.obj X ≅ Y)
    (b : T.obj X₁ ≅ Y₁) (g : Y ⟶ Y₁) : conj T t a ≫ g = g ≫ conj T t b := by
  obtain ⟨h, hh⟩ := T.map_surjective (a.hom ≫ g ≫ b.inv)
  have h1 : a.hom ≫ g = T.map h ≫ b.hom := by simp [hh]
  have h2 : g ≫ b.inv = a.inv ≫ T.map h := by simp [hh]
  have h3 : t.app X ≫ h = h ≫ t.app X₁ := (t.naturality h).symm
  simp only [conj, Category.assoc]
  rw [h1, reassoc_of% h2, ← T.map_comp_assoc, h3, T.map_comp_assoc]

/-- `θ'_D` does not depend on the choice of the isomorphism. -/
lemma conj_unique [T.Full] (t : 𝟭 C ⟶ 𝟭 C) {X X₁ : C} {Y : D} (a : T.obj X ≅ Y)
    (b : T.obj X₁ ≅ Y) : conj T t a = conj T t b := by
  simpa using conj_natural T t a b (𝟙 Y)

variable [T.Full] [T.EssSurj]

/-- The transformation `θ'`. -/
def move (t : 𝟭 C ⟶ 𝟭 C) : 𝟭 D ⟶ 𝟭 D where
  app Y := conj T t (T.objObjPreimageIso Y)
  naturality _ _ g := (conj_natural T t _ _ g).symm

lemma move_app (t : 𝟭 C ⟶ 𝟭 C) {X : C} {Y : D} (a : T.obj X ≅ Y) :
    (move T t).app Y = a.inv ≫ T.map (t.app X) ≫ a.hom := conj_unique T t _ a

/-- The choice `D = T C`, `a = 1`. -/
lemma move_obj (t : 𝟭 C ⟶ 𝟭 C) (X : C) : (move T t).app (T.obj X) = T.map (t.app X) := by
  simpa using move_app T t (Iso.refl (T.obj X))

lemma move_mul (s t : 𝟭 C ⟶ 𝟭 C) : move T (t ≫ s) = move T t ≫ move T s := by
  refine NatTrans.ext (funext fun Y => ?_)
  have h (r : 𝟭 C ⟶ 𝟭 C) := move_app T r (T.objObjPreimageIso Y)
  change (move T (t ≫ s)).app Y = (move T t).app Y ≫ (move T s).app Y
  rw [h, h, h, show (t ≫ s).app (T.objPreimage Y) = t.app _ ≫ s.app _ from rfl, T.map_comp]
  simp

lemma move_injective [T.Faithful] : Function.Injective (move T) := fun s t h =>
  NatTrans.ext (funext fun X => T.map_injective (by rw [← move_obj, ← move_obj, h]))

lemma move_surjective [T.Faithful] : Function.Surjective (move T) := fun t' => by
  let t : 𝟭 C ⟶ 𝟭 C :=
    { app := fun X => T.preimage (t'.app (T.obj X))
      naturality := fun X X₁ h => T.map_injective (by
        simpa using t'.naturality (T.map h)) }
  refine ⟨t, NatTrans.ext (funext fun Y => ?_)⟩
  let a := T.objObjPreimageIso Y
  have h : t'.app (T.obj _) ≫ a.hom = a.hom ≫ t'.app Y := (t'.naturality a.hom).symm
  rw [move_app T t a, show T.map (t.app _) = t'.app (T.obj _) from T.map_preimage _]
  exact (Iso.inv_comp_eq a).2 h

/-- Equivalent categories have isomorphic rings of natural transformations of the identity, if the
equivalence respects sums. -/
def moveIso [T.Faithful] [Preadditive C] [Preadditive D] [T.Additive] : End (𝟭 C) ≃+* End (𝟭 D) where
  toEquiv := Equiv.ofBijective (fun t => .of (move T t.asHom))
    ⟨fun _ _ h => End.ext (move_injective T (congrArg End.asHom h)),
      fun t => (move_surjective T t.asHom).elim fun s h => ⟨.of s, End.ext h⟩⟩
  map_mul' s t := End.ext (move_mul T s.asHom t.asHom)
  map_add' s t := End.ext <| NatTrans.ext (funext fun Y => by
    change (move T (s.asHom + t.asHom)).app Y =
      (move T s.asHom).app Y + (move T t.asHom).app Y
    have h (r : 𝟭 C ⟶ 𝟭 C) := move_app T r (T.objObjPreimageIso Y)
    rw [h, h, h]
    change _ ≫ T.map (s.asHom.app _ + t.asHom.app _) ≫ _ = _
    rw [T.map_add, Preadditive.add_comp, Preadditive.comp_add])

end Transport

/-- Part (b). -/
def centreEquiv {R S : Type u} [Ring R] [Ring S] (T : RightMod R ≌ RightMod S) :
    Subring.center R ≃+* Subring.center S :=
  have : T.functor.Additive := T.functor.additive_of_preserves_binary_products
  (centreIso R).trans ((moveIso T.functor).trans (centreIso S).symm)

/-! ### Step 4 -/

/-- A commutative ring is its own centre. -/
def centreSelf (R : Type u) [CommRing R] : Subring.center R ≃+* R :=
  (RingEquiv.subringCongr (Subring.center_eq_top R)).trans Subring.topEquiv

/-- `ring.morita.centre.proof`. Part (a): `z ↦ (m ↦ m z)` is an isomorphism of rings from the centre
to the ring of natural transformations of the identity functor of the right modules. Part (b):
Morita equivalent rings have isomorphic centres. Part (c): two commutative rings are Morita
equivalent if and only if they are isomorphic. -/
theorem centre :
    (∀ (R : Type u) [Ring R], ∃ e : Subring.center R ≃+* End (𝟭 (RightMod R)),
      ∀ (z : Subring.center R) (M : RightMod R) (m : M),
        ((e z).asHom.app M).hom m = op (z : R) • m) ∧
    (∀ (R S : Type u) [Ring R] [Ring S], Nonempty (RightMod R ≌ RightMod S) →
      Nonempty (Subring.center R ≃+* Subring.center S)) ∧
    ∀ (R S : Type u) [CommRing R] [CommRing S],
      Nonempty (RightMod R ≌ RightMod S) ↔ Nonempty (R ≃+* S) := by
  refine ⟨fun R _ => ⟨centreIso R, fun _ _ _ => rfl⟩, fun R S _ _ ⟨T⟩ => ⟨centreEquiv T⟩,
    fun R S _ _ => ⟨fun ⟨T⟩ => ⟨(centreSelf R).symm.trans ((centreEquiv T).trans (centreSelf S))⟩,
      fun ⟨e⟩ => ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.op e.symm)⟩⟩⟩

end

end Arche.Lessons.Morita.Centre
