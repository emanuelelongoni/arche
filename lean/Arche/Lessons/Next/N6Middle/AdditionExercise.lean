import Arche.Lessons.Next.N6Middle.AdditionForced
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
The sum of `AdditionForced` for abelian groups, functors that respect pairs, and the category of
groups. `compare`, `plus` and `Middle` are the words of `AdditionForced`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.AdditionExercise

open CategoryTheory Limits AdditionForced

universe u v₁ v₂ u₁ u₂

/-! ### Step 1: abelian groups -/

section Abelian

abbrev Ab' := AddCommGrpCat.{u}

abbrev fst (A B : Ab'.{u}) : AddCommGrpCat.of (A × B) ⟶ A :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst A B)
abbrev snd (A B : Ab'.{u}) : AddCommGrpCat.of (A × B) ⟶ B :=
  AddCommGrpCat.ofHom (AddMonoidHom.snd A B)
abbrev inl (A B : Ab'.{u}) : A ⟶ AddCommGrpCat.of (A × B) :=
  AddCommGrpCat.ofHom (AddMonoidHom.inl A B)
abbrev inr (A B : Ab'.{u}) : B ⟶ AddCommGrpCat.of (A × B) :=
  AddCommGrpCat.ofHom (AddMonoidHom.inr A B)

def product (A B : Ab'.{u}) : IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ (fun f g => AddCommGrpCat.ofHom (f.hom.prod g.hom))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun f g m h₁ h₂ => by
      subst h₁ h₂; rfl)

/-- The sum is again the group of pairs. -/
def sum (A B : Ab'.{u}) : IsColimit (BinaryCofan.mk (inl A B) (inr A B)) :=
  BinaryCofan.IsColimit.mk _ (fun f g => AddCommGrpCat.ofHom (f.hom.coprod g.hom))
    (fun f g => by ext a; change f.hom a + g.hom 0 = _; rw [map_zero, add_zero])
    (fun f g => by ext b; change f.hom 0 + g.hom b = _; rw [map_zero, zero_add])
    (fun f g m h₁ h₂ => by
      subst h₁ h₂
      ext ⟨a, b⟩
      change m.hom (a, b) = m.hom (a, 0) + m.hom (0, b)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])

/-- `c` is the identity of the group of pairs. -/
instance compare_iso (A B : Ab'.{u}) : IsIso (compare A B) :=
  (compare_iff (sum A B) (product A B) (𝟙 _) rfl rfl rfl rfl).2 inferInstance

theorem plus_apply {X Y : Ab'.{u}} (f g : X ⟶ Y) (x : X) :
    (plus f g).hom x = f.hom x + g.hom x := by
  have e : plus f g = AddCommGrpCat.ofHom (f.hom.prod g.hom) ≫
      AddCommGrpCat.ofHom ((AddMonoidHom.id Y).coprod (AddMonoidHom.id Y)) :=
    plus_concrete (sum Y Y) (p := fst Y Y) (q := snd Y Y) rfl rfl rfl rfl
      (AddCommGrpCat.ofHom (f.hom.prod g.hom)) rfl rfl
      (AddCommGrpCat.ofHom ((AddMonoidHom.id Y).coprod (AddMonoidHom.id Y)))
      (by ext y; exact add_zero y) (by ext y; exact zero_add y)
  rw [e]
  rfl

end Abelian

/-! ### Step 2: functors -/

section Functors

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] [Preadditive A]
  [Preadditive B] [HasZeroObject A] [HasBinaryProducts A]

omit [HasBinaryProducts A] in
/-- A functor that keeps zero objects sends the arrow `0` to `0`. -/
theorem map_zero_arrow (F : A ⥤ B) (hz : ∀ Z : A, IsZero Z → IsZero (F.obj Z)) (X Y : A) :
    F.map (0 : X ⟶ Y) = 0 := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := A)
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ Z) ≫ (0 : Z ⟶ Y) by rw [comp_zero], F.map_comp,
    (hz Z hZ).eq_of_tgt (F.map (0 : X ⟶ Z)) 0, zero_comp]

theorem additive (F : A ⥤ B) (hz : ∀ Z : A, IsZero Z → IsZero (F.obj Z))
    (hp : ∀ X Y : A, Nonempty (IsLimit (BinaryFan.mk (F.map (prod.fst : X ⨯ Y ⟶ X))
      (F.map (prod.snd : X ⨯ Y ⟶ Y))))) {X Y : A} (f g : X ⟶ Y) :
    F.map (f + g) = F.map f + F.map g := by
  obtain ⟨lim⟩ := hp Y Y
  let σ : Y ⨯ Y ⟶ Y := prod.fst + prod.snd
  have sum : f + g = prod.lift f g ≫ σ := by simp [σ]
  have σ₁ : j₁ Y ≫ σ = 𝟙 Y := by simp [σ]
  have σ₂ : j₂ Y ≫ σ = 𝟙 Y := by simp [σ]
  -- the components of `F(j₁)` and `F(j₂)`
  have a₁ : F.map (j₁ Y) ≫ F.map prod.fst = 𝟙 _ := by rw [← F.map_comp, prod.lift_fst, F.map_id]
  have a₂ : F.map (j₁ Y) ≫ F.map prod.snd = 0 := by
    rw [← F.map_comp, prod.lift_snd, map_zero_arrow F hz]
  have b₁ : F.map (j₂ Y) ≫ F.map prod.fst = 0 := by
    rw [← F.map_comp, prod.lift_fst, map_zero_arrow F hz]
  have b₂ : F.map (j₂ Y) ≫ F.map prod.snd = 𝟙 _ := by rw [← F.map_comp, prod.lift_snd, F.map_id]
  have one : F.map prod.fst ≫ F.map (j₁ Y) + F.map prod.snd ≫ F.map (j₂ Y) = 𝟙 (F.obj (Y ⨯ Y)) := by
    apply BinaryFan.IsLimit.hom_ext lim
    · change _ ≫ F.map prod.fst = _ ≫ F.map prod.fst
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, a₁, b₁, Category.comp_id, comp_zero,
        add_zero, Category.id_comp]
    · change _ ≫ F.map prod.snd = _ ≫ F.map prod.snd
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, a₂, b₂, Category.comp_id, comp_zero,
        zero_add, Category.id_comp]
  -- so `F(σ)` is the arrow `p₁ + p₂` of the product `F(Y × Y)`
  have Fσ : F.map σ = F.map prod.fst + F.map prod.snd := by
    have c₁ : F.map (j₁ Y) ≫ F.map σ = 𝟙 _ := by rw [← F.map_comp, σ₁, F.map_id]
    have c₂ : F.map (j₂ Y) ≫ F.map σ = 𝟙 _ := by rw [← F.map_comp, σ₂, F.map_id]
    rw [← Category.id_comp (F.map σ), ← one, Preadditive.add_comp, Category.assoc, Category.assoc,
      c₁, c₂, Category.comp_id, Category.comp_id]
  rw [sum, F.map_comp, Fσ, Preadditive.comp_add, ← F.map_comp, ← F.map_comp, prod.lift_fst,
    prod.lift_snd]

end Functors

/-! ### Step 3: groups -/

section Groups

abbrev G := GrpCat.{0}

instance : HasZeroMorphisms G where
  zero X Y := ⟨GrpCat.ofHom 1⟩
  comp_zero _ _ := rfl
  zero_comp X _ _ f := by ext x; exact map_one f.hom

/-- The free product is a sum. -/
def freeProduct (A B : G) : IsColimit (BinaryCofan.mk
    (GrpCat.ofHom (Monoid.Coprod.inl : A →* Monoid.Coprod A B))
    (GrpCat.ofHom (Monoid.Coprod.inr : B →* Monoid.Coprod A B))) :=
  BinaryCofan.IsColimit.mk _ (fun f g => GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom))
    (fun f g => by ext a; exact Monoid.Coprod.lift_apply_inl f.hom g.hom a)
    (fun f g => by ext a; exact Monoid.Coprod.lift_apply_inr f.hom g.hom a)
    (fun f g m h₁ h₂ => by
      exact GrpCat.hom_ext (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun a => (congrArg (fun t => GrpCat.Hom.hom t a) h₁).trans
          (Monoid.Coprod.lift_apply_inl f.hom g.hom a).symm)
        (MonoidHom.ext fun a => (congrArg (fun t => GrpCat.Hom.hom t a) h₂).trans
          (Monoid.Coprod.lift_apply_inr f.hom g.hom a).symm)))

def pairs (A B : G) : IsLimit (BinaryFan.mk (GrpCat.ofHom (MonoidHom.fst A B))
    (GrpCat.ofHom (MonoidHom.snd A B))) :=
  BinaryFan.IsLimit.mk _ (fun f g => GrpCat.ofHom (f.hom.prod g.hom))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun f g m h₁ h₂ => by
      subst h₁ h₂; rfl)

instance : HasBinaryCoproducts G :=
  have (A B : G) : HasColimit (pair A B) := ⟨⟨_, freeProduct A B⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair G

/-- The quotient by the smallest normal subgroup that contains the values is a cokernel. -/
instance : HasCokernels G := ⟨fun {A B} f => ⟨⟨_, CokernelCofork.IsColimit.ofπ
    (GrpCat.ofHom (QuotientGroup.mk' (Subgroup.normalClosure (Set.range f.hom))))
    (by
      ext a
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨a, rfl⟩))
    (fun g hg => GrpCat.ofHom (QuotientGroup.lift _ g.hom (fun x hx => by
      refine Subgroup.normalClosure_le_normal (N := g.hom.ker) ?_ hx
      rintro _ ⟨a, rfl⟩
      exact congrArg (fun t => GrpCat.Hom.hom t a) hg)))
    (fun _ _ => rfl)
    (fun g hg b hb => by
      subst hb
      ext x
      rfl)⟩⟩⟩

/-- A group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The homomorphism from `C` to the infinite dihedral group that hits a given reflection. -/
def reflect (i : ZMod 0) : Two →* DihedralGroup 0 where
  toFun x := if x = 1 then 1 else DihedralGroup.sr i
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    have two : ∀ z : Two, z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    have ne : (Multiplicative.ofAdd 1 : Two) ≠ 1 := by decide
    have sq : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Two) = 1 := by decide
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    · simp
    · simp
    · simp
    · rw [sq, ite_eq_left rfl, ite_eq_right ne, DihedralGroup.sr_mul_self]

/-- `C * C` is infinite: two reflections give a rotation of infinite order. -/
theorem free_infinite : Infinite (Monoid.Coprod Two Two) := by
  let t : Two := Multiplicative.ofAdd 1
  have ne : t ≠ 1 := by decide
  let φ : Monoid.Coprod Two Two →* DihedralGroup 0 := Monoid.Coprod.lift (reflect 0) (reflect 1)
  let w : Monoid.Coprod Two Two := Monoid.Coprod.inl t * Monoid.Coprod.inr t
  have hw : φ w = DihedralGroup.r 1 := by
    have r (i : ZMod 0) : reflect i t = DihedralGroup.sr i :=
      (ite_eq_right ne : (if t = 1 then (1 : DihedralGroup 0) else DihedralGroup.sr i) = _)
    rw [map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr, r, r, DihedralGroup.sr_mul_sr, sub_zero]
  refine Infinite.of_injective (fun n : ℕ => w ^ n) fun m n h => ?_
  have h' := congrArg φ h
  simp only [map_pow, hw, DihedralGroup.r_one_pow] at h'
  exact Int.ofNat_inj.1 (DihedralGroup.r.inj h')

/-- (i) fails for `C` and `C`. -/
theorem first_fails : ¬ IsIso (compare (GrpCat.of Two) (GrpCat.of Two)) := by
  intro h
  let m : Monoid.Coprod Two Two →* Two × Two :=
    Monoid.Coprod.lift (MonoidHom.inl Two Two) (MonoidHom.inr Two Two)
  have on₁ (a : Two) : m (Monoid.Coprod.inl a) = (a, 1) := Monoid.Coprod.lift_apply_inl _ _ a
  have on₂ (a : Two) : m (Monoid.Coprod.inr a) = (1, a) := Monoid.Coprod.lift_apply_inr _ _ a
  have hm := (compare_iff (freeProduct (GrpCat.of Two) (GrpCat.of Two))
    (pairs (GrpCat.of Two) (GrpCat.of Two)) (GrpCat.ofHom m)
    (GrpCat.hom_ext (MonoidHom.ext fun a => congrArg Prod.fst (on₁ a)))
    (GrpCat.hom_ext (MonoidHom.ext fun a => congrArg Prod.snd (on₁ a)))
    (GrpCat.hom_ext (MonoidHom.ext fun a => congrArg Prod.fst (on₂ a)))
    (GrpCat.hom_ext (MonoidHom.ext fun a => congrArg Prod.snd (on₂ a)))).1 h
  have inj : Function.Injective m := (ConcreteCategory.bijective_of_isIso (GrpCat.ofHom m)).1
  have := free_infinite
  exact not_finite_iff_infinite.2 this (Finite.of_injective m inj)

abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The transposition `(1 2)`; the three points are `0, 1, 2` here. -/
abbrev τ : S₃ := Equiv.swap 0 1

/-- The inclusion of `{e, (1 2)}`. -/
abbrev incl : GrpCat.of (Subgroup.zpowers τ) ⟶ GrpCat.of S₃ :=
  GrpCat.ofHom (Subgroup.zpowers τ).subtype

theorem two_elements : (Subgroup.zpowers τ : Set S₃) = {1, τ} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    have sq : τ ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left; change τ ^ (2 * k) = 1; rw [zpow_mul, sq, one_zpow]
    · right; change τ ^ (2 * k + 1) = τ; rw [zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem incl_kernel : kernel.ι incl = 0 := by
  refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
  exact Subtype.ext (congrArg (fun t => GrpCat.Hom.hom t x) (kernel.condition incl))

/-- The conjugates of `(1 2)` generate `S₃`. -/
theorem conjugates : ∀ g : S₃, (∃ a, g = a * τ * a⁻¹) ∨ ∃ a b, g = a * τ * a⁻¹ * (b * τ * b⁻¹) := by
  decide

theorem incl_out {T : G} (t : GrpCat.of S₃ ⟶ T) (h : incl ≫ t = 0) : t = 0 := by
  have h₁ : t.hom τ = 1 :=
    congrArg (fun u => GrpCat.Hom.hom u (⟨τ, Subgroup.mem_zpowers τ⟩ : Subgroup.zpowers τ)) h
  have conj (a : S₃) : t.hom (a * τ * a⁻¹) = 1 := by
    refine (map_mul t.hom _ _).trans ?_
    rw [map_mul t.hom a τ, h₁, mul_one, map_inv, mul_inv_cancel]
  ext g
  change t.hom g = 1
  rcases conjugates g with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact conj a
  · refine (map_mul t.hom _ _).trans ?_
    rw [conj a, conj b, mul_one]

theorem incl_not_onto : ¬ Function.Surjective incl.hom := by
  intro h
  obtain ⟨x, hx⟩ := h (Equiv.swap 0 2 : S₃)
  have mem : (Equiv.swap 0 2 : S₃) ∈ (Subgroup.zpowers τ : Set S₃) := hx ▸ x.2
  rw [two_elements] at mem
  revert mem
  decide

theorem second_fails (h) (hh : Middle incl h) : ¬ IsIso h := fun iso => by
  have := (iso_iff_middle incl_kernel (incl_out _ (cokernel.condition _)) hh).2 iso
  exact incl_not_onto (ConcreteCategory.bijective_of_isIso incl).2

end Groups

/-- `x.cat.middle.add.solution`. (a) For abelian groups `c` is an isomorphism and the sum is
`x ↦ f(x) + g(x)`. (b) A functor between additive categories that keeps zero objects and products of
two objects keeps sums of arrows. (c) For groups (i) and (ii) both fail: (i) for a group `C` with two
elements, since `C * C` is infinite and `C × C` has four elements, and (ii) for the inclusion of
`{e, (1 2)}` in `S₃`, which has kernel `0` and cokernel `0` and is not surjective. -/
theorem solution :
    ((∀ A B : AddCommGrpCat.{u}, IsIso (compare A B)) ∧
      ∀ {X Y : AddCommGrpCat.{u}} (f g : X ⟶ Y) (x : X), (plus f g).hom x = f.hom x + g.hom x) ∧
    (∀ {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] [Preadditive A]
      [Preadditive B] [HasZeroObject A] [HasZeroObject B] [HasBinaryProducts A]
      [HasBinaryProducts B] (F : A ⥤ B) (_ : ∀ Z : A, IsZero Z → IsZero (F.obj Z))
      (_ : ∀ X Y : A, Nonempty (IsLimit (BinaryFan.mk (F.map (prod.fst : X ⨯ Y ⟶ X))
        (F.map (prod.snd : X ⨯ Y ⟶ Y))))) {X Y : A} (f g : X ⟶ Y),
      F.map (f + g) = F.map f + F.map g) ∧
    ((¬ ∀ A B : GrpCat.{0}, IsIso (compare A B)) ∧
      (¬ ∀ {X Y : GrpCat.{0}} (f : X ⟶ Y) h, Middle f h → IsIso h) ∧
      (Infinite (Monoid.Coprod Two Two) ∧ Nat.card (Two × Two) = 4 ∧
        ¬ IsIso (compare (GrpCat.of Two) (GrpCat.of Two))) ∧
      ((Subgroup.zpowers τ : Set S₃) = {1, τ} ∧ kernel.ι incl = 0 ∧ cokernel.π incl = 0 ∧
        ¬ Function.Surjective incl.hom ∧ ∀ h, Middle incl h → ¬ IsIso h)) := by
  refine ⟨⟨compare_iso, plus_apply⟩, fun F hz hp _ _ f g => additive F hz hp f g,
    fun h => first_fails (h _ _), fun h => ?_, ⟨free_infinite, ?_, first_fails⟩,
    two_elements, incl_kernel, incl_out _ (cokernel.condition _), incl_not_onto, second_fails⟩
  · obtain ⟨m, hm, -⟩ := middle incl
    exact second_fails m hm (h _ m hm)
  · rw [Nat.card_eq_fintype_card]; decide

end Arche.Lessons.Next.N6Middle.AdditionExercise
