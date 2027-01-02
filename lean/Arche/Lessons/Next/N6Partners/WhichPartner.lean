import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Adjoints of `S ↦ S + B`, `S ↦ S × B` and `S ↦ S ^ B` on sets, and two functors with equally many
arrows that are not adjoint. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.WhichPartner

open CategoryTheory Limits

universe u

/-- `S ↦ S + B`. -/
@[simps] def plus (B : Type u) : Type u ⥤ Type u where
  obj S := S ⊕ B
  map f := ↾Sum.map f id
  map_id S := by ext x; cases x <;> rfl
  map_comp f g := by ext x; cases x <;> rfl

/-- `S ↦ S × B`. -/
@[simps] def times (B : Type u) : Type u ⥤ Type u where
  obj S := S × B
  map f := ↾fun x => (f x.1, x.2)

/-- `S ↦ S ^ B`. -/
@[simps] def power (B : Type u) : Type u ⥤ Type u where
  obj S := B → S
  map f := ↾fun h b => f (h b)

/-- A functor with a left adjoint keeps limits, so it sends a point to a point. -/
theorem point_to_point (F : Type u ⥤ Type u) [F.IsRightAdjoint] :
    Nonempty (Unique (F.obj PUnit)) :=
  ⟨Types.isTerminalEquivUnique _ (Types.isTerminalPUnit.isTerminalObj F)⟩

/-- A functor with a right adjoint keeps colimits, so it sends the empty set to itself. -/
theorem empty_to_empty (F : Type u ⥤ Type u) [F.IsLeftAdjoint] : IsEmpty (F.obj PEmpty) :=
  (Types.initial_iff_empty _).1 ⟨((Types.initial_iff_empty PEmpty).2 inferInstance).some.isInitialObj F⟩

/-- Step 1. For empty `B` the functor `S ↦ S + B` is the identity, up to isomorphism. -/
def plus_empty (B : Type u) [IsEmpty B] : 𝟭 (Type u) ≅ plus B :=
  NatIso.ofComponents (fun S => (Equiv.sumEmpty S B).symm.toIso) (fun _ => rfl)

/-- Step 2. If `B` has one element, then `S ↦ S × B` is the identity, up to isomorphism. -/
def times_one (B : Type u) [Unique B] : 𝟭 (Type u) ≅ times B :=
  NatIso.ofComponents (fun S => (Equiv.prodUnique S B).symm.toIso) (fun _ => rfl)

/-- Step 3. If `B` has one element, then `S ↦ S ^ B` is the identity, up to isomorphism. -/
def power_one (B : Type u) [Unique B] : 𝟭 (Type u) ≅ power B :=
  NatIso.ofComponents (fun S => (Equiv.funUnique B S).symm.toIso) (fun _ => rfl)

/-- Steps 2 and 3. A map of two variables is a map to a set of maps, naturally. -/
def times_power (B : Type u) : times B ⊣ power B := Adjunction.mkOfHomEquiv
  { homEquiv := fun _ _ =>
      ⟨fun f => ↾fun a b => f (a, b), fun g => ↾fun x => g x.1 x.2, fun _ => rfl, fun _ => rfl⟩
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := fun _ _ => rfl }

theorem both_of_identity {F : Type u ⥤ Type u} (i : 𝟭 (Type u) ≅ F) :
    F.IsRightAdjoint ∧ F.IsLeftAdjoint :=
  ⟨(Adjunction.id.ofNatIsoRight i).isRightAdjoint, (Adjunction.id.ofNatIsoLeft i).isLeftAdjoint⟩

/-- Step 1. -/
theorem plus_partners (B : Type u) :
    ((plus B).IsRightAdjoint ↔ IsEmpty B) ∧ ((plus B).IsLeftAdjoint ↔ IsEmpty B) := by
  refine ⟨⟨fun _ => ⟨fun b => ?_⟩, fun _ => (both_of_identity (plus_empty B)).1⟩,
    ⟨fun _ => ⟨fun b => ?_⟩, fun _ => (both_of_identity (plus_empty B)).2⟩⟩
  · obtain ⟨h⟩ := point_to_point (plus B)
    have : (Sum.inl ⟨⟩ : PUnit ⊕ B) = Sum.inr b := h.instSubsingleton.elim _ _
    cases this
  · exact (empty_to_empty (plus B)).false (Sum.inr b)

/-- Step 2. -/
theorem times_partners (B : Type u) :
    (times B).IsLeftAdjoint ∧ ((times B).IsRightAdjoint ↔ Nonempty (Unique B)) := by
  refine ⟨(times_power B).isLeftAdjoint, fun _ => ?_, fun ⟨_⟩ => (both_of_identity (times_one B)).1⟩
  obtain ⟨h⟩ := point_to_point (times B)
  exact ⟨⟨⟨h.default.2⟩, fun b => congrArg Prod.snd (h.uniq (⟨⟩, b))⟩⟩

/-- The sum of two sets with one point, as a colimit. -/
theorem points_sum : Nonempty (IsColimit (BinaryCofan.mk
    (↾(Sum.inl : PUnit.{u + 1} → PUnit.{u + 1} ⊕ PUnit.{u + 1})) (↾Sum.inr))) :=
  ⟨Types.binaryCoproductColimit _ _⟩

/-- Step 3. If `B` has two different elements, then the sum of two points is not kept. -/
theorem power_two (B : Type u) (b c : B) (ne : b ≠ c) : ¬ (power B).IsLeftAdjoint := by
  classical
  intro _
  obtain ⟨s⟩ := points_sum.{u}
  have sum := mapIsColimitOfPreservesOfIsColimit (power B) _ _ s
  have cover := ((Types.binaryCofan_isColimit_iff _).1 ⟨sum⟩).2.2.sup_eq_top
  -- a function that is not constant
  let g : B → PUnit.{u + 1} ⊕ PUnit.{u + 1} := fun x => if x = b then Sum.inl ⟨⟩ else Sum.inr ⟨⟩
  have gb : g b = Sum.inl ⟨⟩ := ite_eq_left rfl
  have gc : g c = Sum.inr ⟨⟩ := ite_eq_right ne.symm
  -- the elements of the sum go to the two constant functions
  rcases (Set.eq_univ_iff_forall.1 cover) g with ⟨h, e⟩ | ⟨h, e⟩
  · have : Sum.inl (h c) = g c := congrFun e c
    rw [gc] at this
    cases this
  · have : Sum.inr (h b) = g b := congrFun e b
    rw [gb] at this
    cases this

theorem power_partners (B : Type u) :
    (power B).IsRightAdjoint ∧ ((power B).IsLeftAdjoint ↔ Nonempty (Unique B)) := by
  refine ⟨(times_power B).isRightAdjoint, fun h => ?_, fun ⟨_⟩ => (both_of_identity (power_one B)).2⟩
  have some : Nonempty B := by
    by_contra no
    have := not_nonempty_iff.1 no
    exact (empty_to_empty (power B)).false (fun b : B => (this.false b).elim)
  obtain ⟨b⟩ := some
  exact ⟨⟨⟨b⟩, fun c => by_contra fun ne => power_two B c b ne h⟩⟩

/-- `x.cat.partners.which.solution`. (a) `S + B` has a left adjoint only for empty `B`, and a right
adjoint only for empty `B`. (b) `S × B` always has a right adjoint, namely `S ^ B`, and a left
adjoint only if `B` has exactly one element. (c) `S ^ B` always has a left adjoint, namely `S × B`,
and a right adjoint only if `B` has exactly one element. "Only" is an equivalence throughout. -/
theorem which (B : Type u) :
    (((∃ L, Nonempty (L ⊣ plus B)) ↔ IsEmpty B) ∧ ((∃ R, Nonempty (plus B ⊣ R)) ↔ IsEmpty B)) ∧
    (Nonempty (times B ⊣ power B) ∧ ((∃ L, Nonempty (L ⊣ times B)) ↔ Nonempty (Unique B))) ∧
    ((∃ R, Nonempty (power B ⊣ R)) ↔ Nonempty (Unique B)) := by
  have l : ∀ F : Type u ⥤ Type u, (∃ L, Nonempty (L ⊣ F)) ↔ F.IsRightAdjoint :=
    fun F => ⟨fun h => ⟨h⟩, fun h => h.1⟩
  have r : ∀ F : Type u ⥤ Type u, (∃ R, Nonempty (F ⊣ R)) ↔ F.IsLeftAdjoint :=
    fun F => ⟨fun h => ⟨h⟩, fun h => h.1⟩
  simp only [l, r]
  exact ⟨plus_partners B, ⟨⟨times_power B⟩, (times_partners B).2⟩, (power_partners B).2⟩

/-! Two functors with equally many arrows that are not adjoint. -/

/-- The category with one object and two arrows `1` and `t`, where `t ∘ t = 1`. -/
abbrev Sym : Type := SingleObj (Multiplicative (ZMod 2))

def star : Sym := SingleObj.star _

/-- The arrow `t`. -/
def t : star ⟶ star := (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

theorem t_ne : t ≠ 𝟙 star := by
  change (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1
  decide

theorem t_t : t ≫ t = 𝟙 star := by
  have h : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
    decide
  exact h

theorem two_arrows (A B : Sym) : Nat.card (A ⟶ B) = 2 := by
  change Nat.card (ZMod 2) = 2
  exact Nat.card_zmod 2

/-- `F` sends both arrows to `1`. -/
def F : Sym ⥤ Sym where
  obj _ := star
  map _ := 𝟙 star

/-- Step 2. No bijections are natural in the first variable, even for the arrow `t` alone. -/
theorem not_natural (φ : (F.obj star ⟶ star) ≃ (star ⟶ (𝟭 Sym).obj star))
    (nat : ∀ d, φ (F.map t ≫ d) = t ≫ φ d) : False := by
  have one : F.map t ≫ 𝟙 star = 𝟙 star := Category.id_comp (𝟙 star)
  have h : φ (𝟙 star) = t ≫ φ (𝟙 star) := (congrArg φ one).symm.trans (nat (𝟙 star))
  have k : t ≫ φ (𝟙 star) = 𝟙 star ≫ φ (𝟙 star) := h.symm.trans (Category.id_comp _).symm
  exact t_ne ((cancel_mono (φ (𝟙 star))).1 k)

/-- `cat.partners.false-counts.witness`. On the category with one object and the arrows `1` and `t`,
the functor that sends both arrows to `1` and the identity functor have equally many arrows on both
sides, namely two, and they are not adjoint. So the claim is false. -/
theorem false_counts :
    ((∀ A B : Sym, Nat.card (F.obj A ⟶ B) = 2 ∧ Nat.card (A ⟶ (𝟭 Sym).obj B) = 2) ∧
      IsEmpty (F ⊣ 𝟭 Sym)) ∧
    ¬ ∀ (C D : Type) [Category.{0} C] [Category.{0} D] (F : C ⥤ D) (G : D ⥤ C),
      (∀ A B, Nonempty ((F.obj A ⟶ B) ≃ (A ⟶ G.obj B))) → Nonempty (F ⊣ G) := by
  have no : IsEmpty (F ⊣ 𝟭 Sym) :=
    ⟨fun adj => not_natural (adj.homEquiv star star) fun d => adj.homEquiv_naturality_left t d⟩
  refine ⟨⟨fun _ _ => ⟨two_arrows _ _, two_arrows _ _⟩, no⟩, fun claim => ?_⟩
  obtain ⟨adj⟩ := claim Sym Sym F (𝟭 Sym) fun _ _ => ⟨Equiv.refl (Multiplicative (ZMod 2))⟩
  exact no.false adj

end Arche.Lessons.Next.N6Partners.WhichPartner
