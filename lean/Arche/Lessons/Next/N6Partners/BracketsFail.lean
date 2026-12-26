import Arche.Lessons.Next.N6Partners.Brackets
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Certificate for `cat.partners.false-brackets`. Vector spaces are compared by their dimension, groups by
the number of homomorphisms to the group with two elements. The failure of the exponentials follows from
`cat.partners.distributive`, as in the prose.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.BracketsFail

open CategoryTheory Arche.Lessons.Category.Universal Arche.Lessons.Category.ProductArrows
  Arche.Lessons.Category.Transposes Arche.Lessons.Category Brackets

universe v u

/-- The refuted claim: in a category with products and sums of any two objects, every arrow `d` that is
`i × 1` on the first part and `i' × 1` on the second is an isomorphism. -/
def Claim (C : Type u) [Category.{v} C] : Prop :=
  FiniteProducts.HasBinaryProducts C → FiniteProducts.HasBinaryCoproducts C →
    ∀ (c : Choice C) {A A' B S T : C} {i : A ⟶ S} {i' : A' ⟶ S} {j : c.prod A B ⟶ T}
      {j' : c.prod A' B ⟶ T}, Coproduct i i' → Coproduct j j' →
      ∀ d : T ⟶ c.prod S B, j ≫ d = cross c i B → j' ≫ d = cross c i' B → IsIso d

/-- Exponentials `K^B` exist for every `K`. No choice of products is made. -/
def AllPowers {C : Type u} [Category.{v} C] (B : C) : Prop :=
  ∀ K : C, ∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev

section General

variable {C : Type u} [Category.{v} C] (c : Choice C) {A A' B S T : C} {i : A ⟶ S} {i' : A' ⟶ S}
  {j : c.prod A B ⟶ T} {j' : c.prod A' B ⟶ T}

/-- If the two sides are not isomorphic, the claim is false. -/
theorem noClaim (hP : FiniteProducts.HasBinaryProducts C) (hC : FiniteProducts.HasBinaryCoproducts C)
    (hS : Coproduct i i') (hT : Coproduct j j') (no : IsEmpty (T ≅ c.prod S B)) : ¬ Claim C := by
  intro claim
  obtain ⟨d, ⟨h₁, h₂⟩, _⟩ := hT _ (cross c i B) (cross c i' B)
  have := claim hP hC c hS hT d h₁ h₂
  exact no.false (asIso d)

/-- Step 3. If the two sides are not isomorphic, some power `K^B` does not exist. -/
theorem noPowers (hS : Coproduct i i') (hT : Coproduct j j') (no : IsEmpty (T ≅ c.prod S B)) :
    ¬ AllPowers B := by
  intro all
  have hB : Powers c B := fun K => by
    obtain ⟨E, Q, q₁, q₂, ev, h⟩ := all K
    obtain ⟨_, _, _, hE⟩ := ofExponential c h
    exact ⟨E, _, hE⟩
  obtain ⟨⟨d, ⟨h₁, h₂⟩, _⟩, iso⟩ := distributive.1 c B hB hS hT
  have := iso d h₁ h₂
  exact no.false (asIso d)

end General

/-! ### Vector spaces -/

section Vector

variable (k : Type u) [Field k]

/-- Step 1. The direct sum is a product. -/
theorem vectorProduct (U W : ModuleCat.{u} k) :
    Product (P := ModuleCat.of k (U × W)) (ModuleCat.ofHom (LinearMap.fst k U W))
      (ModuleCat.ofHom (LinearMap.snd k U W)) := by
  intro S a b
  refine ⟨ModuleCat.ofHom (a.hom.prod b.hom), ⟨rfl, rfl⟩, ?_⟩
  rintro u ⟨rfl, rfl⟩
  rfl

/-- Step 1. The direct sum is a sum. -/
theorem vectorSum (U W : ModuleCat.{u} k) :
    Coproduct (P := ModuleCat.of k (U × W)) (ModuleCat.ofHom (LinearMap.inl k U W))
      (ModuleCat.ofHom (LinearMap.inr k U W)) := by
  intro S a b
  refine ⟨ModuleCat.ofHom (a.hom.coprod b.hom), ⟨?_, ?_⟩, ?_⟩
  · ext x
    change a.hom x + b.hom 0 = a.hom x
    rw [map_zero, add_zero]
  · ext y
    change a.hom 0 + b.hom y = b.hom y
    rw [map_zero, zero_add]
  · rintro u ⟨rfl, rfl⟩
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, y⟩ := (p : U × W)
    change u.hom (x, y) = u.hom (x, 0) + u.hom (0, y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

def vectorChoice : Choice (ModuleCat.{u} k) :=
  ⟨fun U W => ModuleCat.of k (U × W), _, _, vectorProduct k⟩

theorem dimensions : Module.finrank k ((k × k) × k) = 3 ∧ Module.finrank k ((k × k) × (k × k)) = 4 := by
  constructor <;> simp only [Module.finrank_prod, Module.finrank_self]

theorem vectorNo : IsEmpty (ModuleCat.of k ((k × k) × (k × k)) ≅ ModuleCat.of k ((k × k) × k)) := by
  refine ⟨fun e => ?_⟩
  have : Module.finrank k ((k × k) × (k × k)) = Module.finrank k ((k × k) × k) :=
    e.toLinearEquiv.finrank_eq
  rw [(dimensions k).1, (dimensions k).2] at this
  omega

end Vector

/-! ### Groups -/

/-- Step 2. The free product is a sum. -/
theorem groupSum (G H : GrpCat.{u}) :
    Coproduct (P := GrpCat.of (Monoid.Coprod G H)) (GrpCat.ofHom Monoid.Coprod.inl)
      (GrpCat.ofHom Monoid.Coprod.inr) := by
  intro S a b
  refine ⟨GrpCat.ofHom (Monoid.Coprod.lift a.hom b.hom), ⟨?_, ?_⟩, ?_⟩
  · exact GrpCat.hom_ext (Monoid.Coprod.lift_comp_inl a.hom b.hom)
  · exact GrpCat.hom_ext (Monoid.Coprod.lift_comp_inr a.hom b.hom)
  · rintro u ⟨rfl, rfl⟩
    apply GrpCat.hom_ext
    exact Monoid.Coprod.lift_unique rfl rfl

def groupChoice : Choice GrpCat.{u} := ⟨fun G H => GrpCat.of (G × H), _, _, TerminalFactors.groupProduct⟩

/-- The infinite cyclic group `ℤ`, written multiplicatively. -/
abbrev Z : Type := Multiplicative ℤ

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

theorem card_two : Nat.card Two = 2 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

/-- A homomorphism from a direct product to an abelian group is a pair of homomorphisms. -/
def productHoms (G H : Type) [Group G] [Group H] : (G × H →* Two) ≃ (G →* Two) × (H →* Two) where
  toFun f := (f.comp (MonoidHom.inl G H), f.comp (MonoidHom.inr G H))
  invFun p := p.1.coprod p.2
  left_inv f := MonoidHom.coprod_unique f
  right_inv _ := Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _)

/-- Step 2. A homomorphism from the first group is known from the values on three generators, and these
can be chosen freely. -/
def firstHoms : (Monoid.Coprod Z Z × Z →* Two) ≃ (Two × Two) × Two :=
  (productHoms _ _).trans <| Equiv.prodCongr
    (Monoid.Coprod.liftEquiv.symm.trans <| Equiv.prodCongr (zpowersHom Two).symm (zpowersHom Two).symm)
    (zpowersHom Two).symm

/-- Step 2. For the second group there are four generators. -/
def secondHoms : (Monoid.Coprod (Z × Z) (Z × Z) →* Two) ≃ (Two × Two) × (Two × Two) :=
  Monoid.Coprod.liftEquiv.symm.trans <| Equiv.prodCongr
    ((productHoms _ _).trans <| Equiv.prodCongr (zpowersHom Two).symm (zpowersHom Two).symm)
    ((productHoms _ _).trans <| Equiv.prodCongr (zpowersHom Two).symm (zpowersHom Two).symm)

theorem counts : Nat.card (Monoid.Coprod Z Z × Z →* Two) = 2 ^ 3 ∧
    Nat.card (Monoid.Coprod (Z × Z) (Z × Z) →* Two) = 2 ^ 4 := by
  rw [Nat.card_congr firstHoms, Nat.card_congr secondHoms]
  simp only [Nat.card_prod, card_two]
  norm_num

theorem groupNo : IsEmpty (GrpCat.of (Monoid.Coprod (Z × Z) (Z × Z)) ≅ GrpCat.of (Monoid.Coprod Z Z × Z)) := by
  refine ⟨fun e => ?_⟩
  have back (z) : e.inv.hom (e.hom.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  have out (z) : e.hom.hom (e.inv.hom z) = z := ConcreteCategory.congr_hom e.inv_hom_id z
  have same : (Monoid.Coprod (Z × Z) (Z × Z) →* Two) ≃ (Monoid.Coprod Z Z × Z →* Two) :=
    { toFun := fun f => f.comp e.inv.hom
      invFun := fun f => f.comp e.hom.hom
      left_inv := fun f => MonoidHom.ext fun z => congrArg f (back z)
      right_inv := fun f => MonoidHom.ext fun z => congrArg f (out z) }
  have := Nat.card_congr same
  rw [counts.1, counts.2] at this
  omega

/-- `cat.partners.false-brackets.witness`. Vector spaces over any field `k`: the direct sum is product
and sum, the two sides for `A = A' = B = k` have the dimensions 3 and 4, they are not isomorphic, the
claim is false, and some power `K^k` does not exist. Groups: the direct product is the product, the free
product is the sum, and the same follows for `A = A' = B = ℤ` from the numbers `2³` and `2⁴` of
homomorphisms to the group with two elements. -/
theorem falseBrackets :
    (∀ (k : Type u) [Field k],
      (∀ U W : ModuleCat.{u} k,
        Product (P := ModuleCat.of k (U × W)) (ModuleCat.ofHom (LinearMap.fst k U W))
          (ModuleCat.ofHom (LinearMap.snd k U W)) ∧
        Coproduct (P := ModuleCat.of k (U × W)) (ModuleCat.ofHom (LinearMap.inl k U W))
          (ModuleCat.ofHom (LinearMap.inr k U W))) ∧
      (Module.finrank k ((k × k) × k) = 3 ∧ Module.finrank k ((k × k) × (k × k)) = 4) ∧
      IsEmpty (ModuleCat.of k ((k × k) × (k × k)) ≅ ModuleCat.of k ((k × k) × k)) ∧
      ¬ Claim (ModuleCat.{u} k) ∧
      ∃ K : ModuleCat.{u} k, ¬ ∃ (E Q : ModuleCat.{u} k) (q₁ : Q ⟶ E) (q₂ : Q ⟶ ModuleCat.of k k)
        (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
    (∀ G H : GrpCat.{u},
      Product (P := GrpCat.of (G × H)) (GrpCat.ofHom (MonoidHom.fst G H))
        (GrpCat.ofHom (MonoidHom.snd G H)) ∧
      Coproduct (P := GrpCat.of (Monoid.Coprod G H)) (GrpCat.ofHom Monoid.Coprod.inl)
        (GrpCat.ofHom Monoid.Coprod.inr)) ∧
    (Nat.card (Monoid.Coprod Z Z × Z →* Two) = 2 ^ 3 ∧
      Nat.card (Monoid.Coprod (Z × Z) (Z × Z) →* Two) = 2 ^ 4) ∧
    IsEmpty (GrpCat.of (Monoid.Coprod (Z × Z) (Z × Z)) ≅ GrpCat.of (Monoid.Coprod Z Z × Z)) ∧
    ¬ Claim GrpCat.{0} ∧
    ∃ K : GrpCat.{0}, ¬ ∃ (E Q : GrpCat.{0}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ GrpCat.of Z) (ev : Q ⟶ K),
      Exponential q₁ q₂ ev := by
  refine ⟨fun k _ => ⟨fun U W => ⟨vectorProduct k U W, vectorSum k U W⟩, dimensions k, vectorNo k, ?_,
    ?_⟩, fun G H => ⟨TerminalFactors.groupProduct G H, groupSum G H⟩, counts, groupNo, ?_, ?_⟩
  · exact noClaim (vectorChoice k) (B := ModuleCat.of k k) (fun U W => ⟨_, _, _, vectorProduct k U W⟩)
      (fun U W => ⟨_, _, _, vectorSum k U W⟩) (vectorSum k (ModuleCat.of k k) (ModuleCat.of k k))
      (vectorSum k (ModuleCat.of k (k × k)) (ModuleCat.of k (k × k))) (vectorNo k)
  · exact not_forall.mp (noPowers (vectorChoice k) (B := ModuleCat.of k k) (vectorSum k (ModuleCat.of k k) (ModuleCat.of k k))
      (vectorSum k (ModuleCat.of k (k × k)) (ModuleCat.of k (k × k))) (vectorNo k))
  · exact noClaim groupChoice (B := GrpCat.of Z) (fun G H => ⟨_, _, _, TerminalFactors.groupProduct G H⟩)
      (fun G H => ⟨_, _, _, groupSum G H⟩) (groupSum (GrpCat.of Z) (GrpCat.of Z))
      (groupSum (GrpCat.of (Z × Z)) (GrpCat.of (Z × Z))) groupNo
  · exact not_forall.mp (noPowers groupChoice (B := GrpCat.of Z) (groupSum (GrpCat.of Z) (GrpCat.of Z))
      (groupSum (GrpCat.of (Z × Z)) (GrpCat.of (Z × Z))) groupNo)

end Arche.Lessons.Next.N6Partners.BracketsFail
