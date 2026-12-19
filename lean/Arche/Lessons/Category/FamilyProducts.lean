import Arche.Lessons.Category.InternalGroups
import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.SetTheory.Ordinal.Family

/-!
Certificates for products of families (issue 497). In Lean, `f ≫ g` is the prose `g ∘ f`.
A product of a family is `Universal.FamilyProduct`. The index type may lie in any universe, so it may
be larger than every object. "In bijection with a set of the universe" is `Small.{u}`.
Mathlib's limits and its ready-made homomorphisms into products are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FamilyProducts

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal

universe v u w t s

section General

variable {C : Type u} [Category.{v} C] {J : Type w} {X : J → C} {P Q : C}

/-- cat.families.product, the case of two indices. -/
theorem twoIndices {A B P : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) :
    FamilyProduct (I := Bool) (X := fun j => cond j A B)
      (fun j => match j with | true => p₁ | false => p₂) ↔ Binary p₁ p₂ := by
  constructor
  · intro h S a b
    obtain ⟨u, hu, only⟩ := h S (fun j => match j with | true => a | false => b)
    exact ⟨u, ⟨hu true, hu false⟩, fun z hz => only z (fun j => match j with
      | true => hz.1 | false => hz.2)⟩
  · intro h S a
    obtain ⟨u, hu, only⟩ := h S (a true) (a false)
    exact ⟨u, (fun j => match j with | true => hu.1 | false => hu.2),
      fun z hz => only z ⟨hz true, hz false⟩⟩

/-- cat.families.product, the case of no index. -/
theorem noIndex {T : C} (X : PEmpty.{w+1} → C) (p : ∀ j, T ⟶ X j) :
    FamilyProduct p ↔ Terminal T := by
  constructor
  · intro h S
    obtain ⟨f, _, only⟩ := h S (fun j => j.elim)
    exact ⟨f, fun g => only g (fun j => j.elim)⟩
  · intro h S a
    obtain ⟨f, only⟩ := h S
    exact ⟨f, fun j => j.elim, fun g _ => only g⟩

/-- cat.families.product, the case of a single index. -/
theorem oneIndex (A : C) : FamilyProduct (I := PUnit.{w+1}) (X := fun _ => A) (fun _ => 𝟙 A) :=
  fun _ a => ⟨a .unit, fun _ => Category.comp_id _,
    fun g hg => (Category.comp_id g).symm.trans (hg .unit)⟩

/-- cat.families.comparison.proof. The index type has any size. -/
theorem comparison {p : ∀ j, P ⟶ X j} {q : ∀ j, Q ⟶ X j}
    (hP : FamilyProduct p) (hQ : FamilyProduct q) :
    ∃! f : P ≅ Q, ∀ j, f.hom ≫ q j = p j := by
  -- Step 1. A self-map that keeps all projections is the identity.
  have stayP (r : P ⟶ P) (h : ∀ j, r ≫ p j = p j) : r = 𝟙 P :=
    (hP P p).unique h (fun j => Category.id_comp (p j))
  have stayQ (r : Q ⟶ Q) (h : ∀ j, r ≫ q j = q j) : r = 𝟙 Q :=
    (hQ Q q).unique h (fun j => Category.id_comp (q j))
  -- Step 2. One arrow each way.
  obtain ⟨f, hf, only⟩ := hQ P p
  obtain ⟨g, hg, _⟩ := hP Q q
  -- Step 3. Both round trips.
  have homeP : f ≫ g = 𝟙 P := stayP _ fun j => by rw [Category.assoc, hg, hf]
  have homeQ : g ≫ f = 𝟙 Q := stayQ _ fun j => by rw [Category.assoc, hf, hg]
  exact ⟨⟨f, g, homeP, homeQ⟩, hf, fun f' h => Iso.ext (only f'.hom h)⟩

/-- Renaming the indices by a bijection keeps the product property. -/
theorem reindex {I : Type t} (e : J ≃ I) {p : ∀ i, P ⟶ X (e.symm i)} (h : FamilyProduct p) :
    ∃ p' : ∀ j, P ⟶ X j, FamilyProduct p' := by
  have e' (j : J) : e.symm (e j) = j := e.symm_apply_apply j
  refine ⟨fun j => p (e j) ≫ eqToHom (congrArg X (e' j)), ?_⟩
  intro S a
  obtain ⟨z, hz, only⟩ := h S (fun i => a (e.symm i))
  have slide {i j : J} (same : i = j) : a i ≫ eqToHom (congrArg X same) = a j := by
    subst same
    exact Category.comp_id _
  refine ⟨z, fun j => ?_, fun y hy => only y fun i => ?_⟩
  · rw [← Category.assoc, hz, slide (e' j)]
  · have shift {i i' : I} (same : i' = i) :
        p i' ≫ eqToHom (congrArg (fun k => X (e.symm k)) same) = p i := by
      subst same
      exact Category.comp_id _
    calc
      y ≫ p i = y ≫ p (e (e.symm i)) ≫ eqToHom (congrArg X (e' (e.symm i))) := by
        rw [shift (e.apply_symm_apply i)]
      _ = a (e.symm i) := hy (e.symm i)

end General

/-- cat.families.small. Every family whose index type is in bijection with one in the universe `w`
has a product. -/
def HasSmallProducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type t) [Small.{w} J] (X : J → C), ∃ (P : C) (p : ∀ j, P ⟶ X j), FamilyProduct p

/-- It is enough to treat index types in the universe itself. -/
theorem hasSmallProducts_of {C : Type u} [Category.{v} C]
    (h : ∀ (J : Type w) (X : J → C), ∃ (P : C) (p : ∀ j, P ⟶ X j), FamilyProduct p) :
    HasSmallProducts.{v, u, w, t} C := by
  intro J _ X
  obtain ⟨P, p, hp⟩ := h (Shrink.{w} J) (fun i => X ((equivShrink J).symm i))
  exact ⟨P, reindex (equivShrink J) hp⟩

/-! ### Sets -/

/-- cat.families.sets.proof, for functions between sets of any sizes. -/
theorem setPairing {J : Type w} {X : J → Type v} {S : Type s} (a : ∀ j, S → X j) :
    ∃! z : S → ∀ j, X j, ∀ k, (fun f : ∀ j, X j => f k) ∘ z = a k := by
  -- Existence. List the values.
  refine ⟨fun s j => a j s, fun k => funext fun s => rfl, ?_⟩
  -- Uniqueness. Two families with the same members are equal.
  intro y hy
  funext s
  have members (k : J) : y s k = a k s := congrFun (hy k) s
  exact funext members

/-- cat.families.sets.proof. The Cartesian product is a product in the category of sets. -/
theorem setProduct {J : Type u} (X : J → Type u) :
    FamilyProduct (C := Type u) (P := ∀ j, X j) (fun k => ↾(fun f : ∀ j, X j => f k)) := by
  intro S a
  obtain ⟨z, hz, only⟩ := setPairing (fun j => (a j : S → X j))
  refine ⟨↾z, fun k => ?_, fun y hy => ?_⟩
  · apply ConcreteCategory.hom_ext
    exact congrFun (hz k)
  · apply ConcreteCategory.hom_ext
    exact congrFun (only y fun k => funext (types_congr_hom (hy k)))

/-- cat.families.sets. All small products of sets exist, with the stated pairing. An empty factor
makes the Cartesian product empty, and without indices it has one element. -/
theorem sets :
    HasSmallProducts.{u, u+1, u, t} (Type u) ∧
    (∀ {J : Type u} (X : J → Type u), FamilyProduct (C := Type u) (P := ∀ j, X j)
      (fun k => ↾(fun f : ∀ j, X j => f k))) ∧
    (∀ {J : Type u} (X : J → Type u) (k : J), IsEmpty (X k) → IsEmpty (∀ j, X j)) ∧
    (∀ {J : Type u} (X : J → Type u), IsEmpty J → ∃! _ : ∀ j, X j, True) :=
  ⟨hasSmallProducts_of fun _ X => ⟨_, _, setProduct X⟩, setProduct,
    fun _ k h => ⟨fun f => h.false (f k)⟩,
    fun _ h => ⟨fun j => (h.false j).elim, trivial, fun _ _ => funext fun j => (h.false j).elim⟩⟩

/-! ### The limit on size -/

section Size

variable {J : Type w} (X : J → Type u)

/-- The indices of the factors with at least two members. -/
abbrev Spread : Type w := {j : J // ∃ a b : X j, a ≠ b}

/-- cat.families.size-limit.proof, clause 1. -/
theorem emptyFactor (k : J) (hk : IsEmpty (X k)) :
    FamilyProduct (C := Type u) (P := PEmpty.{u+1}) (X := X) (fun _ => ↾PEmpty.elim) := by
  intro S a
  have none : IsEmpty S := ⟨fun s => hk.false (a k s)⟩
  refine ⟨↾(fun s => (none.false s).elim), fun j => ?_, fun z _ => ?_⟩
  · apply ConcreteCategory.hom_ext
    exact fun s => (none.false s).elim
  · apply ConcreteCategory.hom_ext
    exact fun s => (none.false s).elim

/-- cat.families.size-limit.proof, clause 2, if `K` is a set. The product over `K` serves the whole
family. The other projections are constant. -/
theorem fromSmall (x : ∀ j, X j) [Small.{u} (Spread X)] :
    ∃ (P : Type u) (p : ∀ j, P ⟶ X j), FamilyProduct (C := Type u) p := by
  classical
  -- The product over K.
  obtain ⟨P, p, hp⟩ := sets.1 (Spread X) (fun k => X k.1)
  -- Outside K the given member is the only one.
  have only (j : J) (hj : ¬ ∃ a b : X j, a ≠ b) (y : X j) : y = x j :=
    Classical.byContradiction fun ne => hj ⟨y, x j, ne⟩
  refine ⟨P, fun j => if hj : ∃ a b : X j, a ≠ b then p ⟨j, hj⟩ else ↾(fun _ => x j), ?_⟩
  intro S a
  obtain ⟨z, hz, unique⟩ := hp S (fun k => a k.1)
  refine ⟨z, fun j => ?_, fun y hy => unique y fun k => ?_⟩
  · by_cases hj : ∃ a b : X j, a ≠ b
    · simp only [dite_eq_left hj]
      exact hz ⟨j, hj⟩
    · -- Both sides are constant.
      apply ConcreteCategory.hom_ext
      intro s
      exact (only j hj _).trans (only j hj _).symm
  · have := hy k.1
    simp only [dite_eq_left k.2] at this
    exact this

/-- cat.families.size-limit.proof, clause 2, if a product exists. -/
theorem toSmall (x : ∀ j, X j) {P : Type u} (p : ∀ j, P ⟶ X j)
    (hp : FamilyProduct (C := Type u) p) : Small.{u} (Spread X) := by
  classical
  -- Test with a one-element set.
  have test (y : ∀ j, X j) : ∃ r : P, ∀ j, p j r = y j := by
    obtain ⟨z, hz, _⟩ := hp PUnit.{u+1} (fun j => ↾(fun _ => y j))
    exact ⟨z .unit, fun j => types_congr_hom (hz j) .unit⟩
  -- Step 1. A point of P.
  obtain ⟨r, hr⟩ := test x
  -- Step 2. Move one coordinate.
  have move (k : Spread X) : ∃ q : P, (∀ j, j ≠ k.1 → p j q = p j r) ∧ p k.1 q ≠ p k.1 r := by
    have other : ∃ y : X k.1, y ≠ x k.1 := by
      obtain ⟨a, b, ne⟩ := k.2
      by_cases ha : a = x k.1
      · exact ⟨b, fun hb => ne (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    obtain ⟨y, hy⟩ := other
    obtain ⟨q, hq⟩ := test (Function.update x k.1 y)
    refine ⟨q, fun j hj => ?_, ?_⟩
    · rw [hq, hr, Function.update_of_ne hj]
    · rw [hq, hr, Function.update_self]
      exact hy
  -- Step 3. Different indices divide P differently.
  let E : Spread X → Set (P × P) := fun j => {pair | p j.1 pair.1 = p j.1 pair.2}
  have separate (j k : Spread X) (ne : j ≠ k) : E j ≠ E k := by
    obtain ⟨q, same, differ⟩ := move k
    have inside : (r, q) ∈ E j := (same j.1 fun h => ne (Subtype.ext h)).symm
    have outside : (r, q) ∉ E k := fun h => differ h.symm
    intro equal
    exact outside (equal ▸ inside)
  -- Step 4. K injects into the set of subsets of P × P.
  have injective : Function.Injective E := fun j k equal =>
    Classical.byContradiction fun ne => separate j k ne equal
  exact small_of_injective injective

end Size

/-- cat.families.size-limit.proof. Both clauses, the remark on choice, and the two families indexed
by all ordinals of the universe. -/
theorem sizeLimit :
    (∀ {J : Type w} (X : J → Type u) (k : J), IsEmpty (X k) →
      FamilyProduct (C := Type u) (P := PEmpty.{u+1}) (X := X) (fun _ => ↾PEmpty.elim)) ∧
    (∀ {J : Type w} (X : J → Type u) (_ : ∀ j, X j),
      (∃ (P : Type u) (p : ∀ j, P ⟶ X j), FamilyProduct (C := Type u) p) ↔
        Small.{u} (Spread X)) ∧
    (∀ {J : Type w} (X : J → Type u), (∀ j, Nonempty (X j)) → Nonempty (∀ j, X j)) ∧
    (¬ ∃ (P : Type u) (p : ∀ _ : Ordinal.{u}, P ⟶ ULift.{u} Bool),
      FamilyProduct (C := Type u) p) ∧
    FamilyProduct (C := Type u) (I := Ordinal.{u}) (X := fun _ => PUnit.{u+1}) (P := PUnit.{u+1})
      (fun _ => ↾(fun _ => .unit)) := by
  have two {J : Type _} (X : J → Type u) (x : ∀ j, X j) :
      (∃ (P : Type u) (p : ∀ j, P ⟶ X j), FamilyProduct (C := Type u) p) ↔
        Small.{u} (Spread X) :=
    ⟨fun ⟨_, p, hp⟩ => toSmall X x p hp, fun h => fromSmall X x⟩
  refine ⟨fun X k hk => emptyFactor X k hk, two, fun X h => ⟨fun j => (h j).some⟩, ?_, ?_⟩
  · -- Every factor is {0, 1}. Then K contains all ordinals.
    intro product
    obtain ⟨_, p, hp⟩ := product
    have small : Small.{u} (Spread fun _ : Ordinal.{u} => ULift.{u} Bool) :=
      toSmall (fun _ : Ordinal.{u} => ULift.{u} Bool) (fun _ => ⟨false⟩) p hp
    have spread (_ : Ordinal.{u}) : ∃ a b : ULift.{u} Bool, a ≠ b :=
      ⟨⟨false⟩, ⟨true⟩, fun h => Bool.noConfusion (congrArg ULift.down h)⟩
    have all : Small.{u} Ordinal.{u} :=
      small_of_injective (f := fun o : Ordinal.{u} =>
        (⟨o, spread o⟩ : Spread fun _ : Ordinal.{u} => ULift.{u} Bool))
        fun _ _ h => congrArg Subtype.val h
    exact not_small_ordinal.{u} all
  · -- Every factor is {0}. The one-element set is a product.
    intro S a
    exact ⟨↾(fun _ => .unit), fun _ => rfl, fun _ _ => rfl⟩

/-! ### Rings and spaces -/

/-- cat.families.rings-and-spaces.proof, step 1. Every ring law holds at each index. -/
@[reducible] def productRing {J : Type w} (R : J → Type v) [∀ j, Ring (R j)] : Ring (∀ j, R j) :=
  letI : Add (∀ j, R j) := ⟨fun f g j => f j + g j⟩
  letI : Mul (∀ j, R j) := ⟨fun f g j => f j * g j⟩
  letI : Neg (∀ j, R j) := ⟨fun f j => -f j⟩
  letI : Zero (∀ j, R j) := ⟨fun _ => 0⟩
  letI : One (∀ j, R j) := ⟨fun _ => 1⟩
  Ring.ofMinimalAxioms
    (fun f g h => funext fun j => add_assoc (f j) (g j) (h j))
    (fun f => funext fun j => zero_add (f j))
    (fun f => funext fun j => neg_add_cancel (f j))
    (fun f g h => funext fun j => mul_assoc (f j) (g j) (h j))
    (fun f => funext fun j => one_mul (f j))
    (fun f => funext fun j => mul_one (f j))
    (fun f g h => funext fun j => mul_add (f j) (g j) (h j))
    (fun f g h => funext fun j => add_mul (f j) (g j) (h j))

/-- Step 2. The projections are homomorphisms. -/
def ringProjection {J : Type w} (R : J → Type v) [∀ j, Ring (R j)] (k : J) :
    letI := productRing R; (∀ j, R j) →+* R k :=
  letI := productRing R
  { toFun := fun f => f k
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

/-- Steps 1 to 3, for rings and index sets of any sizes. -/
theorem ringPairing {J : Type w} (R : J → Type v) [∀ j, Ring (R j)] {S : Type s} [Ring S]
    (a : ∀ j, S →+* R j) :
    letI := productRing R
    ∃! z : S →+* (∀ j, R j), ∀ k, (ringProjection R k).comp z = a k := by
  let _ := productRing R
  -- The candidate, and that there is no other.
  obtain ⟨z, hz, only⟩ := setPairing (fun j => (a j : S → R j))
  have value (s : S) (j : J) : z s j = a j s := congrFun (hz j) s
  -- Step 3. The candidate is a homomorphism, checked at each index.
  let φ : S →+* (∀ j, R j) :=
    { toFun := z
      map_one' := funext fun j => (value 1 j).trans (a j).map_one
      map_mul' := fun x y => funext fun j => by
        change z (x * y) j = z x j * z y j
        rw [value, value, value, (a j).map_mul]
      map_zero' := funext fun j => (value 0 j).trans (a j).map_zero
      map_add' := fun x y => funext fun j => by
        change z (x + y) j = z x j + z y j
        rw [value, value, value, (a j).map_add] }
  refine ⟨φ, fun k => RingHom.ext fun x => value x k, fun y hy => ?_⟩
  have same := only y fun k => funext fun x => congrArg (fun h : S →+* R k => h x) (hy k)
  exact RingHom.ext (congrFun same)

/-- The ring product is a product in the category of rings. -/
theorem ringProduct {J : Type u} (R : J → RingCat.{u}) :
    letI := productRing fun j => R j
    FamilyProduct (C := RingCat.{u}) (P := RingCat.of (∀ j, R j)) (X := R)
      (fun k => RingCat.ofHom (ringProjection (fun j => R j) k)) := by
  let _ := productRing fun j => R j
  intro S a
  obtain ⟨z, hz, only⟩ := ringPairing (fun j => R j) (fun j => (a j).hom)
  refine ⟨RingCat.ofHom z, fun k => RingCat.hom_ext (hz k), fun y hy => ?_⟩
  exact RingCat.hom_ext (only y.hom fun k => congrArg RingCat.Hom.hom (hy k))

/-- Step 4, for spaces and index sets of any sizes. The coordinate test is quoted from Mathlib. -/
theorem spacePairing {J : Type w} (X : J → Type v) [∀ j, TopologicalSpace (X j)]
    {S : Type s} [TopologicalSpace S] (a : ∀ j, S → X j) (ha : ∀ j, Continuous (a j)) :
    (∀ k, Continuous fun f : ∀ j, X j => f k) ∧
    ∃! z : S → ∀ j, X j, Continuous z ∧ ∀ k, (fun f : ∀ j, X j => f k) ∘ z = a k := by
  -- The coordinates of the identity are the projections.
  have projections : ∀ k, Continuous fun f : ∀ j, X j => f k :=
    continuous_pi_iff.mp continuous_id
  obtain ⟨z, hz, only⟩ := setPairing a
  -- The coordinates of the candidate are the given maps.
  have candidate : Continuous z := continuous_pi_iff.mpr fun j => by
    have : (fun s => z s j) = a j := hz j
    rw [this]
    exact ha j
  exact ⟨projections, z, ⟨candidate, hz⟩, fun y hy => only y hy.2⟩

/-- The product space is a product in the category of spaces. -/
theorem spaceProduct {J : Type u} (X : J → TopCat.{u}) :
    FamilyProduct (C := TopCat.{u}) (P := TopCat.of (∀ j, X j)) (X := X)
      (fun k => TopCat.ofHom ⟨fun f => f k, continuous_pi_iff.mp continuous_id k⟩) := by
  intro S a
  obtain ⟨_, z, ⟨hz, values⟩, only⟩ :=
    spacePairing (fun j => X j) (fun j => (a j : S → X j)) (fun j => (a j).hom.continuous)
  refine ⟨TopCat.ofHom ⟨z, hz⟩, fun k => TopCat.ext (congrFun (values k)), fun y hy => ?_⟩
  exact TopCat.ext (congrFun (only y ⟨y.hom.continuous, fun k => funext fun s =>
    congrArg (fun h : S ⟶ X k => h s) (hy k)⟩))

/-- cat.families.rings-and-spaces.proof. Both categories have all small products, with the Cartesian
product as underlying set, and commutativity passes to the product. -/
theorem ringsAndSpaces :
    (∀ {J : Type u} (R : J → RingCat.{u}),
      letI := productRing fun j => R j
      FamilyProduct (C := RingCat.{u}) (P := RingCat.of (∀ j, R j)) (X := R)
        (fun k => RingCat.ofHom (ringProjection (fun j => R j) k))) ∧
    (∀ {J : Type w} (R : J → Type v) [∀ j, Ring (R j)], (∀ j (x y : R j), x * y = y * x) →
      letI := productRing R
      ∀ f g : ∀ j, R j, f * g = g * f) ∧
    (∀ {J : Type u} (X : J → TopCat.{u}),
      FamilyProduct (C := TopCat.{u}) (P := TopCat.of (∀ j, X j)) (X := X)
        (fun k => TopCat.ofHom ⟨fun f => f k, continuous_pi_iff.mp continuous_id k⟩)) ∧
    HasSmallProducts.{u, u+1, u, t} RingCat.{u} ∧ HasSmallProducts.{u, u+1, u, t} TopCat.{u} :=
  ⟨ringProduct, fun _ _ h _ _ => funext fun j => h j _ _, spaceProduct,
    hasSmallProducts_of fun _ R => ⟨_, _, ringProduct R⟩,
    hasSmallProducts_of fun _ X => ⟨_, _, spaceProduct X⟩⟩

end Arche.Lessons.Category.FamilyProducts
