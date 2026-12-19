import Arche.Lessons.Category.SubobjectMeets
import Arche.Lessons.Category.FunctionCategories
import Arche.Lessons.Category.SizeOfCategories
import Mathlib.Data.Set.Card

/-!
Certificates for the atoms of ticket 518. In Lean, `f ≫ g` is the prose `g ∘ f`. A subobject of `X` is a
`SubobjectMeets.Monic X`, the inclusion `≼` is `Monic.Le`, the equivalence `≡` is the setoid there, and
`Sub X` is the collection of classes. Mathlib's `Subobject` and its comparisons with subsets, subgroups
and submodules are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Subobjects

open CategoryTheory IsomorphismRules SubobjectMeets Function

universe u v w

attribute [local instance] Monic.setoid

/-! ### How subobjects compare -/

section Order
variable {C : Type u} [Category.{v} C] {X : C}

/-- cat.subobjects.order.proof, part 1 (factor). -/
theorem comparing (r s : Monic X) (h : r.source ⟶ s.source) (hh : h ≫ s.arrow = r.arrow) :
    Mono h ∧ ∀ h' : r.source ⟶ s.source, h' ≫ s.arrow = r.arrow → h' = h := by
  constructor
  · have composite : Mono (h ≫ s.arrow) := by rw [hh]; exact r.mono
    exact Retractions.firstFactor h s.arrow composite
  · intro h' hh'
    exact s.mono.right_cancellation _ _ (hh'.trans hh.symm)

/-- cat.subobjects.order.proof, part 4 (isomorphism). Forwards by two-way factors, backwards by `u⁻¹`. -/
theorem equivalentIff (r s : Monic X) :
    (r ≈ s ↔ ∃ u : r.source ⟶ s.source, IsIso u ∧ u ≫ s.arrow = r.arrow) ∧
    ∀ (u : r.source ⟶ s.source) (v : s.source ⟶ r.source), Inverse u v → u ≫ s.arrow = r.arrow →
      v ≫ r.arrow = s.arrow := by
  have back : ∀ (u : r.source ⟶ s.source) (v : s.source ⟶ r.source), Inverse u v →
      u ≫ s.arrow = r.arrow → v ≫ r.arrow = s.arrow := by
    intro u v two hu
    calc
      v ≫ r.arrow = v ≫ (u ≫ s.arrow) := by rw [hu]
      _ = (v ≫ u) ≫ s.arrow := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ s.arrow := by rw [two.2]
      _ = s.arrow := Category.id_comp _
  refine ⟨⟨?_, ?_⟩, back⟩
  · rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩
    exact ⟨h, (CancelRules.mutualFactors r.arrow s.arrow r.mono s.mono h k hh hk).2.1, hh⟩
  · rintro ⟨u, iso, hu⟩
    obtain ⟨v, two⟩ := (isIso_iff u).mp iso
    exact ⟨⟨u, hu⟩, ⟨v, back u v two hu⟩⟩

/-- The subobject `(X, 1_X)`. -/
def whole (X : C) : Monic X := ⟨X, 𝟙 X, Retractions.identityMonic X⟩

/-- cat.subobjects.order.proof, part 5 (greatest). -/
theorem greatestSubobject (r : Monic X) : r.Le (whole X) := ⟨r.arrow, Category.comp_id _⟩

end Order

/-- A monic arrow into a set from a subset of another description. -/
def injective {X S : Type u} (s : S → X) (h : Injective s) : Monic X :=
  ⟨S, TypeCat.ofHom s, (Cancellation.monoSet _).mpr h⟩

/-- A subset with its inclusion. -/
def subset {X : Type u} (A : Set X) : Monic X := injective (Subtype.val : ↥A → X) Subtype.val_injective

/-- cat.subobjects.order.proof, the example. The subsets {1} and {2} of {1, 2}. -/
theorem twoPoints :
    let X : Type := ↥({1, 2} : Set ℕ)
    let one : X := ⟨1, Or.inl rfl⟩
    let two : X := ⟨2, Or.inr rfl⟩
    Nonempty ((subset {one}).source ≅ (subset {two}).source) ∧
    ¬ (subset {one}).Le (subset {two}) ∧ ¬ subset {one} ≈ subset {two} := by
  intro X one two
  have no : ¬ (subset {one}).Le (subset {two}) := by
    rintro ⟨h, hh⟩
    have value : (h ⟨one, rfl⟩ : ↥({two} : Set X)).1 = one := types_congr_hom hh ⟨one, rfl⟩
    have reached : (h ⟨one, rfl⟩ : ↥({two} : Set X)).1 = two := (h ⟨one, rfl⟩).2
    exact (by decide : (1 : ℕ) ≠ 2) (congrArg Subtype.val (value.symm.trans reached))
  refine ⟨(isomorphicSets _ _).mpr ⟨fun _ => ⟨two, rfl⟩, fun a b _ => ?_, fun b => ?_⟩, no,
    fun h => no h.1⟩
  · exact Subtype.ext (a.2.trans b.2.symm)
  · exact ⟨⟨one, rfl⟩, Subtype.ext b.2.symm⟩

/-- cat.subobjects.order, parts 1 to 5 and the example. -/
theorem order :
    (∀ (C : Type u) [Category.{v} C] (X : C),
      (∀ (r s : Monic X) (h : r.source ⟶ s.source), h ≫ s.arrow = r.arrow →
        Mono h ∧ ∀ h' : r.source ⟶ s.source, h' ≫ s.arrow = r.arrow → h' = h) ∧
      ((∀ r : Monic X, r.Le r) ∧ ∀ q r s : Monic X, q.Le r → r.Le s → q.Le s) ∧
      ((∀ r : Monic X, r ≈ r) ∧ (∀ r s : Monic X, r ≈ s → s ≈ r) ∧
        ∀ q r s : Monic X, q ≈ r → r ≈ s → q ≈ s) ∧
      (∀ r s : Monic X, (r ≈ s ↔ r.Le s ∧ s.Le r) ∧
        (r ≈ s ↔ ∃ u : r.source ⟶ s.source, IsIso u ∧ u ≫ s.arrow = r.arrow) ∧
        (∀ (u : r.source ⟶ s.source) (v : s.source ⟶ r.source), Inverse u v →
          u ≫ s.arrow = r.arrow → v ≫ r.arrow = s.arrow) ∧
        (r ≈ s → Nonempty (r.source ≅ s.source))) ∧
      Mono (𝟙 X) ∧ ∀ r : Monic X, r.Le (whole X)) ∧
    (let X : Type := ↥({1, 2} : Set ℕ)
     let one : X := ⟨1, Or.inl rfl⟩
     let two : X := ⟨2, Or.inr rfl⟩
     Nonempty ((subset {one}).source ≅ (subset {two}).source) ∧
     ¬ (subset {one}).Le (subset {two}) ∧ ¬ subset {one} ≈ subset {two}) := by
  refine ⟨fun C _ X => ⟨comparing, ⟨Monic.refl, fun _ _ _ => Monic.Le.trans⟩,
    ⟨fun r => ⟨r.refl, r.refl⟩, fun _ _ h => ⟨h.2, h.1⟩,
      fun _ _ _ h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩,
    fun r s => ⟨Iff.rfl, (equivalentIff r s).1, (equivalentIff r s).2, fun h => ?_⟩,
    Retractions.identityMonic X, greatestSubobject⟩, twoPoints⟩
  obtain ⟨u, iso, _⟩ := (equivalentIff r s).1.mp h
  exact isomorphic_iff.mpr ⟨u, (isIso_iff u).mp iso⟩

/-! ### The examples in the definition -/

/-- cat.subobjects.subobject, the example of sets. `S` is any set with two elements `a` and `b`. -/
theorem namesOfTwo {S : Type} (a b : S) (all : ∀ x, x = a ∨ x = b) (s : S → ({1, 2, 3} : Set ℕ))
    (ha : (s a).1 = 1) (hb : (s b).1 = 3) :
    ∃ h : Injective s, injective s h ≈ subset {x : ({1, 2, 3} : Set ℕ) | x.1 = 1 ∨ x.1 = 3} := by
  have h : Injective s := by
    intro x y same
    have values : (s x).1 = (s y).1 := congrArg Subtype.val same
    rcases all x with rfl | rfl <;> rcases all y with rfl | rfl
    · rfl
    · rw [ha, hb] at values
      exact absurd values (by decide)
    · rw [ha, hb] at values
      exact absurd values (by decide)
    · rfl
  refine ⟨h, ⟨TypeCat.ofHom fun x => ⟨s x, ?_⟩, TypeCat.homEquiv.injective (funext fun _ => rfl)⟩,
    ⟨TypeCat.ofHom fun y => if y.1.1 = 1 then a else b, TypeCat.homEquiv.injective (funext ?_)⟩⟩
  · rcases all x with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb
  · rintro ⟨y, hy | hy⟩
    · change s (if y.1 = 1 then a else b) = y
      rw [ite_eq_left hy]
      exact Subtype.ext (ha.trans hy.symm)
    · have ne : ¬ y.1 = 1 := by rw [hy]; decide
      change s (if y.1 = 1 then a else b) = y
      rw [ite_eq_right ne]
      exact Subtype.ext (hb.trans hy.symm)

/-! ### Classes of subobjects of a set match its subsets -/

section Sets

/-- The image of a subobject of a set. -/
def image {D : Type u} (i : Monic D) : Set D := Set.range i.arrow

/-- cat.receipts.image.proof, step 1 (compare). One injection factors through another exactly when its
image is smaller. -/
theorem compare {D : Type u} (i j : Monic D) : i.Le j ↔ image i ⊆ image j := by
  constructor
  · rintro ⟨h, hh⟩ _ ⟨x, rfl⟩
    exact ⟨h x, types_congr_hom hh x⟩
  · intro smaller
    have injective := (Cancellation.monoSet j.arrow).mp j.mono
    have only (x : i.source) : ∃! t, j.arrow t = i.arrow x := by
      obtain ⟨t, ht⟩ := smaller ⟨x, rfl⟩
      exact ⟨t, ht, fun t' ht' => injective (ht'.trans ht.symm)⟩
    choose h hh _ using only
    exact ⟨TypeCat.ofHom h, TypeCat.homEquiv.injective (funext hh)⟩

/-- cat.receipts.image.proof, step 2 (one-to-one). -/
theorem sameClass {D : Type u} (i j : Monic D) : i ≈ j ↔ image i = image j := by
  constructor
  · intro h
    exact Set.Subset.antisymm ((compare i j).mp h.1) ((compare j i).mp h.2)
  · intro h
    exact ⟨(compare i j).mpr h.subset, (compare j i).mpr h.symm.subset⟩

/-- The rule of cat.receipts.image. It sends a class to the image of any of its members. -/
def imageOfClass {D : Type u} : SubobjectMeets.Sub D → Set D :=
  Quotient.lift image fun i j h => (sameClass i j).mp h

/-- cat.receipts.image.proof, step 3 (onto). The inclusion of `A` has the image `A`. -/
theorem imageOfSubset {D : Type u} (A : Set D) : image (subset A) = A := by
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- cat.receipts.image, steps 1 to 3. -/
theorem subsets (D : Type u) :
    (∀ i : Monic D, Injective i.arrow ∧ imageOfClass (cls i) = Set.range i.arrow) ∧
    Bijective (imageOfClass (D := D)) ∧
    (LeftInverse (fun A : Set D => cls (subset A)) imageOfClass ∧
      RightInverse (fun A : Set D => cls (subset A)) imageOfClass) ∧
    (∀ i j : Monic D, i.Le j ↔ Set.range i.arrow ⊆ Set.range j.arrow) ∧
    ∀ a b : SubobjectMeets.Sub D, Sub.Le a b ↔ imageOfClass a ⊆ imageOfClass b := by
  have one : Injective (imageOfClass (D := D)) := by
    intro a b same
    obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    obtain ⟨j, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((sameClass i j).mpr same)
  have back : RightInverse (fun A : Set D => cls (subset A)) imageOfClass := imageOfSubset
  refine ⟨fun i => ⟨(Cancellation.monoSet _).mp i.mono, rfl⟩, ⟨one, back.surjective⟩,
    ⟨fun a => one (back _), back⟩, compare, fun a b => ?_⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b
  exact compare i j

/-! ### Injections are inclusions after a change of names -/

/-- A subset `R` of `X` with a bijection from `S` to it. -/
structure Named (S X : Type u) where
  subset : Set X
  name : S → ↥subset
  bijective : Bijective name

/-- A pair `(R, u)` is determined by the function `x ↦ u(x)` into `X`. -/
theorem Named.eq {S X : Type u} {p q : Named S X} (hs : p.subset = q.subset)
    (hn : ∀ x, (p.name x).1 = (q.name x).1) : p = q := by
  obtain ⟨R, u, hu⟩ := p
  obtain ⟨R', u', hu'⟩ := q
  change R = R' at hs
  subst hs
  obtain rfl : u = u' := funext fun x => Subtype.ext (hn x)
  rfl

/-- cat.subobjects.inclusions.proof, step 1 (to-monic). -/
theorem toMonic {S X : Type u} (p : Named S X) :
    Mono (TypeCat.ofHom p.name ≫ TypeCat.ofHom (Subtype.val : ↥p.subset → X)) ∧
    Set.range (fun x => (p.name x).1) = p.subset := by
  have inclusion : Mono (TypeCat.ofHom (Subtype.val : ↥p.subset → X)) := (subset p.subset).mono
  have iso : IsIso (TypeCat.ofHom p.name) := (isoSets _).mpr p.bijective
  refine ⟨CancelRules.monicComposite _ _ ((CancelRules.isoCriteria _).2.2 iso).1 inclusion, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (p.name x).2
  · intro hy
    obtain ⟨x, hx⟩ := p.bijective.2 ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The function `u_s` from `S` to the image of `s`. -/
def toImage {S X : Type u} (s : S ⟶ X) : S → ↥(Set.range s) := fun x => ⟨s x, x, rfl⟩

/-- cat.subobjects.inclusions.proof, step 2 (to-subset). -/
theorem toSubset {S X : Type u} (s : S ⟶ X) (hs : Mono s) :
    (∀ u : S ⟶ ↥(Set.range s), u ≫ TypeCat.ofHom (Subtype.val : ↥(Set.range s) → X) = s ↔
      u = TypeCat.ofHom (toImage s)) ∧
    Bijective (toImage s) ∧ (⟨S, s, hs⟩ : Monic X) ≈ subset (Set.range s) := by
  have triangle : TypeCat.ofHom (toImage s) ≫ TypeCat.ofHom (Subtype.val : ↥(Set.range s) → X) = s :=
    TypeCat.homEquiv.injective (funext fun _ => rfl)
  have bijective : Bijective (toImage s) := by
    refine ⟨fun x y same => (Cancellation.monoSet s).mp hs (congrArg Subtype.val same), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨fun u => ⟨fun hu => ?_, fun hu => hu ▸ triangle⟩, bijective, ?_⟩
  · apply TypeCat.homEquiv.injective
    funext x
    exact Subtype.ext (types_congr_hom hu x)
  · exact (equivalentIff _ _).1.mpr ⟨TypeCat.ofHom (toImage s), (isoSets _).mpr bijective, triangle⟩

/-- The rule `(R, u) ↦ i_R ∘ u`. -/
def compose {S X : Type u} (p : Named S X) : {s : S ⟶ X // Mono s} :=
  ⟨TypeCat.ofHom p.name ≫ TypeCat.ofHom (Subtype.val : ↥p.subset → X), (toMonic p).1⟩

/-- The rule `s ↦ (s[S], u_s)`. -/
def split {S X : Type u} (s : {s : S ⟶ X // Mono s}) : Named S X :=
  ⟨Set.range s.1, toImage s.1, (toSubset s.1 s.2).2.1⟩

/-- cat.subobjects.inclusions, parts 1 to 3. The last clause is the remark that the first factor of any
function is a bijection only for an injective function. -/
theorem inclusions (S X : Type u) :
    (∀ p : Named S X, (∀ x, (compose p).1 x = (p.name x).1) ∧ Mono (compose p).1 ∧
      Set.range (compose p).1 = p.subset) ∧
    (∀ (s : S ⟶ X) (hs : Mono s),
      (∃! u : S ⟶ ↥(Set.range s), u ≫ TypeCat.ofHom (Subtype.val : ↥(Set.range s) → X) = s) ∧
      (∀ u : S ⟶ ↥(Set.range s), u ≫ TypeCat.ofHom (Subtype.val : ↥(Set.range s) → X) = s →
        Bijective u) ∧ (⟨S, s, hs⟩ : Monic X) ≈ subset (Set.range s)) ∧
    (LeftInverse split (compose (S := S) (X := X)) ∧
      RightInverse split (compose (S := S) (X := X))) ∧
    ∀ s : S ⟶ X, Bijective (toImage s) ↔ Injective s := by
  refine ⟨fun p => ⟨fun _ => rfl, (compose p).2, (toMonic p).2⟩, fun s hs => ?_,
    ⟨fun p => ?_, fun s => ?_⟩, fun s => ⟨fun h x y same => h.1 (Subtype.ext same), fun h => ?_⟩⟩
  · obtain ⟨only, bijective, equivalent⟩ := toSubset s hs
    refine ⟨⟨_, (only _).mpr rfl, fun u hu => (only u).mp hu⟩, fun u hu => ?_, equivalent⟩
    rw [(only u).mp hu]
    exact bijective
  · exact Named.eq (toMonic p).2 fun _ => rfl
  · exact Subtype.ext (((toSubset s.1 s.2).1 _).mpr rfl)
  · exact (toSubset s ((Cancellation.monoSet s).mpr h)).2.1

/-! ### Subobjects of a one-element set -/

/-- The empty function into `X`. -/
def none (X : Type u) : Monic X := injective (PEmpty.elim : PEmpty.{u + 1} → X) fun x => x.elim

/-- cat.subobjects.singleton.proof, step 1 (two-classes). -/
theorem twoClasses {X : Type u} (x : X) (only : ∀ y, y = x) :
    cls (none X) ≠ cls (whole X) ∧ ∀ c : SubobjectMeets.Sub X, c = cls (none X) ∨ c = cls (whole X) := by
  have empty : imageOfClass (cls (none X)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ => a.elim
  have full : imageOfClass (cls (whole X)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have one := (subsets X).2.1.1
  constructor
  · intro same
    have : (∅ : Set X) = Set.univ := by rw [← empty, same, full]
    exact (this ▸ Set.mem_univ x : x ∈ (∅ : Set X))
  · intro c
    by_cases hx : x ∈ imageOfClass c
    · refine Or.inr (one ?_)
      rw [full]
      exact Set.eq_univ_of_forall fun y => only y ▸ hx
    · refine Or.inl (one ?_)
      rw [empty]
      exact Set.eq_empty_of_forall_notMem fun y hy => hx (only y ▸ hy)

/-- cat.subobjects.singleton.proof, step 2 (sources). -/
theorem sources {X : Type u} (x : X) (only : ∀ y, y = x) (r : Monic X) :
    IsEmpty r.source ∨ ∃! _ : r.source, True := by
  have injective := (Cancellation.monoSet r.arrow).mp r.mono
  rcases isEmpty_or_nonempty r.source with h | ⟨⟨a⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, trivial, fun b _ => injective ((only _).trans (only _).symm)⟩

/-- cat.subobjects.singleton.proof, step 3 (many), the equivalences. Any two subobjects of `X` whose
sources have an element have the image `X`. -/
theorem allEquivalent {X : Type u} (x : X) (only : ∀ y, y = x) (r s : Monic X) (a : r.source)
    (b : s.source) : r ≈ s := by
  have full (t : Monic X) (c : t.source) : image t = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨c, (only _).trans (only y).symm⟩
  exact (sameClass r s).mpr ((full r a).trans (full s b).symm)

end Sets

/-! The second part is about sets as objects of set theory, so it uses `ZFSet`. -/

section SetTheory
open SizeOfCategories
open scoped ZFSet

/-- `f` is the graph of an injective function from `S` to `X`. -/
structure InjectionGraph (S X f : ZFSet.{u}) : Prop where
  pairs : ∀ z ∈ f, ∃ a ∈ S, ∃ b ∈ X, z = kpair a b
  value : ∀ a ∈ S, ∃! b, kpair a b ∈ f
  injective : ∀ a a' b, kpair a b ∈ f → kpair a' b ∈ f → a = a'

/-- The pair `(S, s)` is a subobject of the set `X`. -/
def IsSubobject (X z : ZFSet.{u}) : Prop := ∃ S s, z = kpair S s ∧ InjectionGraph S X s

theorem kpair_inj {a b a' b' : ZFSet.{u}} (h : kpair a b = kpair a' b') : a = a' ∧ b = b' :=
  ZFSet.pair_inj.mp h

/-- The graph of the only function from {a} to {x}. -/
def point (x a : ZFSet.{u}) : ZFSet.{u} := {kpair a x}

/-- cat.subobjects.singleton.proof, step 3 (many). `({a}, c_a)` is a subobject of {x}, and `c_a` is the
only function between these sets. -/
theorem pointSubobject (x a : ZFSet.{u}) :
    InjectionGraph {a} {x} (point x a) ∧ ∀ f, InjectionGraph {a} {x} f → f = point x a := by
  have mem (z : ZFSet.{u}) : z ∈ point x a ↔ z = kpair a x := ZFSet.mem_singleton
  constructor
  · refine ⟨fun z hz => ⟨a, ZFSet.mem_singleton.mpr rfl, x, ZFSet.mem_singleton.mpr rfl, (mem z).mp hz⟩,
      fun b hb => ?_, fun b b' c h h' => ?_⟩
    · obtain rfl := ZFSet.mem_singleton.mp hb
      exact ⟨x, (mem _).mpr rfl, fun c hc => (kpair_inj ((mem _).mp hc)).2⟩
    · exact (kpair_inj ((mem _).mp h)).1.trans (kpair_inj ((mem _).mp h')).1.symm
  · intro f hf
    have only : ∀ z ∈ f, z = kpair a x := by
      intro z hz
      obtain ⟨b, hb, c, hc, rfl⟩ := hf.pairs z hz
      rw [ZFSet.mem_singleton.mp hb, ZFSet.mem_singleton.mp hc]
    ext z
    rw [mem]
    refine ⟨only z, ?_⟩
    rintro rfl
    obtain ⟨b, hb, _⟩ := hf.value a (ZFSet.mem_singleton.mpr rfl)
    exact only _ hb ▸ hb

/-- The same step. The two subobjects `({a}, c_a)` and `({b}, c_b)` factor through each other: `h` is the
graph of the function from {a} to {b}, and `c_b ∘ h = c_a`. -/
theorem pointsEquivalent (x a b : ZFSet.{u}) :
    ∃ h, InjectionGraph {a} {b} h ∧
      ∀ p q, kpair p q ∈ point x a ↔ ∃ c, kpair p c ∈ h ∧ kpair c q ∈ point x b := by
  refine ⟨point b a, (pointSubobject b a).1, fun p q => ?_⟩
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := kpair_inj (ZFSet.mem_singleton.mp h)
    exact ⟨b, ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩
  · rintro ⟨c, h, k⟩
    obtain ⟨rfl, _⟩ := kpair_inj (ZFSet.mem_singleton.mp h)
    obtain ⟨_, rfl⟩ := kpair_inj (ZFSet.mem_singleton.mp k)
    exact ZFSet.mem_singleton.mpr rfl

/-- cat.subobjects.singleton.proof, step 4 (no-set). First {{a}} and then {a} is reached. -/
theorem singletonReached {B x a : ZFSet.{u}} (h : kpair {a} (point x a) ∈ B) : {a} ∈ ⋃₀ (⋃₀ B) :=
  first_entry h

/-- cat.subobjects.singleton, part 2. -/
theorem noSetOfSubobjects (x B : ZFSet.{u}) : ¬ ∀ z, IsSubobject {x} z → z ∈ B := by
  intro h
  apply no_set_of_singletons (⋃₀ (⋃₀ B))
  intro a
  exact singletonReached (h _ ⟨{a}, point x a, rfl, (pointSubobject x a).1⟩)

/-- cat.subobjects.singleton.proof, the last paragraph, for a set `X` with an element `x`. -/
theorem noSetAnyInhabited (X x B : ZFSet.{u}) (hx : x ∈ X) : ¬ ∀ z, IsSubobject X z → z ∈ B := by
  intro h
  apply no_set_of_singletons (ZFSet.sUnion (ZFSet.sUnion B))
  intro a
  have g := (pointSubobject x a).1
  refine singletonReached (x := x) (h _ ⟨{a}, point x a, rfl, ⟨fun z hz => ?_, g.value, g.injective⟩⟩)
  obtain ⟨p, hp, q, hq, e⟩ := g.pairs z hz
  exact ⟨p, hp, q, ZFSet.mem_singleton.mp hq ▸ hx, e⟩

/-- cat.subobjects.singleton.proof, the last paragraph, for the empty set. The empty set is also the
graph of its identity function. -/
theorem subobjectOfEmpty (z : ZFSet.{u}) : IsSubobject ∅ z ↔ z = kpair ∅ ∅ := by
  constructor
  · rintro ⟨S, s, rfl, g⟩
    have hs : s = ∅ := by
      ext w
      refine ⟨fun hw => ?_, fun hw => absurd hw (ZFSet.notMem_empty w)⟩
      obtain ⟨_, _, q, hq, _⟩ := g.pairs w hw
      exact absurd hq (ZFSet.notMem_empty q)
    have hS : S = ∅ := by
      ext w
      refine ⟨fun hw => ?_, fun hw => absurd hw (ZFSet.notMem_empty w)⟩
      obtain ⟨b, hb, _⟩ := g.value w hw
      rw [hs] at hb
      exact absurd hb (ZFSet.notMem_empty _)
    rw [hs, hS]
  · rintro rfl
    exact ⟨∅, ∅, rfl, fun w hw => absurd hw (ZFSet.notMem_empty w),
      fun w hw => absurd hw (ZFSet.notMem_empty w), fun _ _ _ hw => absurd hw (ZFSet.notMem_empty _)⟩

/-- cat.subobjects.singleton, the remark on size. `U` is a universe that contains `x`. Three of its
properties are used: it is closed under pairs, under unions and under subsets of its elements. -/
theorem noSetInUniverse (U x B : ZFSet.{u}) (pair : ∀ a ∈ U, ∀ b ∈ U, ({a, b} : ZFSet.{u}) ∈ U)
    (union : ∀ A ∈ U, ⋃₀ A ∈ U) (smaller : ∀ A ∈ U, ∀ S, (∀ y ∈ S, y ∈ A) → S ∈ U) (hx : x ∈ U)
    (hB : B ∈ U) : ¬ ∀ S ∈ U, ∀ s ∈ U, InjectionGraph S {x} s → kpair S s ∈ B := by
  intro h
  let A := ⋃₀ (⋃₀ (⋃₀ B))
  have hA : A ∈ U := union _ (union _ (union _ hB))
  have single (a : ZFSet.{u}) (ha : a ∈ U) : ({a} : ZFSet.{u}) ∈ U := by
    rw [← ZFSet.pair_eq_singleton]
    exact pair a ha a ha
  let R := A.sep fun y => y ∉ y
  have hR : R ∈ U := smaller A hA R fun y hy => (ZFSet.mem_sep.mp hy).1
  have graph : point x R ∈ U := single _ (pair _ (single R hR) _ (pair R hR x hx))
  have reached := singletonReached (h {R} (single R hR) (point x R) graph (pointSubobject x R).1)
  exact missed A (ZFSet.mem_sUnion.mpr ⟨{R}, reached, ZFSet.mem_singleton.mpr rfl⟩)

/-- cat.subobjects.singleton, both parts. -/
theorem oneElement :
    (∀ {X : Type u} (x : X), (∀ y, y = x) →
      (cls (none X) ≠ cls (whole X) ∧ ∀ c : SubobjectMeets.Sub X, c = cls (none X) ∨ c = cls (whole X)) ∧
      (∀ r : Monic X, IsEmpty r.source ∨ ∃! _ : r.source, True) ∧
      ∀ r s : Monic X, r.source → s.source → r ≈ s) ∧
    ∀ x : ZFSet.{u}, (∀ B : ZFSet.{u}, ¬ ∀ z, IsSubobject {x} z → z ∈ B) ∧
      (∀ a, IsSubobject {x} (kpair {a} (point x a)) ∧
        ∀ f, InjectionGraph {a} {x} f → f = point x a) ∧
      (∀ a b, a ≠ b → kpair {a} (point x a) ≠ kpair {b} (point x b)) ∧
      ∀ a b, ∃ h, InjectionGraph {a} {b} h ∧
        ∀ p q, kpair p q ∈ point x a ↔ ∃ c, kpair p c ∈ h ∧ kpair c q ∈ point x b := by
  refine ⟨fun x only => ⟨twoClasses x only, sources x only, allEquivalent x only⟩, fun x =>
    ⟨noSetOfSubobjects x, fun a => ⟨⟨_, _, rfl, (pointSubobject x a).1⟩, (pointSubobject x a).2⟩,
      fun a b ne same => ?_, pointsEquivalent x⟩⟩
  exact ne (ZFSet.singleton_injective (kpair_inj same).1)

end SetTheory

/-! ### Subobjects of groups and of vector spaces -/

section Groups

/-- A subgroup with its inclusion. -/
def subgroup {G : GrpCat.{u}} (L : Subgroup G) : Monic G :=
  ⟨GrpCat.of L, GrpCat.ofHom L.subtype,
    (FunctionCategories.monicAllGroups _).mpr fun _ _ h => Subtype.ext h⟩

/-- cat.subobjects.subgroups-and-subspaces.proof, step 2 (factor), groups. The function `h` for sets is
a homomorphism, because `s` is injective. -/
theorem compareGroups {G : GrpCat.{u}} (r s : Monic G) :
    r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow := by
  have hr : Injective r.arrow := (FunctionCategories.monicAllGroups _).mp r.mono
  have hs : Injective s.arrow := (FunctionCategories.monicAllGroups _).mp s.mono
  constructor
  · rintro ⟨h, hh⟩ _ ⟨a, rfl⟩
    exact ⟨h a, ConcreteCategory.congr_hom hh a⟩
  · intro smaller
    obtain ⟨g, hg⟩ := (compare (injective r.arrow hr) (injective s.arrow hs)).mpr smaller
    let h : r.source → s.source := fun a => g a
    have value (a : r.source) : s.arrow (h a) = r.arrow a := types_congr_hom hg a
    have product (a b : r.source) : h (a * b) = h a * h b := by
      apply hs
      calc
        s.arrow (h (a * b)) = r.arrow (a * b) := value _
        _ = r.arrow a * r.arrow b := map_mul r.arrow.hom a b
        _ = s.arrow (h a) * s.arrow (h b) := by rw [value a, value b]
        _ = s.arrow (h a * h b) := (map_mul s.arrow.hom _ _).symm
    exact ⟨GrpCat.ofHom (MonoidHom.mk' h product),
      ConcreteCategory.hom_ext _ _ value⟩

/-- Step 3 (classes), groups. The image as a subgroup is the cited theorem on images. -/
theorem sameClassGroups {G : GrpCat.{u}} (r s : Monic G) :
    r ≈ s ↔ r.arrow.hom.range = s.arrow.hom.range := by
  constructor
  · intro h
    exact SetLike.coe_injective
      (Set.Subset.antisymm ((compareGroups r s).mp h.1) ((compareGroups s r).mp h.2))
  · intro h
    have same : Set.range r.arrow = Set.range s.arrow := congrArg (fun L : Subgroup G => (L : Set G)) h
    exact ⟨(compareGroups r s).mpr same.subset, (compareGroups s r).mpr same.symm.subset⟩

/-- The class of `(S, s)` goes to `s[S]`. -/
def subgroupOfClass {G : GrpCat.{u}} : SubobjectMeets.Sub G → Subgroup G :=
  Quotient.lift (fun s => s.arrow.hom.range) fun r s h => (sameClassGroups r s).mp h

/-- Steps 3 and 4 (classes, images), groups. -/
theorem subgroups (G : GrpCat.{u}) :
    (∀ s : Monic G, (subgroupOfClass (cls s) : Set G) = Set.range s.arrow) ∧
    Bijective (subgroupOfClass (G := G)) ∧
    (LeftInverse (fun L : Subgroup G => cls (subgroup L)) subgroupOfClass ∧
      RightInverse (fun L : Subgroup G => cls (subgroup L)) subgroupOfClass) ∧
    ∀ r s : Monic G, r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow := by
  have one : Injective (subgroupOfClass (G := G)) := by
    intro a b same
    obtain ⟨r, rfl⟩ := Quotient.exists_rep a
    obtain ⟨s, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((sameClassGroups r s).mpr same)
  have back : RightInverse (fun L : Subgroup G => cls (subgroup L)) subgroupOfClass := by
    intro L
    apply SetLike.coe_injective
    ext x
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨fun _ => rfl, ⟨one, back.surjective⟩, ⟨fun a => one (back _), back⟩, compareGroups⟩

end Groups

section VectorSpaces
variable {k : Type v} [Field k]

/-- cat.subobjects.subgroups-and-subspaces.proof, step 1 (vect-monic). -/
theorem monicLinear {U W : ModuleCat.{w} k} (f : U ⟶ W) : Mono f ↔ Injective f := by
  refine ⟨?_, FunctionCategories.monicOfInjective (ofConcrete (ModuleCat.{w} k)) f⟩
  intro mono
  let K : Submodule k U :=
    { carrier := {u | f.hom u = 0}
      zero_mem' := map_zero f.hom
      add_mem' := fun {a b} (ha : f.hom a = 0) (hb : f.hom b = 0) => by
        change f.hom (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      smul_mem' := fun c a (ha : f.hom a = 0) => by
        change f.hom (c • a) = 0
        rw [map_smul, ha, smul_zero] }
  let i : ModuleCat.of k K ⟶ U := ModuleCat.ofHom K.subtype
  let z : ModuleCat.of k K ⟶ U := ModuleCat.ofHom 0
  have agree : i ≫ f = z ≫ f := by
    apply ConcreteCategory.hom_ext
    intro u
    change f.hom u.1 = f.hom 0
    rw [map_zero]
    exact u.2
  have equal : i = z := mono.right_cancellation i z agree
  have trivial (u : U) (hu : f.hom u = 0) : u = 0 := by
    have same := ConcreteCategory.congr_hom equal (⟨u, hu⟩ : K)
    exact same
  intro u v (same : f.hom u = f.hom v)
  have difference : f.hom (u - v) = 0 := by rw [map_sub, same, sub_self]
  exact sub_eq_zero.mp (trivial _ difference)

/-- A subspace with its inclusion. -/
def subspaceOf {V : ModuleCat.{w} k} (L : Submodule k V) : Monic V :=
  ⟨ModuleCat.of k L, ModuleCat.ofHom L.subtype, (monicLinear _).mpr fun _ _ h => Subtype.ext h⟩

/-- Step 2 (factor), vector spaces. -/
theorem compareSpaces {V : ModuleCat.{w} k} (r s : Monic V) :
    r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow := by
  have hr : Injective r.arrow := (monicLinear _).mp r.mono
  have hs : Injective s.arrow := (monicLinear _).mp s.mono
  constructor
  · rintro ⟨h, hh⟩ _ ⟨a, rfl⟩
    exact ⟨h a, ConcreteCategory.congr_hom hh a⟩
  · intro smaller
    obtain ⟨g, hg⟩ := (compare (injective r.arrow hr) (injective s.arrow hs)).mpr smaller
    let h : r.source → s.source := fun a => g a
    have value (a : r.source) : s.arrow.hom (h a) = r.arrow.hom a := types_congr_hom hg a
    have combination (c d : k) (a b : r.source) :
        h (c • a + d • b) = c • h a + d • h b := by
      apply hs
      change s.arrow.hom _ = s.arrow.hom _
      calc
        s.arrow.hom (h (c • a + d • b)) = r.arrow.hom (c • a + d • b) := value _
        _ = c • r.arrow.hom a + d • r.arrow.hom b := by rw [map_add, map_smul, map_smul]
        _ = c • s.arrow.hom (h a) + d • s.arrow.hom (h b) := by rw [value a, value b]
        _ = s.arrow.hom (c • h a + d • h b) := by rw [map_add, map_smul, map_smul]
    let l : r.source →ₗ[k] s.source :=
      { toFun := h
        map_add' := fun a b => by simpa using combination 1 1 a b
        map_smul' := fun c a => by simpa using combination c 0 a 0 }
    exact ⟨ModuleCat.ofHom l, ConcreteCategory.hom_ext _ _ value⟩

/-- Step 4 (images), vector spaces. The image of a linear map is a subspace. -/
def imageSpace {V : ModuleCat.{w} k} (s : Monic V) : Submodule k V where
  carrier := Set.range s.arrow.hom
  zero_mem' := ⟨0, map_zero s.arrow.hom⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add s.arrow.hom a b⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, map_smul s.arrow.hom c a⟩

/-- Step 3 (classes), vector spaces. -/
theorem sameClassSpaces {V : ModuleCat.{w} k} (r s : Monic V) :
    r ≈ s ↔ imageSpace r = imageSpace s := by
  constructor
  · intro h
    exact SetLike.coe_injective
      (Set.Subset.antisymm ((compareSpaces r s).mp h.1) ((compareSpaces s r).mp h.2))
  · intro h
    have same : Set.range r.arrow = Set.range s.arrow :=
      congrArg (fun L : Submodule k V => (L : Set V)) h
    exact ⟨(compareSpaces r s).mpr same.subset, (compareSpaces s r).mpr same.symm.subset⟩

/-- The class of `(S, s)` goes to `s[S]`. -/
def spaceOfClass {V : ModuleCat.{w} k} : SubobjectMeets.Sub V → Submodule k V :=
  Quotient.lift imageSpace fun r s h => (sameClassSpaces r s).mp h

/-- Steps 3 and 4 (classes, images), vector spaces. -/
theorem subspaces (V : ModuleCat.{w} k) :
    (∀ s : Monic V, (spaceOfClass (cls s) : Set V) = Set.range s.arrow) ∧
    Bijective (spaceOfClass (V := V)) ∧
    (LeftInverse (fun L : Submodule k V => cls (subspaceOf L)) spaceOfClass ∧
      RightInverse (fun L : Submodule k V => cls (subspaceOf L)) spaceOfClass) ∧
    ∀ r s : Monic V, r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow := by
  have one : Injective (spaceOfClass (V := V)) := by
    intro a b same
    obtain ⟨r, rfl⟩ := Quotient.exists_rep a
    obtain ⟨s, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((sameClassSpaces r s).mpr same)
  have back : RightInverse (fun L : Submodule k V => cls (subspaceOf L)) spaceOfClass := by
    intro L
    apply SetLike.coe_injective
    ext x
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨fun _ => rfl, ⟨one, back.surjective⟩, ⟨fun a => one (back _), back⟩, compareSpaces⟩

end VectorSpaces

/-- cat.subobjects.subgroups-and-subspaces, parts 1 to 3. -/
theorem subgroupsAndSubspaces :
    (∀ (k : Type v) [Field k] {U W : ModuleCat.{w} k} (f : U ⟶ W), Mono f ↔ Injective f) ∧
    (∀ G : GrpCat.{u},
      (∀ s : Monic G, (subgroupOfClass (cls s) : Set G) = Set.range s.arrow) ∧
      Bijective (subgroupOfClass (G := G)) ∧
      (LeftInverse (fun L : Subgroup G => cls (subgroup L)) subgroupOfClass ∧
        RightInverse (fun L : Subgroup G => cls (subgroup L)) subgroupOfClass) ∧
      ∀ r s : Monic G, r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow) ∧
    ∀ (k : Type v) [Field k] (V : ModuleCat.{w} k),
      (∀ s : Monic V, (spaceOfClass (cls s) : Set V) = Set.range s.arrow) ∧
      Bijective (spaceOfClass (V := V)) ∧
      (LeftInverse (fun L : Submodule k V => cls (subspaceOf L)) spaceOfClass ∧
        RightInverse (fun L : Submodule k V => cls (subspaceOf L)) spaceOfClass) ∧
      ∀ r s : Monic V, r.Le s ↔ Set.range r.arrow ⊆ Set.range s.arrow :=
  ⟨fun _ _ _ _ f => monicLinear f, subgroups, fun _ _ V => subspaces V⟩

theorem zeroOrOne : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

/-- The value at a class of integers mod 2. -/
def sign (z : ZMod 2) : ℚˣ := if z = 0 then 1 else -1

theorem signZero : sign 0 = 1 := rfl
theorem signOne : sign 1 = -1 := rfl

/-- The homomorphism `k + 2ℤ ↦ (-1)^k` from ℤ/2 to the nonzero rational numbers. -/
def signs : Multiplicative (ZMod 2) →* ℚˣ :=
  MonoidHom.mk' (fun x => sign (Multiplicative.toAdd x)) fun a b => by
    change sign (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
    have two : (1 + 1 : ZMod 2) = 0 := rfl
    rcases zeroOrOne (Multiplicative.toAdd a) with ha | ha <;>
      rcases zeroOrOne (Multiplicative.toAdd b) with hb | hb <;> rw [ha, hb]
    · rw [add_zero, signZero, one_mul]
    · rw [zero_add, signZero, one_mul]
    · rw [add_zero, signZero, mul_one]
    · rw [two, signZero, signOne, neg_mul_neg, one_mul]

/-- cat.subobjects.subobject, the example of groups. -/
theorem signsInRationals :
    (∀ n : ℤ, signs (Multiplicative.ofAdd (n : ZMod 2)) = (-1) ^ n) ∧
    ∃ (h : Mono (GrpCat.ofHom signs)) (L : Subgroup ℚˣ), (L : Set ℚˣ) = {1, -1} ∧
      (⟨GrpCat.of (Multiplicative (ZMod 2)), GrpCat.ofHom signs, h⟩ : Monic (GrpCat.of ℚˣ)) ≈
        subgroup (G := GrpCat.of ℚˣ) L := by
  have different : (1 : ℚˣ) ≠ -1 := fun h => by
    have : (1 : ℚ) = -1 := congrArg Units.val h
    norm_num at this
  have injective : Injective signs := by
    intro x y (same : sign (Multiplicative.toAdd x) = sign (Multiplicative.toAdd y))
    apply Multiplicative.toAdd.injective
    rcases zeroOrOne (Multiplicative.toAdd x) with hx | hx <;>
      rcases zeroOrOne (Multiplicative.toAdd y) with hy | hy <;>
      rw [hx, hy] at same <;> rw [hx, hy]
    · exact absurd same different
    · exact absurd same.symm different
  have values : Set.range signs = {1, -1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rcases zeroOrOne (Multiplicative.toAdd x) with hx | hx
      · exact Or.inl (congrArg sign hx)
      · exact Or.inr (congrArg sign hx)
    · rintro (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd 0, rfl⟩
      · exact ⟨Multiplicative.ofAdd 1, rfl⟩
  refine ⟨fun n => ?_, (FunctionCategories.monicAllGroups _).mpr injective, signs.range, values, ?_⟩
  · rcases Int.even_or_odd n with h | h
    · have zero : (n : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr h.two_dvd
      rw [zero, h.neg_one_zpow]
      rfl
    · have one : (n : ZMod 2) = 1 := by
        obtain ⟨m, rfl⟩ := h
        have two : (2 : ZMod 2) = 0 := rfl
        push_cast
        rw [two, zero_mul, zero_add]
      rw [one, h.neg_one_zpow]
      rfl
  · exact (sameClassGroups _ _).mpr ((subgroups (GrpCat.of ℚˣ)).2.2.1.2 signs.range).symm

/-- cat.subobjects.subobject, the two examples. -/
theorem subobjectExamples :
    (∀ {S : Type} (a b : S), (∀ x, x = a ∨ x = b) → ∀ s : S → ({1, 2, 3} : Set ℕ),
      (s a).1 = 1 → (s b).1 = 3 →
      ∃ h : Injective s, injective s h ≈ subset {x : ({1, 2, 3} : Set ℕ) | x.1 = 1 ∨ x.1 = 3}) ∧
    (∀ n : ℤ, signs (Multiplicative.ofAdd (n : ZMod 2)) = (-1) ^ n) ∧
    ∃ (h : Mono (GrpCat.ofHom signs)) (L : Subgroup ℚˣ), (L : Set ℚˣ) = {1, -1} ∧
      (⟨GrpCat.of (Multiplicative (ZMod 2)), GrpCat.ofHom signs, h⟩ : Monic (GrpCat.of ℚˣ)) ≈
        subgroup (G := GrpCat.of ℚˣ) L :=
  ⟨namesOfTwo, signsInRationals⟩

/-! ### Subobjects of a space -/

section Spaces

/-- x.cat.subobjects.spaces.solution, part (a). A subset with the sets `U ∩ A` as open sets, and its
inclusion. The inverse image of `U` is `U ∩ A`. -/
def subspace {X : TopCat.{u}} (A : Set X) : Monic X :=
  ⟨TopCat.of A, TopCat.ofHom ⟨Subtype.val, ⟨fun U hU => ⟨U, hU, rfl⟩⟩⟩,
    FunctionCategories.monicOfInjective (ofConcrete TopCat.{u}) _ fun _ _ h => Subtype.ext h⟩

/-- Part (a), step 1 (subspaces). Each factorisation gives one inclusion of images. -/
theorem sameImage {X : TopCat.{u}} (r s : Monic X) (h : r ≈ s) :
    Set.range r.arrow = Set.range s.arrow := by
  have one {r s : Monic X} (h : r.Le s) : Set.range r.arrow ⊆ Set.range s.arrow := by
    obtain ⟨h, hh⟩ := h
    rintro _ ⟨a, rfl⟩
    exact ⟨h a, ConcreteCategory.congr_hom hh a⟩
  exact Set.Subset.antisymm (one h.1) (one h.2)

theorem imageOfSubspace {X : TopCat.{u}} (A : Set X) : Set.range (subspace A).arrow = A := by
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem differentSubspaces {X : TopCat.{u}} (A B : Set X) (h : subspace A ≈ subspace B) : A = B :=
  (imageOfSubspace A).symm.trans ((sameImage _ _ h).trans (imageOfSubspace B))

/-- The two points 0 and 1. -/
inductive Two : Type u | zero | one
  deriving DecidableEq, Fintype

/-- The whole space, as a subspace of itself. -/
def toFull (X : TopCat.{u}) : X ⟶ (subspace (Set.univ : Set X)).source :=
  TopCat.ofHom ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩

/-- Its inclusion is the identity, after this renaming. -/
theorem fullIdentity (X : TopCat.{u}) : toFull X ≫ (subspace (Set.univ : Set X)).arrow = 𝟙 X := rfl

/-- The indiscrete space `I` with two points. -/
abbrev indiscrete : TopCat.{u} := @TopCat.of Two.{u} ⊤

/-- The discrete space `D` with the same points. -/
abbrev discrete : TopCat.{u} := @TopCat.of Two.{u} ⊥

/-- The map `w` that sends each point to itself. Every subset of `D` is open. -/
def relax : discrete.{u} ⟶ indiscrete.{u} :=
  @TopCat.ofHom _ _ ⊥ ⊤ (@ContinuousMap.mk _ _ ⊥ ⊤ (fun x => x)
    (@Continuous.mk _ _ ⊥ ⊤ _ fun _ _ => trivial))

theorem relaxValue (x : Two.{u}) : relax x = x := rfl

/-- The subobject `(D, w)`. -/
abbrev finer : Monic indiscrete.{u} :=
  ⟨discrete, relax, FunctionCategories.monicOfInjective (ofConcrete TopCat.{u}) _ fun _ _ h => h⟩

/-- Part (b). A continuous map `h` from `I` to `D` does not send each point to itself, since the
inverse image of {0} would be {0}. -/
theorem noWayBack (h : indiscrete.{u} ⟶ discrete.{u}) : h ≫ relax ≠ 𝟙 indiscrete := by
  intro same
  have value (x : Two.{u}) : h x = x := ConcreteCategory.congr_hom same x
  have continuous : @Continuous Two.{u} Two.{u} ⊤ ⊥ (fun x => h x) :=
    @ContinuousMap.continuous_toFun Two.{u} Two.{u} ⊤ ⊥ h.hom
  have isOpen : @IsOpen Two.{u} ⊤ ((fun x : Two.{u} => (h x : Two.{u})) ⁻¹' {Two.zero}) :=
    @Continuous.isOpen_preimage _ _ ⊤ ⊥ _ continuous {Two.zero} trivial
  have preimage : (fun x : Two.{u} => (h x : Two.{u})) ⁻¹' {Two.zero} = {Two.zero} :=
    Set.ext fun x => by
      change (h x : Two.{u}) = Two.zero ↔ x = Two.zero
      rw [value x]
  rw [preimage] at isOpen
  rcases (TopologicalSpace.isOpen_top_iff _).mp isOpen with empty | full
  · have : Two.zero ∈ (∅ : Set Two.{u}) := empty ▸ rfl
    exact this
  · have : Two.one ∈ ({Two.zero} : Set Two.{u}) := full ▸ Set.mem_univ _
    exact Two.noConfusion (this : Two.one = Two.zero)

/-- Part (b), step 2 (finer). An equivalent subspace would be `I`, with the identity as inclusion. -/
theorem noSubspace (A : Set indiscrete.{u}) : ¬ finer ≈ subspace A := by
  intro h
  have all : A = Set.univ := by
    rw [← imageOfSubspace A, ← sameImage _ _ h]
    exact Set.eq_univ_of_forall fun x => ⟨x, relaxValue x⟩
  subst all
  obtain ⟨k, hk⟩ := h.2
  refine noWayBack (toFull indiscrete ≫ k) ?_
  exact (Category.assoc _ k relax).trans ((congrArg (toFull indiscrete ≫ ·) hk).trans (fullIdentity _))

/-- Part (c), step 3 (count). Four subspaces and one more class give five different classes. -/
theorem fiveClasses :
    Nat.card (Set indiscrete.{u}) = 4 ∧
    (∃ g : Option (Set indiscrete.{u}) → SubobjectMeets.Sub indiscrete.{u}, Injective g) ∧
    ¬ ∃ φ : SubobjectMeets.Sub indiscrete.{u} → Set indiscrete.{u}, Injective φ := by
  have four : Nat.card (Set Two.{u}) = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_set]; rfl
  let g : Option (Set indiscrete.{u}) → SubobjectMeets.Sub indiscrete.{u} :=
    fun o => o.elim (cls finer) fun A => cls (subspace A)
  have five : Injective g := by
    rintro (_ | A) (_ | B) same
    · rfl
    · exact (noSubspace B (Quotient.exact same)).elim
    · exact (noSubspace A (Quotient.exact same.symm)).elim
    · exact congrArg some (differentSubspaces A B (Quotient.exact same))
  refine ⟨four, ⟨g, five⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have : Finite (Set indiscrete.{u}) := inferInstanceAs (Finite (Set Two.{u}))
  have le := Nat.card_le_card_of_injective (φ ∘ g) (hφ.comp five)
  rw [Finite.card_option, show Nat.card (Set indiscrete.{u}) = 4 from four] at le
  exact absurd le (by decide)

/-- The closing remark. The sets `s⁻¹(U)` are open, they are the open sets of the subspace on the
points `s[S]`, and an equivalence is a homeomorphism. -/
theorem openSets {X : TopCat.{u}} (s : Monic X) :
    (∀ U : Set X, IsOpen U → IsOpen (s.arrow ⁻¹' U)) ∧
    (∀ V : Set s.source, (∃ U : Set X, IsOpen U ∧ V = s.arrow ⁻¹' U) ↔
      ∃ W : Set ↥(Set.range s.arrow), IsOpen W ∧ V = {x | (⟨s.arrow x, x, rfl⟩ : ↥(Set.range s.arrow)) ∈ W}) ∧
    ∀ r : Monic X, r ≈ s → ∃ h : r.source ≃ₜ s.source, ∀ x, s.arrow (h x) = r.arrow x := by
  refine ⟨fun U hU => s.arrow.hom.continuous.isOpen_preimage U hU, fun V => ⟨?_, ?_⟩, fun r h => ?_⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨Subtype.val ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U, hU, rfl⟩
  · obtain ⟨u, iso, hu⟩ := (equivalentIff r s).1.mp h
    obtain ⟨h, hh⟩ := (isoSpaces u).mp iso
    exact ⟨h, fun x => (congrArg s.arrow (hh x)).trans (ConcreteCategory.congr_hom hu x)⟩

/-- x.cat.subobjects.spaces.solution, parts (a) to (c). In part (c) the first clause is the function
that still exists for any spaces, and the second says that it need not be an arrow. -/
theorem spacesSolution :
    (∀ {X : TopCat.{u}} (A B : Set X), Mono (subspace A).arrow ∧ (∀ a, (subspace A).arrow a = a.1) ∧
      (A ≠ B → ¬ subspace A ≈ subspace B)) ∧
    ((∀ x, finer.{u}.arrow x = x) ∧ ∀ A : Set indiscrete.{u}, ¬ finer ≈ subspace A) ∧
    (∀ {X : TopCat.{u}} (r s : Monic X), Set.range r.arrow ⊆ Set.range s.arrow →
      ∃ h : r.source → s.source, ∀ x, s.arrow (h x) = r.arrow x) ∧
    (Set.range (whole indiscrete.{u}).arrow = Set.range finer.{u}.arrow ∧
      ¬ (whole indiscrete.{u}).Le finer) ∧
    Nat.card (Set indiscrete.{u}) = 4 ∧
    (∃ g : Option (Set indiscrete.{u}) → SubobjectMeets.Sub indiscrete.{u}, Injective g) ∧
    ¬ ∃ φ : SubobjectMeets.Sub indiscrete.{u} → Set indiscrete.{u}, Bijective φ := by
  have sameRange : Set.range (whole indiscrete.{u}).arrow = Set.range finer.{u}.arrow :=
    Set.ext fun x => ⟨fun _ => ⟨x, relaxValue x⟩, fun _ => ⟨x, rfl⟩⟩
  refine ⟨fun A B => ⟨(subspace A).mono, fun _ => rfl, fun ne h => ne (differentSubspaces A B h)⟩,
    ⟨fun _ => rfl, noSubspace⟩, fun r s smaller => ?_, ⟨sameRange, fun ⟨h, hh⟩ => noWayBack h hh⟩,
    fiveClasses.1, fiveClasses.2.1, fun ⟨φ, hφ⟩ => fiveClasses.2.2 ⟨φ, hφ.1⟩⟩
  choose h hh using fun x => smaller ⟨x, rfl⟩
  exact ⟨h, hh⟩

end Spaces

end Arche.Lessons.Category.Subobjects
