import Arche.Lessons.Category.ClassifierExamples
import Arche.Lessons.Category.Cocomplete
import Arche.Lessons.Category.InfiniteNumbers

/-!
Certificate for the categories of finite sets and of finite ordinals (issue 525). In Lean, `f ≫ g` is the
prose `g ∘ f`. Finite sets are `CartesianClosedLaws.Some Finite`, and the ordinal `n` is `Fin n`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FiniteOrdinals

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects NumbersObjects
  InfiniteNumbers Transposes InitialInClosed Cocomplete Classifiers
open FiniteLimits hiding HasExponentials CartesianClosed
open CartesianClosedLaws (Some arrow fn arrow_eq)

universe v u v' u' w t

/-! ### Renaming

`F` includes a full subcategory in which every object of the large category has a copy. -/

section Rename

variable {K : Type u'} [Category.{v'} K] {C : Type u} [Category.{v} C] (F : K ⥤ C) [F.Full] [F.Faithful]
  {J : Type w} [Quiver.{t} J]

/-- Every object has a copy in the subcategory. -/
def Copies : Prop := ∀ X : C, ∃ k : K, Nonempty (F.obj k ≅ X)

/-- The diagram in the large category. -/
def large (D : Diagram J K) : Diagram J C := ⟨fun j => F.obj (D.obj j), fun e => F.map (D.map e)⟩

/-- Step 3. A limit in the large category whose vertex and legs lie in the subcategory is one there. -/
theorem limitBelow {D : Diagram J K} {k : K} {l : ∀ j, k ⟶ D.obj j}
    (h : Limit (large F D) fun j => F.map (l j)) : Limit D l := by
  refine ⟨fun e => F.map_injective ((F.map_comp _ _).trans (h.cone e)), fun S a ha => ?_⟩
  obtain ⟨u, hu, only⟩ := h.mediate (F.obj S) (fun j => F.map (a j)) fun e =>
    (F.map_comp _ _).symm.trans (congrArg F.map (ha e))
  refine ⟨F.preimage u, fun j => F.map_injective ?_, fun y hy => F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage]
    exact hu j
  · rw [F.map_preimage]
    exact only _ fun j => (F.map_comp _ _).symm.trans (congrArg F.map (hy j))

theorem colimitBelow {D : Diagram J K} {k : K} {l : ∀ j, D.obj j ⟶ k}
    (h : Colimit (large F D) fun j => F.map (l j)) : Colimit D l := by
  refine ⟨fun e => F.map_injective ((F.map_comp _ _).trans (h.cocone e)), fun S a ha => ?_⟩
  obtain ⟨u, hu, only⟩ := h.mediate (F.obj S) (fun j => F.map (a j)) fun e =>
    (F.map_comp _ _).symm.trans (congrArg F.map (ha e))
  refine ⟨F.preimage u, fun j => F.map_injective ?_, fun y hy => F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage]
    exact hu j
  · rw [F.map_preimage]
    exact only _ fun j => (F.map_comp _ _).symm.trans (congrArg F.map (hy j))

/-- Step 3. Replace the vertex of a limit by a copy. -/
theorem renameLimit (copies : Copies F) {D : Diagram J K} (h : HasLimit (large F D)) : HasLimit D := by
  obtain ⟨L, l, hl⟩ := h
  obtain ⟨k, ⟨c⟩⟩ := copies L
  have copy : Limit (large F D) fun j => c.hom ≫ l j :=
    ((LimitCones.copy hl).2 _).mpr ⟨c.hom, inferInstance, fun _ => rfl⟩
  refine ⟨k, fun j => F.preimage (c.hom ≫ l j), limitBelow F ?_⟩
  have same : (fun j => F.map (F.preimage (c.hom ≫ l j))) = fun j => c.hom ≫ l j :=
    funext fun _ => F.map_preimage _
  rwa [same]

/-- Step 3 for colimits. -/
theorem renameColimit (copies : Copies F) {D : Diagram J K} (h : HasColimit (large F D)) : HasColimit D := by
  obtain ⟨L, l, hl⟩ := h
  obtain ⟨k, ⟨c⟩⟩ := copies L
  have cocone : Cocone (large F D) fun j => l j ≫ c.inv := fun e => by
    rw [← Category.assoc, hl.cocone e]
  have copy : Colimit (large F D) fun j => l j ≫ c.inv :=
    ((LimitCones.dual _).2.2.2.1 c.inv hl cocone fun _ => rfl).mpr inferInstance
  refine ⟨k, fun j => F.preimage (l j ≫ c.inv), colimitBelow F ?_⟩
  have same : (fun j => F.map (F.preimage (l j ≫ c.inv))) = fun j => l j ≫ c.inv :=
    funext fun _ => F.map_preimage _
  rwa [same]

/-- Step 4. A product of the subcategory is also a product in the large category. -/
theorem productAbove (copies : Copies F) {X Y P : K} {p : P ⟶ X} {q : P ⟶ Y} (h : Product p q) :
    Product (F.map p) (F.map q) := by
  intro S a b
  obtain ⟨k, ⟨c⟩⟩ := copies S
  obtain ⟨u, ⟨hp, hq⟩, only⟩ := h k (F.preimage (c.hom ≫ a)) (F.preimage (c.hom ≫ b))
  refine ⟨c.inv ≫ F.map u, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [Category.assoc, ← F.map_comp, hp, F.map_preimage, c.inv_hom_id_assoc]
  · rw [Category.assoc, ← F.map_comp, hq, F.map_preimage, c.inv_hom_id_assoc]
  · have same : F.preimage (c.hom ≫ y) = u := only _ ⟨F.map_injective (by simp [hy.1]), F.map_injective (by simp [hy.2])⟩
    rw [← same, F.map_preimage, c.inv_hom_id_assoc]

/-- Step 4. Replace the object of an exponential by a copy. -/
theorem renameExponentials (copies : Copies F) (products : FiniteProducts.HasBinaryProducts K)
    (h : HasExponentials C) : HasExponentials K := by
  intro B K'
  obtain ⟨E, Q, q₁, q₂, ev, hE⟩ := h (F.obj B) (F.obj K')
  obtain ⟨e, ⟨c⟩⟩ := copies E
  obtain ⟨R, r₁, r₂, hR⟩ := products e B
  -- The arrow `c × 1`, and the new evaluation.
  obtain ⟨x, ⟨x₁, x₂⟩, _⟩ := hE.product (F.obj R) (F.map r₁ ≫ c.hom) (F.map r₂)
  refine ⟨e, R, r₁, r₂, F.preimage (x ≫ ev), hR, fun {A P} p₁ p₂ hP f => ?_⟩
  obtain ⟨g, hg, only⟩ := hE.transpose (F.map p₁) (F.map p₂) (productAbove F copies hP) (F.map f)
  -- `ev' ∘ (h' × 1) = ev ∘ ((c ∘ h') × 1)`.
  have key (h' : A ⟶ e) : (∀ m : P ⟶ R, m ≫ r₁ = p₁ ≫ h' → m ≫ r₂ = p₂ → m ≫ F.preimage (x ≫ ev) = f) ↔
      ∀ m : F.obj P ⟶ Q, m ≫ q₁ = F.map p₁ ≫ F.map h' ≫ c.hom → m ≫ q₂ = F.map p₂ → m ≫ ev = F.map f := by
    obtain ⟨m, ⟨m₁, m₂⟩, onlyM⟩ := hR P (p₁ ≫ h') p₂
    have image₁ : (F.map m ≫ x) ≫ q₁ = F.map p₁ ≫ F.map h' ≫ c.hom := by
      rw [Category.assoc, x₁, ← Category.assoc, ← F.map_comp, m₁, F.map_comp, Category.assoc]
    have image₂ : (F.map m ≫ x) ≫ q₂ = F.map p₂ := by rw [Category.assoc, x₂, ← F.map_comp, m₂]
    have value : F.map (m ≫ F.preimage (x ≫ ev)) = (F.map m ≫ x) ≫ ev := by
      rw [F.map_comp, F.map_preimage, Category.assoc]
    constructor
    · intro all n n₁ n₂
      have same : n = F.map m ≫ x :=
        (hE.product _ _ _).unique ⟨n₁, n₂⟩ ⟨image₁, image₂⟩
      rw [same, ← value, all m m₁ m₂]
    · intro all n n₁ n₂
      rw [onlyM n ⟨n₁, n₂⟩]
      exact F.map_injective (value.trans (all _ image₁ image₂))
  refine ⟨F.preimage (g ≫ c.inv), (key _).mpr ?_, fun h' hh => F.map_injective ?_⟩
  · rw [F.map_preimage, Category.assoc, c.inv_hom_id, Category.comp_id]
    exact hg
  · have same : F.map h' ≫ c.hom = g := only _ ((key h').mp hh)
    rw [F.map_preimage, ← same, Category.assoc, c.hom_inv_id, Category.comp_id]

/-- Step 5. Read the members of the two sets of a classifier in another way. -/
theorem renameClassifier (copies : Copies F) {One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr) {a b : K}
    {tr' : a ⟶ b} (i : F.obj a ≅ One) (j : F.obj b ≅ Ω) (same : F.map tr' ≫ j.hom = i.hom ≫ tr) :
    Classifier tr' := by
  have one : Terminal a := fun X => ⟨F.preimage (bang h.one _ ≫ i.inv), fun g => F.map_injective (by
    rw [F.map_preimage, ← bang_only h.one (F.map g ≫ i.hom), Category.assoc, i.hom_inv_id, Category.comp_id])⟩
  -- The two membership conditions say the same.
  have every (S : K) : F.map (everywhere one tr' S) ≫ j.hom = everywhere h.one tr (F.obj S) := by
    rw [everywhere, F.map_comp, Category.assoc, same, ← Category.assoc, everywhere,
      bang_only h.one (F.map (bang one S) ≫ i.hom)]
  have key {S X : K} (s : S ⟶ X) (χ : X ⟶ b) :
      Membership one tr' s χ ↔ Membership h.one tr (F.map s) (F.map χ ≫ j.hom) := by
    have below {T : K} (y : T ⟶ X) : SubobjectMeets.Below y s ↔ SubobjectMeets.Below (F.map y) (F.map s) :=
      ⟨fun ⟨m, hm⟩ => ⟨F.map m, by rw [← F.map_comp, hm]⟩,
        fun ⟨m, hm⟩ => ⟨F.preimage m, F.map_injective (by rw [F.map_comp, F.map_preimage, hm])⟩⟩
    have value {T : K} (y : T ⟶ X) : y ≫ χ = everywhere one tr' T ↔
        F.map y ≫ F.map χ ≫ j.hom = everywhere h.one tr (F.obj T) := by
      rw [← every, ← Category.assoc, ← F.map_comp]
      exact ⟨fun e => by rw [e], fun e => F.map_injective ((cancel_mono j.hom).mp e)⟩
    constructor
    · intro m T y
      obtain ⟨k, ⟨c⟩⟩ := copies T
      have small := m k (F.preimage (c.hom ≫ y))
      have true' : everywhere h.one tr (F.obj k) = c.hom ≫ everywhere h.one tr T := by
        rw [everywhere, ← bang_comp h.one c.hom, Category.assoc, everywhere]
      rw [value, below, F.map_preimage, Category.assoc, true', cancel_epi] at small
      refine small.trans ⟨fun ⟨x, hx⟩ => ⟨c.inv ≫ x, by rw [Category.assoc, hx, c.inv_hom_id_assoc]⟩,
        fun ⟨x, hx⟩ => ⟨c.hom ≫ x, by rw [Category.assoc, hx]⟩⟩
    · intro m T y
      rw [value, below]
      exact m _ _
  refine ⟨one, fun {S X} s hs => ?_⟩
  have mono : Mono (F.map s) := by
    constructor
    intro T y y' e
    obtain ⟨k, ⟨c⟩⟩ := copies T
    have small : F.preimage (c.hom ≫ y) ≫ s = F.preimage (c.hom ≫ y') ≫ s :=
      F.map_injective (by simp [e])
    have images := congrArg F.map (hs.right_cancellation _ _ small)
    rw [F.map_preimage, F.map_preimage] at images
    exact (cancel_epi c.hom).mp images
  have chosen : F.map (F.preimage (h.char (F.map s) mono ≫ j.inv)) ≫ j.hom = h.char (F.map s) mono := by
    rw [F.map_preimage, Category.assoc, j.inv_hom_id, Category.comp_id]
  have pull (χ : X ⟶ b) := test.1 one tr' s χ hs
  refine ⟨F.preimage (h.char (F.map s) mono ≫ j.inv), (pull _).1.mpr ((key s _).mpr ?_), fun χ p => ?_⟩
  · rw [chosen]
    exact h.members _ mono
  · have m := (key s χ).mp ((pull χ).1.mp p)
    apply F.map_injective
    apply (cancel_mono j.hom).mp
    rw [chosen]
    exact h.recognise mono m

end Rename

/-! ### The categories -/

/-- The finite ordinal `{0, …, size - 1}`. -/
structure FinOrd where
  size : ℕ

/-- cat.examples.finite-sets. All functions between finite ordinals. -/
instance : Category.{0} FinOrd where
  Hom m n := Fin m.size → Fin n.size
  id _ := fun x => x
  comp f g := fun x => g (f x)

/-- Finite ordinals are finite sets. -/
def asSets : FinOrd ⥤ FinSets.{0} where
  obj n := ⟨Fin n.size, inferInstance⟩
  map f := arrow f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : asSets.Full := ⟨fun f => ⟨fn f, rfl⟩⟩
instance : asSets.Faithful := ⟨fun h => congrArg fn h⟩

/-- A bijection is an isomorphism of finite sets. -/
def copy {X Y : FinSets.{u}} (e : X.1 ≃ Y.1) : X ≅ Y :=
  ⟨arrow e, arrow e.symm, arrow_eq e.symm_apply_apply, arrow_eq e.apply_symm_apply⟩

theorem ordinalCopies : Copies asSets := fun X => by
  have : Finite X.1 := X.2
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.1
  exact ⟨⟨n⟩, ⟨copy (X := asSets.obj ⟨n⟩) e.symm⟩⟩

/-- The category of finite sets of cat.complete.finite-sets has the same objects and arrows. -/
def other : FinSets.{u} ⥤ CompleteCategories.FinSet.{u} where
  obj X := ⟨X.1, X.2⟩
  map f := fn f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : other.{u}.Full := ⟨fun f => ⟨arrow f, rfl⟩⟩
instance : other.{u}.Faithful := ⟨fun h => arrow_eq (congrFun h)⟩

/-- Step 1. Limits of finite sets. -/
theorem setLimits : FinitelyComplete.{u, u + 1, w, t} FinSets.{u} := fun J _ _ _ D =>
  renameLimit other (fun X => ⟨⟨X.carrier, X.finite⟩, ⟨Iso.refl _⟩⟩) (CompleteCategories.finSetLimits J (large other D))

/-- Step 2. Colimits of finite sets. -/
theorem setColimits : FinitelyCocomplete.{u, u + 1, w, t} FinSets.{u} := by
  refine (fewColimits.{u, u + 1, w, t, 0}).2.1.mpr ⟨⟨⟨PEmpty, inferInstance⟩, fun X => ?_⟩, fun X Y => ?_,
    fun X Y f g => ?_⟩
  · exact ⟨arrow fun x => x.elim, fun _ => arrow_eq fun x => x.elim⟩
  · -- The disjoint union is finite, and it is a coproduct among all sets.
    have : Finite X.1 := X.2
    have : Finite Y.1 := Y.2
    refine ⟨⟨X.1 ⊕ Y.1, inferInstance⟩, arrow Sum.inl, arrow Sum.inr, fun S a b => ?_⟩
    obtain ⟨m, hm, only⟩ := ProductExamples.disjoint_union.{u, u, u}.2.1 X.1 Y.1 S.1 (fn a) (fn b)
    exact ⟨arrow m, ⟨arrow_eq (congrFun hm.1), arrow_eq (congrFun hm.2)⟩, fun y hy =>
      arrow_eq (congrFun (only (fn y) ⟨congrArg fn hy.1, congrArg fn hy.2⟩))⟩
  · -- The classes are finitely many, and they form a coequaliser among all sets.
    have : Finite Y.1 := Y.2
    let R := Arche.Forks.generated (fn f) (fn g)
    have : Finite (Arche.SetQuotients.Classes R) := Finite.of_surjective _ (Arche.SetQuotients.classOnto R)
    obtain ⟨fork, factor⟩ := Arche.Forks.coequaliser (fn f) (fn g)
    refine ⟨⟨Arche.SetQuotients.Classes R, inferInstance⟩, arrow (Arche.SetQuotients.project R),
      arrow_eq (congrFun fork), fun S k hk => ?_⟩
    obtain ⟨m, hm, only⟩ := factor S.1 (fn k) (congrArg fn hk)
    exact ⟨arrow m, arrow_eq (congrFun hm), fun y hy => arrow_eq (congrFun (only (fn y) (congrArg fn hy)))⟩

/-- Step 3. -/
theorem ordinalLimits : FinitelyComplete.{0, 0, w, t} FinOrd ∧ FinitelyCocomplete.{0, 0, w, t} FinOrd :=
  ⟨fun J _ _ _ D => renameLimit asSets ordinalCopies (setLimits J (large asSets D)),
    fun J _ _ _ D => renameColimit asSets ordinalCopies (setColimits J (large asSets D))⟩

/-- Step 4. -/
theorem setExponentials : HasExponentials FinSets.{u} :=
  (CartesianClosedLaws.closed_iff.mp CartesianClosedLaws.examples.{u, u}.1.2).2.2

theorem ordinalExponentials : HasExponentials FinOrd :=
  renameExponentials asSets ordinalCopies
    ((FiniteLimits.finiteLimits.{0, 0, 0, 0} FinOrd).1.mp ordinalLimits.1).2.1 setExponentials

/-- The arrow `1 → 2` that selects 1. -/
def top : (⟨1⟩ : FinOrd) ⟶ ⟨2⟩ := fun _ => 1

/-- Step 5. Read `0` as `∗`, and `1` and `0` as yes and no. -/
theorem ordinalClassifier : Classifier top := by
  obtain ⟨k, _⟩ := ClassifierExamples.someClassifier (P := (Finite : Type → Prop)) inferInstance inferInstance
  let truth : Fin 2 ≃ ULift.{0} Bool :=
    ⟨fun x => ⟨decide (x = 1)⟩, fun b => if b.down then 1 else 0, by decide, by rintro ⟨_ | _⟩ <;> rfl⟩
  let point : Fin 1 ≃ PUnit.{1} :=
    ⟨fun _ => .unit, fun _ => 0, fun x => (Subsingleton.elim _ _ : 0 = x), fun _ => rfl⟩
  exact renameClassifier asSets ordinalCopies k
    (copy (X := asSets.obj ⟨1⟩) (Y := ClassifierExamples.single inferInstance) point)
    (copy (X := asSets.obj ⟨2⟩) (Y := ClassifierExamples.values inferInstance) truth) rfl

/-- Step 6. Finitely many points in every object, and two in one of them. -/
theorem finitelyManyPoints {C : Type u} [Category.{v} C] {T N : C} (one : Terminal T)
    (few : ∀ X : C, Finite (T ⟶ X)) (two : ∃ (X : C) (x y : T ⟶ X), x ≠ y) (z : T ⟶ N) (s : N ⟶ N) :
    ¬ Naturals z s := by
  intro h
  have move : z ≫ s ≠ z := ((trivialNumbers one).2.1 h).2.2.mpr two
  have different := (infinite one h move).2.2.1.1
  have := few N
  refine not_injective_infinite_finite (fun n => place z s n) fun m n same => ?_
  by_contra ne
  exact different m n ne same

/-- cat.numbers.finite-ordinals.proof, all clauses. -/
theorem finiteOrdinals :
    -- Clauses 1 to 5 for finite sets.
    ((FinitelyComplete.{u, u + 1, w, t} FinSets.{u} ∧ FinitelyCocomplete.{u, u + 1, w, t} FinSets.{u}) ∧
      HasExponentials FinSets.{u} ∧ HasClassifier FinSets.{u} ∧
      ((∀ Z : FinSets.{u}, IsEmpty Z.1 → Initial Z) ∧ ¬ Degenerate FinSets.{u}) ∧
      ∀ {T N : FinSets.{u}}, Terminal T → ∀ (z : T ⟶ N) (s : N ⟶ N), ¬ Naturals z s) ∧
    -- Clauses 1 to 5 for finite ordinals.
    ((FinitelyComplete.{0, 0, w, t} FinOrd ∧ FinitelyCocomplete.{0, 0, w, t} FinOrd) ∧
      HasExponentials FinOrd ∧ Classifier top ∧ (Initial (⟨0⟩ : FinOrd) ∧ ¬ Degenerate FinOrd) ∧
      ∀ {T N : FinOrd}, Terminal T → ∀ (z : T ⟶ N) (s : N ⟶ N), ¬ Naturals z s) ∧
    -- Clause 6.
    ∀ {C : Type u} [Category.{v} C] {T : C}, Terminal T → (∀ X : C, Finite (T ⟶ X)) →
      (∃ (X : C) (x y : T ⟶ X), x ≠ y) → ¬ ∃ (N : C) (z : T ⟶ N) (s : N ⟶ N), Naturals z s := by
  have pair : ∀ T : FinSets.{u}, ∃ (X : FinSets.{u}) (x y : single ⟶ X), x ≠ y := fun _ =>
    ⟨⟨ULift Bool, inferInstance⟩, arrow fun _ => ⟨true⟩, arrow fun _ => ⟨false⟩, fun h =>
      Bool.noConfusion (congrArg ULift.down (congrFun (congrArg fn h) .unit))⟩
  refine ⟨⟨⟨setLimits, setColimits⟩, setExponentials, ?_, ⟨?_, ?_⟩, ?_⟩,
    ⟨ordinalLimits, ordinalExponentials, ordinalClassifier, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨_, _, _, (ClassifierExamples.someClassifier (P := Finite) inferInstance inferInstance).choose⟩
  · exact fun Z empty X => ⟨arrow fun x => empty.elim x, fun _ => arrow_eq fun x => empty.elim x⟩
  · intro h
    obtain ⟨X, x, y, ne⟩ := pair single
    obtain ⟨_, only⟩ := h.2 single X
    exact ne ((only x).trans (only y).symm)
  · -- Step 7. A finite set has finitely many points.
    intro T N one z s
    refine finitelyManyPoints one (fun X => ?_) ?_ z s
    · have : Finite X.1 := X.2
      have : Finite T.1 := T.2
      exact Finite.of_injective (fun f : T ⟶ X => fn f) fun _ _ h => arrow_eq (congrFun h)
    · obtain ⟨X, x, y, ne⟩ := pair single
      obtain ⟨b, _⟩ := single_terminal T
      obtain ⟨c, _⟩ := one single
      refine ⟨X, b ≫ x, b ≫ y, fun h => ne ?_⟩
      have back (x : single ⟶ X) : c ≫ b ≫ x = x := by
        rw [← Category.assoc, afterPoint single_terminal, Category.id_comp]
      rw [← back x, h, back]
  · exact fun X => ⟨fun x => x.elim0, fun _ => funext fun x => x.elim0⟩
  · intro h
    obtain ⟨f, only⟩ := h.2 ⟨1⟩ ⟨2⟩
    have same : (fun _ => 0 : (⟨1⟩ : FinOrd) ⟶ ⟨2⟩) = top := (only _).trans (only _).symm
    exact absurd (congrFun same 0) (by decide)
  · intro T N one z s
    refine finitelyManyPoints one (fun X => inferInstanceAs (Finite (Fin T.size → Fin X.size))) ?_ z s
    obtain ⟨c, _⟩ := one ⟨1⟩
    refine ⟨⟨2⟩, fun _ => 0, fun _ => 1, fun h => ?_⟩
    exact absurd (congrFun h (c 0)) (by decide)
  · rintro C _ T one few two ⟨N, z, s, h⟩
    exact finitelyManyPoints one few two z s h

end Arche.Lessons.Category.FiniteOrdinals
