import Arche.Lessons.Category.CartesianClosedLaws
import Arche.Lessons.Category.CountableExponentials
import Arche.Lessons.Category.SeparatingTerminal
import Arche.Lessons.Category.TerminalFactors
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
Certificates for initial objects, degenerate categories and null objects among Cartesian closed
categories (issue 508). In Lean, `f ≫ g` is the prose `g ∘ f`. Everything is counted by transposing.
Mathlib's strict initial objects and its isomorphisms for products and powers with an initial object
are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.InitialInClosed

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects Transposes CartesianClosedLaws

universe v u w

section General

variable {C : Type u} [Category.{v} C]

/-! ### Degenerate categories -/

/-- cat.closed.degenerate. -/
def Degenerate (C : Type u) [Category.{v} C] : Prop :=
  Nonempty C ∧ ∀ X Y : C, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f

/-- cat.closed.degenerate, the paragraph on isomorphisms. -/
theorem degenerate_iso (h : Degenerate C) {X Y : C} (f : X ⟶ Y) : IsIso f := by
  have same {A B : C} (f g : A ⟶ B) : f = g := by
    obtain ⟨k, only⟩ := h.2 A B
    exact (only f).trans (only g).symm
  obtain ⟨g, _⟩ := h.2 Y X
  exact (isIso_iff f).mpr ⟨g, same _ _, same _ _⟩

/-- cat.closed.degenerate. Smith's description, the smallest example, and the category without
objects. -/
theorem degenerate :
    (∀ {C : Type u} [Category.{v} C], Degenerate C → ∀ {X Y : C} (f : X ⟶ Y), IsIso f) ∧
    (∀ {C : Type u} [Category.{v} C], Degenerate C ↔ Nonempty C ∧ SeparatingTerminal.Degenerate C) ∧
    (∀ {C : Type u} [Category.{v} C] (s : C), (∀ X : C, X = s) → (∀ f : s ⟶ s, f = 𝟙 s) → Degenerate C) ∧
    ((∀ X Y : Discrete PEmpty.{u + 1}, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f) ∧
      SeparatingTerminal.Degenerate (Discrete PEmpty.{u + 1}) ∧
      ¬ Degenerate (Discrete PEmpty.{u + 1}) ∧ ¬ CartesianClosed (Discrete PEmpty.{u + 1})) ∧
    ∀ {C : Type u} [Category.{v} C], CartesianClosed C → Nonempty C := by
  have object : ∀ {C : Type u} [Category.{v} C], CartesianClosed C → Nonempty C := fun h =>
    ⟨(provides h).1.choose⟩
  refine ⟨fun {C _} h {_ _} => degenerate_iso h, fun {C _} => ⟨fun h => ⟨h.1, fun X Y => ?_, fun _ _ => degenerate_iso h⟩,
    fun h => ⟨h.1, fun X Y => ?_⟩⟩, fun {C _} s one arrow => ⟨⟨s⟩, fun X Y => ?_⟩,
    ⟨fun X => X.as.elim, ⟨fun X => X.as.elim, fun X => X.as.elim⟩, fun ⟨⟨X⟩, _⟩ => X.as.elim,
      fun h => ?_⟩, object⟩
  · obtain ⟨f, only⟩ := h.2 X Y
    have iso := degenerate_iso h f
    exact ⟨asIso f, trivial, fun i _ => Iso.ext (only i.hom)⟩
  · obtain ⟨i, _, _⟩ := h.2.1 X Y
    exact ⟨i.hom, fun g => (SeparatingTerminal.degenerate_detects h.2).1 g i.hom⟩
  · obtain rfl := one X
    obtain rfl := one Y
    exact ⟨_, arrow⟩
  · obtain ⟨T, _⟩ := (closed_iff.mp h).1
    exact T.as.elim

/-! ### Products and powers with an initial object -/

variable {c : Choice C} {Z : C}

/-- cat.closed.initial.proof, step 1. The arrows `0 × A → K` match the arrows `0 → K^A`. -/
theorem leftInitial (powers : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) (h0 : Initial Z)
    (A : C) : Initial (c.prod Z A) := by
  intro K
  obtain ⟨E, ev, hE⟩ := powers A K
  obtain ⟨g, only⟩ := h0 E
  refine ⟨flat ev g, fun f => ?_⟩
  rw [← only (sharp hE f), flat_sharp hE]

/-- cat.closed.initial.proof, step 2. -/
theorem rightInitial (powers : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) (h0 : Initial Z)
    (A : C) : Initial (c.prod A Z) := by
  obtain ⟨s, _⟩ := Arche.ProductSwap.triangles (c.binary Z A) (c.binary A Z)
  exact (initialCopy s (leftInitial powers h0 A)).1

/-- Two initial objects are isomorphic, cat.quotients.initial-iso. -/
theorem initialsIso {I J : C} (h : Initial I) (h' : Initial J) : Nonempty (I ≅ J) :=
  ((closedUnderIso (Iso.refl I)).2.2 h J).mp h'

/-- cat.closed.initial.proof, step 3. -/
theorem powerTerminal (powers : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) (h0 : Initial Z)
    {A E : C} {ev : c.prod E Z ⟶ A} (hE : IsExp c ev) : Terminal E := by
  intro X
  obtain ⟨f, only⟩ := rightInitial powers h0 X A
  refine ⟨sharp hE f, fun g => ?_⟩
  rw [← only (flat ev g), sharp_flat hE]

/-- cat.closed.initial.proof, step 4. -/
theorem terminalsIso {S T : C} (h : Terminal S) (h' : Terminal T) : Nonempty (S ≅ T) :=
  ⟨⟨(h' S).choose, (h T).choose, sameInto h _ _, sameInto h' _ _⟩⟩

/-- cat.closed.initial.proof, steps 1–4. -/
theorem initial (hC : CartesianClosed C) (c : Choice C) (h0 : Initial Z) (A : C) :
    (Initial (c.prod Z A) ∧ Initial (c.prod A Z) ∧ Nonempty (c.prod A Z ≅ Z) ∧ Nonempty (Z ≅ c.prod Z A)) ∧
    (∃ (E : C) (ev : c.prod E Z ⟶ A), IsExp c ev) ∧
    ∀ {E : C} {ev : c.prod E Z ⟶ A}, IsExp c ev → Terminal E ∧ ∀ T : C, Terminal T → Nonempty (E ≅ T) := by
  have powers := (provides hC).2.2 c
  have l := leftInitial powers h0 A
  have r := rightInitial powers h0 A
  exact ⟨⟨l, r, initialsIso r h0, initialsIso h0 l⟩, powers Z A, fun hE =>
    ⟨powerTerminal powers h0 hE, fun _ hT => terminalsIso (powerTerminal powers h0 hE) hT⟩⟩

/-- cat.closed.initial, the reading in sets. -/
theorem initialSets {Z A : Type u} (empty : IsEmpty Z) : IsEmpty (Z × A) ∧ IsEmpty (A × Z) ∧
    ∃ f : Z → A, ∀ g : Z → A, g = f :=
  ⟨⟨fun p => empty.false p.1⟩, ⟨fun p => empty.false p.2⟩, fun z => empty.elim z,
    fun _ => funext fun z => empty.elim z⟩

/-! ### Arrows into and out of an initial object -/

/-- cat.closed.strict.proof, step 1. `A` is a copy of `A × 0`. -/
theorem copyOfProduct (powers : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) (h0 : Initial Z)
    {A : C} (f : A ⟶ Z) : Inverse (pairing (c.binary A Z) (𝟙 A) f) (c.fst A Z) :=
  ⟨pairing_fst _ _ _, sameFrom (rightInitial powers h0 A) _ _⟩

/-- cat.closed.strict.proof, step 2. -/
theorem strictInitial (powers : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) (h0 : Initial Z)
    {A : C} (f : A ⟶ Z) : Initial A ∧ IsIso f := by
  obtain ⟨one, two⟩ := copyOfProduct powers h0 f
  have hA : Initial A := (initialCopy ⟨_, _, two, one⟩ (rightInitial powers h0 A)).1
  obtain ⟨i⟩ := initialsIso hA h0
  have same : f = i.hom := sameFrom hA _ _
  exact ⟨hA, (isIso_iff f).mpr ⟨i.inv, by rw [same, i.hom_inv_id], by rw [same, i.inv_hom_id]⟩⟩

/-- cat.closed.strict.proof, steps 1–3. -/
theorem strict (hC : CartesianClosed C) (h0 : Initial Z) (A : C) :
    (∀ f : A ⟶ Z, IsIso f) ∧ ∀ m : Z ⟶ A, Mono m := by
  obtain ⟨_, ⟨c⟩, all⟩ := provides hC
  refine ⟨fun f => (strictInitial (all c) h0 f).2, fun m => ⟨fun {X} g h _ => ?_⟩⟩
  -- Step 3. The equation is not used.
  exact sameFrom (strictInitial (all c) h0 g).1 _ _

/-! ### Collapse -/

/-- cat.closed.collapse.proof, step 1. -/
theorem collapseTo (hC : CartesianClosed C) (h0 : Initial Z) {T : C} (hT : Terminal T) (f : T ⟶ Z) :
    Degenerate C := by
  refine ⟨⟨T⟩, fun X => ?_⟩
  obtain ⟨t, _⟩ := hT X
  have iso := (strict hC h0 X).1 (t ≫ f)
  exact (initialCopy (asIso (t ≫ f)).symm h0).1

/-- cat.closed.collapse.proof, steps 1–3, and the remark on null objects. -/
theorem collapse (hC : CartesianClosed C) (h0 : Initial Z) {T : C} (hT : Terminal T) :
    (Nonempty (T ⟶ Z) ↔ Nonempty (Z ≅ T)) ∧ (Nonempty (T ⟶ Z) ↔ ∀ X Y : C, Nonempty (X ≅ Y)) ∧
    (Nonempty (T ⟶ Z) ↔ Degenerate C) ∧ ((∃ N : C, Null N) → Degenerate C) := by
  have ad : Nonempty (T ⟶ Z) → Degenerate C := fun ⟨f⟩ => collapseTo hC h0 hT f
  have dc (h : Degenerate C) (X Y : C) : Nonempty (X ≅ Y) := by
    obtain ⟨f, _⟩ := h.2 X Y
    have iso := degenerate_iso h f
    exact ⟨asIso f⟩
  have ba : Nonempty (Z ≅ T) → Nonempty (T ⟶ Z) := fun ⟨i⟩ => ⟨i.inv⟩
  exact ⟨⟨fun h => dc (ad h) Z T, ba⟩, ⟨fun h => dc (ad h), fun h => ba (h Z T)⟩,
    ⟨ad, fun h => ba (dc h Z T)⟩, fun ⟨N, hi, ht⟩ => collapseTo hC hi ht (𝟙 N)⟩

/-- cat.closed.collapse, the remark on sets. -/
theorem noArrowInSets {Z T : Type u} (h0 : Initial Z) (hT : Terminal T) : IsEmpty (T ⟶ Z) := by
  obtain ⟨t, _⟩ := (terminalSet T).mp hT
  exact ⟨fun f => ((initialSet Z).mp h0).false (f t)⟩

/-! ### Null objects -/

/-- cat.closed.null-object.proof, step 1. -/
theorem oneArrow (c : Choice C) {N B K E : C} (h : Null N) {ev : c.prod E B ⟶ K} (hE : IsExp c ev) :
    ∃ f : B ⟶ K, ∀ g : B ⟶ K, g = f := by
  -- The arrows match the points, and there is one point.
  have every := (names h.2 hE).2
  obtain ⟨p, only⟩ := h.1 E
  obtain ⟨f, _, unique⟩ := every p
  exact ⟨f, fun g => unique g (only _)⟩

/-- The same for an exponential with any product as source of evaluation. -/
theorem oneArrow' (products : FiniteProducts.HasBinaryProducts C) {N B K : C} (h : Null N)
    (H : ∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) :
    ∃ f : B ⟶ K, ∀ g : B ⟶ K, g = f := by
  obtain ⟨c⟩ := chosen products
  obtain ⟨_, _, _, _, _, H⟩ := H
  obtain ⟨_, _, _, hE⟩ := ofExponential c H
  exact oneArrow c h hE

/-- cat.closed.null-object.proof, step 2. -/
theorem nullCollapse (hC : CartesianClosed C) {N : C} (h : Null N) : Degenerate C :=
  ⟨⟨N⟩, fun B K => oneArrow' (closed_iff.mp hC).2.1 h (hC.2 B K)⟩

end General

/-! ### Groups, pointed sets and abelian groups -/

section Algebra

theorem groupProducts : FiniteProducts.HasBinaryProducts GrpCat.{u} :=
  fun G H => ⟨_, _, _, TerminalFactors.groupProduct G H⟩

theorem groupNull : Null (GrpCat.of PUnit.{u + 1}) := (trivialGroupExamples.1 _).2.2.mp fun _ => rfl

/-- cat.closed.null-object.proof, step 3. -/
theorem groups {B K : GrpCat.{u}} (f : B →* K) (nontrivial : f ≠ 1) :
    ¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev := by
  intro H
  obtain ⟨g, only⟩ := oneArrow' groupProducts groupNull H
  have same : GrpCat.ofHom f = GrpCat.ofHom (1 : B →* K) := (only _).trans (only _).symm
  exact nontrivial (congrArg GrpCat.Hom.hom same)

/-- The product of pointed sets, with both projections, cat.closed.null-object.proof, step 4. -/
theorem pointedProducts : FiniteProducts.HasBinaryProducts Pointed.{u} := by
  intro X Y
  refine ⟨⟨X × Y, (X.point, Y.point)⟩, ⟨Prod.fst, rfl⟩, ⟨Prod.snd, rfl⟩, fun S f g => ?_⟩
  refine ⟨⟨fun t => (f.toFun t, g.toFun t), Prod.ext f.map_point g.map_point⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro m ⟨rfl, rfl⟩
  rfl

theorem pointNull : Null (⟨PUnit, .unit⟩ : Pointed.{u}) := pointedNull _ fun _ => rfl

open Classical in
/-- cat.closed.null-object.proof, step 4. -/
theorem pointedSets {B K : Pointed.{u}} (hB : ∃ b : B, b ≠ B.point) (hK : ∃ k : K, k ≠ K.point) :
    ¬ ∃ (E Q : Pointed.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev := by
  intro H
  obtain ⟨b, hb⟩ := hB
  obtain ⟨k, hk⟩ := hK
  obtain ⟨g, only⟩ := oneArrow' pointedProducts pointNull H
  let constant : B ⟶ K := ⟨fun _ => K.point, rfl⟩
  let other : B ⟶ K := ⟨fun x => if x = B.point then K.point else k, ite_eq_left rfl⟩
  have same : constant = other := (only _).trans (only _).symm
  have value : K.point = if b = B.point then K.point else k := congrFun (congrArg Pointed.Hom.toFun same) b
  rw [ite_eq_right hb] at value
  exact hk value.symm

/-- Two members, in a pointed set, give a member different from the base point. -/
theorem other {B : Pointed.{u}} (h : ∃ x y : B, x ≠ y) : ∃ b : B, b ≠ B.point := by
  obtain ⟨x, y, hxy⟩ := h
  by_cases hx : x = B.point
  · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
  · exact ⟨x, hx⟩

/-- cat.closed.null-object, the last paragraph. -/
theorem abelianGroups {B K : Type u} [AddCommGroup B] [AddCommGroup K] (f : B →+ K) (nontrivial : f ≠ 0) :
    (¬ ∃ (E Q : AddCommGrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ AddCommGrpCat.of B) (ev : Q ⟶ AddCommGrpCat.of K),
      Exponential q₁ q₂ ev) ∧
    ((∀ (h h' : B →+ K) (b : B), (h + h') b = h b + h' b) ∧ ∀ (h : B →+ K) (b b' : B), h (b + b') = h b + h b') ∧
    ¬ ∀ p q : (B →+ K) × B, (p + q).1 (p + q).2 = p.1 p.2 + q.1 q.2 := by
  refine ⟨fun H => ?_, ⟨fun _ _ _ => rfl, fun h => h.map_add⟩, fun additive => ?_⟩
  · have products : FiniteProducts.HasBinaryProducts AddCommGrpCat.{u} := fun X Y =>
      ⟨AddCommGrpCat.of (X × Y), AddCommGrpCat.ofHom (AddMonoidHom.fst X Y),
        AddCommGrpCat.ofHom (AddMonoidHom.snd X Y), fun S a b =>
        ⟨AddCommGrpCat.ofHom (a.hom.prod b.hom), ⟨rfl, rfl⟩, by rintro m ⟨rfl, rfl⟩; rfl⟩⟩
    have null : Null (AddCommGrpCat.of PUnit.{u + 1}) := by
      refine ⟨fun X => ⟨AddCommGrpCat.ofHom 0, fun g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)⟩,
        fun X => ⟨AddCommGrpCat.ofHom 0, fun g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => rfl)⟩⟩
      exact g.hom.map_zero
    obtain ⟨g, only⟩ := oneArrow' products null H
    have same : AddCommGrpCat.ofHom f = AddCommGrpCat.ofHom (0 : B →+ K) := (only _).trans (only _).symm
    exact nontrivial (congrArg AddCommGrpCat.Hom.hom same)
  · refine nontrivial (AddMonoidHom.ext fun b => ?_)
    have value := additive (f, 0) (0, b)
    simpa using value

/-- cat.closed.null-object.proof, steps 1–4, and the example. -/
theorem nullObject :
    (∀ {C : Type w} [Category.{v} C], FiniteProducts.HasBinaryProducts C → ∀ {N : C}, Null N →
      (∀ B K : C, (∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) →
        ∃ f : B ⟶ K, ∀ g : B ⟶ K, g = f) ∧
      (CartesianClosed C → Degenerate C)) ∧
    ((∀ {B K : GrpCat.{u}} (f : B →* K), f ≠ 1 →
        ¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
      (∀ G : GrpCat.{u}, (∃ x : G, x ≠ 1) →
        ¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ G) (ev : Q ⟶ G), Exponential q₁ q₂ ev) ∧
      ¬ CartesianClosed GrpCat.{u}) ∧
    ((∀ B K : Pointed.{u}, (∃ x y : B, x ≠ y) → (∃ x y : K, x ≠ y) →
        ¬ ∃ (E Q : Pointed.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
      ¬ CartesianClosed Pointed.{u}) ∧
    -- The example: a homomorphism from ℤ can send 1 to any element.
    ((∀ {K : Type u} [Group K] (k : K), ∃ f : ULift.{u} (Multiplicative ℤ) →* K, f ⟨.ofAdd 1⟩ = k) ∧
      ∀ K : GrpCat.{u}, (∃ k : K, k ≠ 1) → ¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E)
        (q₂ : Q ⟶ GrpCat.of (ULift.{u} (Multiplicative ℤ))) (ev : Q ⟶ K), Exponential q₁ q₂ ev) := by
  have self (G : GrpCat.{u}) (h : ∃ x : G, x ≠ 1) :
      ¬ ∃ (E Q : GrpCat.{u}) (q₁ : Q ⟶ E) (q₂ : Q ⟶ G) (ev : Q ⟶ G), Exponential q₁ q₂ ev := by
    obtain ⟨x, hx⟩ := h
    exact groups (MonoidHom.id G) fun same => hx (DFunLike.congr_fun same x)
  have powers {K : Type u} [Group K] (k : K) : ∃ f : ULift.{u} (Multiplicative ℤ) →* K, f ⟨.ofAdd 1⟩ = k :=
    ⟨(zpowersHom K k).comp (MulEquiv.ulift (α := Multiplicative ℤ)).toMonoidHom, show k ^ (1 : ℤ) = k from zpow_one k⟩
  have pointed (B K : Pointed.{u}) (hB : ∃ x y : B, x ≠ y) (hK : ∃ x y : K, x ≠ y) :=
    pointedSets (other hB) (other hK)
  refine ⟨fun {C _} products {N} h => ⟨fun _ _ H => oneArrow' products h H, fun hC => nullCollapse hC h⟩,
    ⟨fun f => groups f, self, fun hC => ?_⟩, ⟨pointed, fun hC => ?_⟩, powers, fun K ⟨k, hk⟩ => ?_⟩
  · exact self (GrpCat.of (ULift.{u} (Multiplicative ℤ)))
      ⟨⟨.ofAdd 1⟩, fun h => absurd (congrArg (fun x => Multiplicative.toAdd (ULift.down x)) h) (by decide)⟩ (hC.2 _ _)
  · let two : Pointed.{u} := ⟨ULift Bool, ⟨true⟩⟩
    have different : ∃ x y : two, x ≠ y := ⟨⟨true⟩, ⟨false⟩, fun h => Bool.noConfusion (congrArg ULift.down h)⟩
    exact pointed two two different different (hC.2 _ _)
  · obtain ⟨f, hf⟩ := powers k
    exact groups (B := GrpCat.of (ULift.{u} (Multiplicative ℤ))) f
      fun same => hk (hf.symm.trans (DFunLike.congr_fun same _))

/-- cat.closed.examples, the last paragraph: finite products, and not all exponentials. -/
theorem notOnTheList :
    (FiniteProducts.HasFiniteProducts GrpCat.{u} ∧ ¬ CartesianClosed GrpCat.{u}) ∧
    (FiniteProducts.HasFiniteProducts Pointed.{u} ∧ ¬ CartesianClosed Pointed.{u}) ∧
    FiniteProducts.HasFiniteProducts CountableExponentials.Count.{u} ∧
      ¬ HasExponentials CountableExponentials.Count.{u} := by
  refine ⟨⟨FiniteProducts.finiteProducts.{u, u + 1, 0}.2.2.2.mpr ⟨⟨_, groupNull.2⟩, groupProducts⟩,
      (nullObject.{0, u, 0}.2.1).2.2⟩,
    ⟨FiniteProducts.finiteProducts.{u, u + 1, 0}.2.2.2.mpr ⟨⟨_, pointNull.2⟩, pointedProducts⟩,
      (nullObject.{0, u, 0}.2.2.1).2⟩,
    FiniteProducts.finiteProducts.{u, u + 1, 0}.2.2.2.mpr ⟨⟨⟨PUnit, inferInstance⟩, fun X =>
      ⟨CountableExponentials.arrow fun _ => PUnit.unit, fun g => CountableExponentials.arrow_eq fun _ => rfl⟩⟩,
      fun X Y => ⟨_, _, _, CountableExponentials.countChoice.binary X Y⟩⟩,
    CountableExponentials.countableSets.1⟩

/-- cat.closed.strict. The pairs of integers with an even difference. -/
def evenPairs : Subring (ℤ × ℤ) where
  carrier := {p | 2 ∣ p.1 - p.2}
  mul_mem' {a b} ha hb := by
    have h : (a * b).1 - (a * b).2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by
      rw [Prod.fst_mul, Prod.snd_mul]
      ring
    exact (congrArg (2 ∣ ·) h).mpr (dvd_add (Dvd.dvd.mul_right ha _) (Dvd.dvd.mul_left hb _))
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    have h : (a + b).1 - (a + b).2 = (a.1 - a.2) + (b.1 - b.2) := by
      rw [Prod.fst_add, Prod.snd_add]
      ring
    exact (congrArg (2 ∣ ·) h).mpr (dvd_add ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have h : (-a).1 - (-a).2 = -(a.1 - a.2) := by
      rw [Prod.fst_neg, Prod.snd_neg]
      ring
    exact (congrArg (2 ∣ ·) h).mpr (dvd_neg.mpr ha)

/-- cat.closed.strict, the last paragraph. Both clauses can fail in other categories. -/
theorem strictFails :
    (∀ G : GrpCat.{u}, ∃ f : G ⟶ GrpCat.of PUnit, ∀ g, g = f) ∧ Initial (GrpCat.of PUnit.{u + 1}) ∧
    (∃ f : GrpCat.of (Multiplicative (ZMod 2)) ⟶ GrpCat.of PUnit, ¬ IsIso f) ∧
    (Initial (RingCat.of ℤ) ∧ ∀ m : RingCat.of ℤ ⟶ RingCat.of (ZMod 2),
      ¬ Function.Injective m.hom ∧ ¬ Mono m ∧
      RingCat.ofHom ((RingHom.fst ℤ ℤ).comp evenPairs.subtype) ≫ m =
        RingCat.ofHom ((RingHom.snd ℤ ℤ).comp evenPairs.subtype) ≫ m) := by
  refine ⟨groupNull.2, groupNull.1, ⟨(groupNull.2 _).choose, fun iso => ?_⟩,
    arrowsToInitialSolution.{0}.2.2.2.1, fun m => ?_⟩
  · obtain ⟨g, one, _⟩ := (isIso_iff _).mp iso
    have all (x : Multiplicative (ZMod 2)) : x = 1 := by
      have value : g.hom ((groupNull.2 (GrpCat.of (Multiplicative (ZMod 2)))).choose.hom x) = x :=
        DFunLike.congr_fun (congrArg GrpCat.Hom.hom one) x
      rw [← value]
      exact g.hom.map_one
    exact absurd (all (.ofAdd 1)) (by decide)
  · have value (n : ℤ) : m.hom n = (n : ZMod 2) := map_intCast m.hom n
    have equal : RingCat.ofHom ((RingHom.fst ℤ ℤ).comp evenPairs.subtype) ≫ m =
        RingCat.ofHom ((RingHom.snd ℤ ℤ).comp evenPairs.subtype) ≫ m := by
      refine RingCat.hom_ext (RingHom.ext fun p => ?_)
      change m.hom p.1.1 = m.hom p.1.2
      rw [value, value]
      exact ((ZMod.intCast_eq_intCast_iff_dvd_sub p.1.2 p.1.1 2).mpr p.2).symm
    refine ⟨fun injective => ?_, fun mono => ?_, equal⟩
    · have same : m.hom (2 : ℤ) = m.hom (0 : ℤ) := by rw [value, value]; decide
      exact absurd (injective same) (by decide)
    · have same := (cancel_mono m).mp equal
      have value := DFunLike.congr_fun (congrArg RingCat.Hom.hom same) ⟨((2 : ℤ), (0 : ℤ)), by
        change (2 : ℤ) ∣ 2 - 0
        decide⟩
      exact absurd (show (2 : ℤ) = 0 from value) (by decide)

end Algebra

/-! ### No initial object -/

section NotPositive

open ProductExamples ExponentialExamples

/-- cat.closed.no-initial. The integers that are not positive. -/
abbrev NotPositive : Type := {x : ℤ // x ≤ 0}

/-- The same as a category. -/
abbrev Descending : Type := ThinOb (P := NotPositive) (r := (· ≤ ·)) le_refl fun _ _ _ => le_trans

/-- cat.closed.no-initial. -/
theorem noInitial :
    (∀ x : NotPositive, x ≤ ⟨0, le_rfl⟩) ∧ (∀ x y : NotPositive, IsMeet (· ≤ ·) x y (min x y)) ∧
    (∀ b k x : NotPositive, (k < b → (min x b ≤ k ↔ x ≤ k)) ∧ (b ≤ k → (min x b ≤ k ↔ x ≤ ⟨0, le_rfl⟩))) ∧
    CartesianClosed Descending ∧ (¬ ∃ I : Descending, Initial I) ∧
    (∃ I : Numbers, Initial I) ∧ ¬ (∃ T : Numbers, Terminal T) ∧
    ∀ b k : ℕ, b ≤ k → ¬ ∃ (e Q : Numbers) (q₁ : Q ⟶ e) (q₂ : Q ⟶ (show Numbers from b))
      (ev : Q ⟶ (show Numbers from k)), Exponential q₁ q₂ ev := by
  have top (x : NotPositive) : x ≤ ⟨0, le_rfl⟩ := x.2
  have meet (x y : NotPositive) : IsMeet (· ≤ ·) x y (min x y) :=
    ⟨⟨min_le_left x y, min_le_right x y⟩, fun _ h k => le_min h k⟩
  have test (b k x : NotPositive) :
      (k < b → (min x b ≤ k ↔ x ≤ k)) ∧ (b ≤ k → (min x b ≤ k ↔ x ≤ ⟨0, le_rfl⟩)) :=
    ⟨fun h => ⟨fun hx => (min_le_iff.mp hx).resolve_right (not_le.mpr h), fun hx => (min_le_left x b).trans hx⟩,
      fun h => ⟨fun _ => top x, fun _ => (min_le_right x b).trans h⟩⟩
  have power (b k e : NotPositive) (h : ∀ x, min x b ≤ k ↔ x ≤ e) :=
    (preorder_exp le_refl (fun _ _ _ => le_trans) meet b k e).mpr
      ((two_way le_refl (fun _ _ _ => le_trans) meet b k e).mp h)
  refine ⟨top, meet, test, closed_iff.mpr ⟨⟨(⟨0, le_rfl⟩ : NotPositive), fun x => ⟨⟨top x⟩, fun _ => Thin.ends _ _⟩⟩,
    fun x y => ⟨_, (product_iff le_refl (fun _ _ _ => le_trans) x y _).mpr (meet x y)⟩, fun b k => ?_⟩, ?_,
    ⟨(0 : ℕ), fun n => ⟨⟨Nat.zero_le n⟩, fun _ => Thin.ends _ _⟩⟩, missing.2.1.2.2, fun b k h H => ?_⟩
  · rcases lt_or_ge (show NotPositive from k) (show NotPositive from b) with h | h
    · exact ⟨_, _, _, _, power b k k fun x => (test b k x).1 h⟩
    · exact ⟨_, _, _, _, power b k ⟨0, le_rfl⟩ fun x => (test b k x).2 h⟩
  · rintro ⟨I, hI⟩
    let i : NotPositive := I
    -- The number I - 1 is smaller.
    have below : i ≤ ⟨i.1 - 1, by have := i.2; omega⟩ := (hI _).choose.holds
    have : i.1 ≤ i.1 - 1 := below
    omega
  · exact absurd ((missing.2.1.1 b k).mp H) (not_lt.mpr h)

end NotPositive

/-- x.cat.closed.initial.solution, parts (a) to (f). In part (f) the general result of part (e) is
applied to two objects that are not isomorphic. -/
theorem solution :
    (∀ {C : Type w} [Category.{v} C], CartesianClosed C → ∀ {Z T : C}, Initial Z → Terminal T →
      (∀ (c : Choice C) (A : C), (Nonempty (c.prod A Z ≅ Z) ∧ Nonempty (Z ≅ c.prod Z A)) ∧
        ∀ {E : C} {ev : c.prod E Z ⟶ A}, IsExp c ev → Nonempty (E ≅ T)) ∧
      (∀ {A : C} (f : A ⟶ Z), IsIso f) ∧ (∀ {A : C} (m : Z ⟶ A), Mono m) ∧
      (Nonempty (T ⟶ Z) ↔ ∀ X Y : C, Nonempty (X ≅ Y))) ∧
    ¬ CartesianClosed GrpCat.{u} ∧ ¬ CartesianClosed Pointed.{u} := by
  refine ⟨fun {C _} hC {Z T} h0 hT => ⟨fun c A => ⟨(initial hC c h0 A).1.2.2, fun hE =>
    ((initial hC c h0 A).2.2 hE).2 _ hT⟩, fun {A} => (strict hC h0 A).1, fun {A} => (strict hC h0 A).2,
    (collapse hC h0 hT).2.1⟩, fun hC => ?_, fun hC => ?_⟩
  · -- The group with one element and the group of integers.
    obtain ⟨i⟩ := (collapse hC groupNull.1 groupNull.2).2.1.mp ⟨𝟙 _⟩
      (GrpCat.of (ULift.{u} (Multiplicative ℤ))) (GrpCat.of PUnit)
    have one (x : ULift.{u} (Multiplicative ℤ)) : x = 1 := by
      have back : i.inv.hom (i.hom.hom x) = x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom i.hom_inv_id) x
      rw [← back]
      exact i.inv.hom.map_one
    exact absurd (congrArg (fun x => Multiplicative.toAdd (ULift.down x)) (one ⟨.ofAdd 1⟩)) (by decide)
  · obtain ⟨i⟩ := (collapse hC pointNull.1 pointNull.2).2.1.mp ⟨𝟙 _⟩
      (⟨ULift Bool, ⟨true⟩⟩ : Pointed.{u}) ⟨PUnit, .unit⟩
    have one (x : ULift.{u} Bool) : x = ⟨true⟩ := by
      have back : i.inv.toFun (i.hom.toFun x) = x := congrFun (congrArg Pointed.Hom.toFun i.hom_inv_id) x
      rw [← back]
      exact i.inv.map_point
    exact Bool.noConfusion (congrArg ULift.down (one ⟨false⟩))

end Arche.Lessons.Category.InitialInClosed
