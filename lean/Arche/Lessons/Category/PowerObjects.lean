import Arche.Lessons.Category.Classifiers
import Arche.Lessons.Category.FamiliarLimits
import Arche.Lessons.Category.TerminalFactors
import Arche.Lessons.Category.Transposes

/-!
Power objects (issue 524). In Lean, `f ≫ g` is the prose `g ∘ f`. A power object of `Y` uses only the
products `X × Y` with `Y`, so only these are chosen, as `With C Y`. Both projections are named and not
their order, so `Y × X` is such a choice too. Mathlib's power objects, its classifiers, its exponentials
and its pasting lemmas are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PowerObjects

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects SubobjectMeets Classifiers Transposes

attribute [local instance] Monic.setoid

universe v u

/-! ### The definition -/

/-- A product `X × Y` for every `X`, with `Y` fixed. -/
structure With (C : Type u) [Category.{v} C] (Y : C) where
  prod : C → C
  fst : ∀ X, prod X ⟶ X
  snd : ∀ X, prod X ⟶ Y
  binary : ∀ X, Binary (fst X) (snd X)

section General

variable {C : Type u} [Category.{v} C] {Y P N P' N' R X X' : C}

/-- The products with `Y` in a choice of all products. -/
def beside (c : Choice C) (Y : C) : With C Y :=
  ⟨fun X => c.prod X Y, fun X => c.fst X Y, fun X => c.snd X Y, fun X => c.binary X Y⟩

/-- The products with `Y` as the first factor. -/
def before (c : Choice C) (Y : C) : With C Y :=
  ⟨fun X => c.prod Y X, fun X => c.snd Y X, fun X => c.fst Y X,
    fun X => FiniteProducts.mirror (c.binary Y X)⟩

/-- The arrow `f × 1_Y`. -/
noncomputable def With.along (p : With C Y) (f : X ⟶ X') : p.prod X ⟶ p.prod X' :=
  times (p.binary X) (p.binary X') f (𝟙 Y)

theorem along_beside (c : Choice C) (f : X ⟶ X') : (beside c Y).along f = cross c f Y := rfl

theorem along_fst (p : With C Y) (f : X ⟶ X') : p.along f ≫ p.fst X' = p.fst X ≫ f := times_fst _ _ _ _

theorem along_snd (p : With C Y) (f : X ⟶ X') : p.along f ≫ p.snd X' = p.snd X := by
  rw [With.along, times_snd, Category.comp_id]

theorem along_id (p : With C Y) (X : C) : p.along (𝟙 X) = 𝟙 (p.prod X) := (interchange (p.binary X)).1

theorem along_comp (p : With C Y) {X'' : C} (f : X ⟶ X') (g : X' ⟶ X'') :
    p.along (f ≫ g) = p.along f ≫ p.along g := by
  have law := (interchange (p.binary X)).2.1 (p.binary X') (p.binary X'') f g (𝟙 Y) (𝟙 Y)
  rw [Category.comp_id] at law
  exact law.symm

/-- The property of `f` in cat.power-objects.power-object: for some `g`, the legs `r` and `g` are a
pullback of `f × 1_Y` and `ε`. -/
def Belongs (p : With C Y) (ε : N ⟶ p.prod P) (r : R ⟶ p.prod X) (f : X ⟶ P) : Prop :=
  ∃ g : R ⟶ N, Pullback (p.along f) ε r g

/-- cat.power-objects.power-object. -/
structure PowerObject (p : With C Y) (ε : N ⟶ p.prod P) : Prop where
  mono : Mono ε
  only : ∀ {R X : C} (r : R ⟶ p.prod X), Mono r → ∃ f : X ⟶ P, Belongs p ε r f ∧
    ∀ f' : X ⟶ P, Belongs p ε r f' → f' = f

/-- Every object has a power object. -/
def HasPowerObjects (C : Type u) [Category.{v} C] : Prop :=
  ∀ Y : C, ∃ (p : With C Y) (P N : C) (ε : N ⟶ p.prod P), PowerObject p ε

variable {p : With C Y} {ε : N ⟶ p.prod P}

/-- The arrow `f_r`. -/
noncomputable def PowerObject.of (h : PowerObject p ε) (r : Monic (p.prod X)) : X ⟶ P :=
  (h.only r.arrow r.mono).choose

theorem PowerObject.belongs (h : PowerObject p ε) (r : Monic (p.prod X)) : Belongs p ε r.arrow (h.of r) :=
  (h.only r.arrow r.mono).choose_spec.1

theorem PowerObject.unique (h : PowerObject p ε) (r : Monic (p.prod X)) {f : X ⟶ P}
    (b : Belongs p ε r.arrow f) : f = h.of r := (h.only r.arrow r.mono).choose_spec.2 f b

/-! ### Renaming the target of a subobject -/

/-- A pullback square stays one when the two objects below are replaced by copies. -/
theorem carried {A B A' B' R R' : C} {k : A' ⟶ A} {r : R ⟶ A} {r' : R' ⟶ A'} {q : R' ⟶ R}
    (h : Pullback k r r' q) (i : A ≅ B) (i' : A' ≅ B') {k' : B' ⟶ B} (sq : k ≫ i.hom = i'.hom ≫ k') :
    Pullback k' (r ≫ i.hom) (r' ≫ i'.hom) q := by
  refine ⟨?_, fun T a b e => ?_⟩
  · calc
      (r' ≫ i'.hom) ≫ k' = r' ≫ k ≫ i.hom := by rw [Category.assoc, sq]
      _ = (q ≫ r) ≫ i.hom := by rw [← Category.assoc, h.comm]
      _ = q ≫ r ≫ i.hom := Category.assoc _ _ _
  · have pair : (a ≫ i'.inv) ≫ k = b ≫ r := by
      apply (cancel_mono i.hom).mp
      calc
        ((a ≫ i'.inv) ≫ k) ≫ i.hom = a ≫ i'.inv ≫ i'.hom ≫ k' := by
          rw [Category.assoc, Category.assoc, sq]
        _ = a ≫ k' := by rw [← Category.assoc i'.inv, i'.inv_hom_id, Category.id_comp]
        _ = (b ≫ r) ≫ i.hom := by rw [e, Category.assoc]
    obtain ⟨x, hx, only⟩ := h.mediate T _ _ pair
    refine ⟨x, ⟨?_, hx.2⟩, fun y hy => only y ⟨?_, hy.2⟩⟩
    · rw [← Category.assoc, hx.1, Category.assoc, i'.inv_hom_id, Category.comp_id]
    · rw [← hy.1, Category.assoc, Category.assoc, i'.hom_inv_id, Category.comp_id]

/-- A subobject of `A`, read as a subobject of a copy of `A`. -/
def moved {A B : C} (i : A ≅ B) (r : Monic A) : Monic B :=
  ⟨r.source, r.arrow ≫ i.hom, SubobjectMeets.diagonal_mono r.mono ⟨fun _ _ e => (cancel_mono i.hom).mp e⟩⟩

theorem movedLe {A B : C} (i : A ≅ B) (r s : Monic A) : (moved i r).Le (moved i s) ↔ r.Le s := by
  have cancel (f : r.source ⟶ s.source) : f ≫ s.arrow ≫ i.hom = r.arrow ≫ i.hom ↔ f ≫ s.arrow = r.arrow := by
    rw [← Category.assoc, cancel_mono]
  exact exists_congr cancel

theorem movedSame {A B : C} (i : A ≅ B) (r s : Monic A) : moved i r ≈ moved i s ↔ r ≈ s :=
  and_congr (movedLe i r s) (movedLe i s r)

theorem movedBack {A B : C} (i : A ≅ B) (s : Monic B) : moved i (moved i.symm s) ≈ s := by
  have e : (s.arrow ≫ i.inv) ≫ i.hom = s.arrow := by
    rw [Category.assoc, i.inv_hom_id, Category.comp_id]
  exact ⟨⟨𝟙 _, (Category.id_comp _).trans e.symm⟩, ⟨𝟙 _, (Category.id_comp _).trans e⟩⟩

/-! ### Which products are used -/

/-- The isomorphism `θ_X` that respects the projections. -/
noncomputable def change (p p' : With C Y) (X : C) : p.prod X ≅ p'.prod X :=
  (comparison (p.binary X) (p'.binary X)).exists.choose

theorem change_fst (p p' : With C Y) (X : C) : (change p p' X).hom ≫ p'.fst X = p.fst X :=
  (comparison (p.binary X) (p'.binary X)).exists.choose_spec.1

theorem change_snd (p p' : With C Y) (X : C) : (change p p' X).hom ≫ p'.snd X = p.snd X :=
  (comparison (p.binary X) (p'.binary X)).exists.choose_spec.2

/-- cat.power-objects.power-object, `θ_PY ∘ (f × 1_Y) = (f ×' 1_Y) ∘ θ_X`. -/
theorem change_along (p p' : With C Y) (f : X ⟶ X') :
    p.along f ≫ (change p p' X').hom = (change p p' X).hom ≫ p'.along f := by
  refine sameReadings (p'.binary X') _ _ ?_ ?_
  · rw [Category.assoc, change_fst, along_fst, Category.assoc, along_fst, ← Category.assoc, change_fst]
  · rw [Category.assoc, change_snd, along_snd, Category.assoc, along_snd, change_snd]

theorem belongsOther (p p' : With C Y) (ε : N ⟶ p.prod P) (r : R ⟶ p.prod X) (f : X ⟶ P)
    (b : Belongs p ε r f) : Belongs p' (ε ≫ (change p p' P).hom) (r ≫ (change p p' X).hom) f :=
  b.imp fun _ h => carried h _ _ (change_along p p' f)

theorem changeBack (p p' : With C Y) (X : C) : (change p p' X).hom ≫ (change p' p X).hom = 𝟙 _ := by
  refine sameReadings (p.binary X) _ _ ?_ ?_
  · rw [Category.assoc, change_fst, change_fst, Category.id_comp]
  · rw [Category.assoc, change_snd, change_snd, Category.id_comp]

theorem other (h : PowerObject p ε) (p' : With C Y) : PowerObject p' (ε ≫ (change p p' P).hom) := by
  have back {A X : C} (r : A ⟶ p'.prod X) : (r ≫ (change p' p X).hom) ≫ (change p p' X).hom = r := by
    rw [Category.assoc, changeBack, Category.comp_id]
  have forth {A X : C} (r : A ⟶ p.prod X) : (r ≫ (change p p' X).hom) ≫ (change p' p X).hom = r := by
    rw [Category.assoc, changeBack, Category.comp_id]
  refine ⟨(moved (change p p' P) ⟨N, ε, h.mono⟩).mono, fun {R X} r hr => ?_⟩
  obtain ⟨f, b, only⟩ := h.only _ (moved (change p' p X) ⟨R, r, hr⟩).mono
  refine ⟨f, ?_, fun f' b' => only f' ?_⟩
  · have := belongsOther p p' ε _ f b
    change Belongs p' _ ((r ≫ _) ≫ _) f at this
    rwa [back] at this
  · have := belongsOther p' p _ r f' b'
    rwa [forth] at this

/-- cat.power-objects.power-object, the choice of products. -/
theorem otherProducts (p p' : With C Y) (ε : N ⟶ p.prod P) :
    PowerObject p ε ↔ PowerObject p' (ε ≫ (change p p' P).hom) := by
  refine ⟨fun h => other h p', fun h => ?_⟩
  have := other h p
  rwa [Category.assoc, changeBack, Category.comp_id] at this

/-! ### cat.power-objects.unique -/

/-- cat.power-objects.unique.proof step 2, one of the two composites. -/
theorem thereAndBack {ε' : N' ⟶ p.prod P'} (h : PowerObject p ε) {j : P ⟶ P'} {k : P' ⟶ P}
    (hj : Belongs p ε' ε j) (hk : Belongs p ε ε' k) : j ≫ k = 𝟙 P := by
  obtain ⟨_, left⟩ := hj
  obtain ⟨_, right⟩ := hk
  have pasted : Belongs p ε ε (j ≫ k) := by
    have := PastingAndSlices.paste right left
    rw [← along_comp] at this
    exact ⟨_, this⟩
  have home : Belongs p ε ε (𝟙 P) := by
    refine ⟨𝟙 N, ?_⟩
    rw [along_id]
    exact alongIdentity ε
  exact (h.unique ⟨N, ε, h.mono⟩ pasted).trans (h.unique ⟨N, ε, h.mono⟩ home).symm

/-- cat.power-objects.unique.proof. The last clause is the remark on a pullback along an identity. -/
theorem unique {ε' : N' ⟶ p.prod P'} (h : PowerObject p ε) (h' : PowerObject p ε') :
    (∃ j : P ≅ P', Belongs p ε' ε j.hom ∧ ∀ j' : P ⟶ P', Belongs p ε' ε j' → j' = j.hom) ∧
    Pullback (𝟙 (p.prod P)) ε ε (𝟙 N) := by
  -- Step 1.
  have hj := h'.belongs ⟨N, ε, h.mono⟩
  have hk := h.belongs ⟨N', ε', h'.mono⟩
  -- Step 2.
  exact ⟨⟨⟨_, _, thereAndBack h hj hk, thereAndBack h' hk hj⟩, hj, fun _ => h'.unique ⟨N, ε, h.mono⟩⟩,
    alongIdentity ε⟩

/-! ### cat.power-objects.matching -/

/-- cat.power-objects.matching.proof step 1. -/
theorem equivalent (h : PowerObject p ε) (r r' : Monic (p.prod X)) : r ≈ r' ↔ h.of r = h.of r' := by
  constructor
  · intro e
    obtain ⟨v, iso, hv⟩ := (Subobjects.equivalentIff r' r).1.mp (Setoid.symm e)
    obtain ⟨g, pb⟩ := h.belongs r
    refine h.unique r' ⟨v ≫ g, ?_⟩
    have := PullbackLaws.copy pb v iso
    rwa [hv] at this
  · intro e
    obtain ⟨g, pb⟩ := h.belongs r
    obtain ⟨g', pb'⟩ := h.belongs r'
    rw [← e] at pb'
    obtain ⟨v, hv, iso, _⟩ := (PullbackLaws.unique pb pb').1
    exact Setoid.symm ((Subobjects.equivalentIff r' r).1.mpr ⟨v, iso, hv.1⟩)

/-- cat.power-objects.matching.proof step 2. -/
theorem pulling (h : PowerObject p ε) (k : X' ⟶ X) (r : Monic (p.prod X)) {R' : C}
    {r' : R' ⟶ p.prod X'} {q : R' ⟶ r.source} (pb : Pullback (p.along k) r.arrow r' q) :
    ∃ m : Mono r', h.of ⟨R', r', m⟩ = k ≫ h.of r := by
  have m : Mono r' := PullbackLaws.monic pb r.mono
  obtain ⟨g, right⟩ := h.belongs r
  have pasted := PastingAndSlices.paste right pb
  rw [← along_comp] at pasted
  exact ⟨m, (h.unique ⟨R', r', m⟩ ⟨_, pasted⟩).symm⟩

/-- cat.power-objects.matching.proof step 3. Only the pullback of `f × 1` and `ε` is used. -/
theorem every (h : PowerObject p ε) (f : X ⟶ P)
    (pull : ∃ (R : C) (r : R ⟶ p.prod X) (g : R ⟶ N), Pullback (p.along f) ε r g) :
    ∃ r : Monic (p.prod X), h.of r = f ∧ ∀ r' : Monic (p.prod X), h.of r' = f → r' ≈ r := by
  obtain ⟨R, r, g, pb⟩ := pull
  let m : Monic (p.prod X) := ⟨R, r, PullbackLaws.monic pb h.mono⟩
  have e : h.of m = f := (h.unique m ⟨g, pb⟩).symm
  exact ⟨m, e, fun r' hr' => (equivalent h r' m).mpr (hr'.trans e.symm)⟩

/-- The projection `π : 1 × Y ⟶ Y`, an isomorphism. -/
noncomputable def dropOne {One : C} (one : Terminal One) (p : With C Y) : p.prod One ≅ Y :=
  have inv := TerminalFactors.dropFirst one (bang one Y) (p.binary One)
  ⟨p.snd One, _, inv.1, inv.2⟩

/-- The point `⌜s⌝` of a subobject of `Y`. -/
noncomputable def PowerObject.name (h : PowerObject p ε) {One : C} (one : Terminal One) (s : Monic Y) :
    One ⟶ P := h.of (moved (dropOne one p).symm s)

/-- cat.power-objects.matching.proof, all clauses. The last one is the sentence that classes match
arrows, and classes of subobjects of `Y` match points. -/
theorem matching (h : PowerObject p ε) :
    (∀ {X : C} (r r' : Monic (p.prod X)), r ≈ r' ↔ h.of r = h.of r') ∧
    (∀ {X X' R' : C} (k : X' ⟶ X) (r : Monic (p.prod X)) (r' : R' ⟶ p.prod X') (q : R' ⟶ r.source),
      Pullback (p.along k) r.arrow r' q → ∃ m : Mono r', h.of ⟨R', r', m⟩ = k ≫ h.of r) ∧
    (TradingLimits.HasPullbacks C → ∀ {X : C} (f : X ⟶ P), ∃ r : Monic (p.prod X), h.of r = f ∧
      ∀ r' : Monic (p.prod X), h.of r' = f → r' ≈ r) ∧
    (∀ {One : C} (one : Terminal One), IsIso (p.snd One) ∧
      (∀ s : Monic Y, (moved (dropOne one p).symm s).arrow ≫ p.snd One = s.arrow) ∧
      (∀ s s' : Monic Y, s ≈ s' ↔ h.name one s = h.name one s') ∧
      (TradingLimits.HasPullbacks C → ∀ x : One ⟶ P, ∃ s : Monic Y, h.name one s = x)) ∧
    (TradingLimits.HasPullbacks C →
      (∀ X : C, ∃ F : SubobjectMeets.Sub (p.prod X) → (X ⟶ P), Function.Bijective F ∧
        ∀ r, F (cls r) = h.of r) ∧
      ∀ {One : C} (one : Terminal One), ∃ F : SubobjectMeets.Sub Y → (One ⟶ P), Function.Bijective F ∧
        ∀ s, F (cls s) = h.name one s) := by
  -- Step 4.
  have names {One : C} (one : Terminal One) (s s' : Monic Y) : s ≈ s' ↔ h.name one s = h.name one s' :=
    (movedSame (dropOne one p).symm s s').symm.trans (equivalent h _ _)
  have points (all : TradingLimits.HasPullbacks C) {One : C} (one : Terminal One) (x : One ⟶ P) :
      ∃ s : Monic Y, h.name one s = x := by
    obtain ⟨r, hr, _⟩ := every h x (all _ _)
    exact ⟨moved (dropOne one p) r, ((equivalent h _ _).mp (movedBack (dropOne one p).symm r)).trans hr⟩
  have classes {Z : C} {A : Type v} (G : Monic Z → A) (same : ∀ r s, r ≈ s ↔ G r = G s)
      (onto : ∀ a, ∃ r, G r = a) :
      ∃ F : SubobjectMeets.Sub Z → A, Function.Bijective F ∧ ∀ r, F (cls r) = G r := by
    refine ⟨Quotient.lift G fun r s e => (same r s).mp e, ⟨fun a b e => ?_, fun a => ?_⟩, fun _ => rfl⟩
    · obtain ⟨r, rfl⟩ := Quotient.exists_rep a
      obtain ⟨s, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((same r s).mpr e)
    · exact (onto a).elim fun r hr => ⟨cls r, hr⟩
  refine ⟨equivalent h, fun k r _ _ => pulling h k r, fun all _ f => every h f (all _ _), fun one =>
    ⟨⟨(dropOne one p).inv, (dropOne one p).hom_inv_id, (dropOne one p).inv_hom_id⟩, fun s => ?_, names one,
      fun all => points all one⟩, fun all => ⟨fun X => classes _ (equivalent h) fun f =>
        (every h f (all _ _)).imp fun _ hr => hr.1, fun one => classes _ (names one) (points all one)⟩⟩
  exact ((Category.assoc _ _ _).trans (congrArg (s.arrow ≫ ·) (dropOne one p).inv_hom_id)).trans
    (Category.comp_id _)

end General

/-! ### cat.power-objects.from-classifier -/

section FromClassifier

variable {C : Type u} [Category.{v} C] {c : Choice C} {One Ω Y E N X R : C} {tr : One ⟶ Ω}
  {ev : c.prod E Y ⟶ Ω} {ε : N ⟶ c.prod E Y} {q : N ⟶ One}

/-- cat.power-objects.from-classifier.proof step 2. -/
theorem allowed (h : Classifier tr) (pb : Pullback ev tr ε q) (r : R ⟶ c.prod X Y) (hr : Mono r)
    (f : X ⟶ E) : Belongs (beside c Y) ε r f ↔ h.char r hr = cross c f Y ≫ ev := by
  have mono : Mono ε := PullbackLaws.monic pb ((TerminalObjects.monic h.one).1 tr)
  rw [bang_only h.one q] at pb
  constructor
  · -- From left to right.
    rintro ⟨g, left⟩
    obtain ⟨_, e⟩ := Classifiers.pulling h (cross c f Y) mono left
    rw [← h.unique ε mono pb] at e
    exact e
  · intro e
    have outer := h.square r hr
    rw [e] at outer
    -- There is a `g`.
    obtain ⟨g, ⟨hg, _⟩, _⟩ := pb.mediate R (r ≫ cross c f Y) (bang h.one R)
      ((Category.assoc _ _ _).trans outer.comm)
    rw [← bang_comp h.one g] at outer
    exact ⟨g, PastingAndSlices.cut hg.symm pb outer⟩

/-- cat.power-objects.from-classifier.proof, clause 1. -/
theorem fromOne (h : Classifier tr) (hE : IsExp c ev) (pb : Pullback ev tr ε q) :
    ∃ k : PowerObject (beside c Y) ε, ∀ {X : C} (r : Monic (c.prod X Y)), k.of r = sharp hE (h.of r) := by
  -- Step 3. Exactly one.
  have only {R X : C} (r : R ⟶ c.prod X Y) (hr : Mono r) (f : X ⟶ E) :
      Belongs (beside c Y) ε r f ↔ f = sharp hE (h.char r hr) := by
    rw [allowed h pb r hr f]
    constructor
    · intro e
      rw [e]
      exact (sharp_flat hE f).symm
    · rintro rfl
      exact (flat_sharp hE _).symm
  -- Step 1. The arrow `ε` is monic.
  have k : PowerObject (beside c Y) ε :=
    ⟨PullbackLaws.monic pb ((TerminalObjects.monic h.one).1 tr), fun r hr =>
      ⟨_, (only r hr _).mpr rfl, fun f' b => (only r hr f').mp b⟩⟩
  exact ⟨k, fun r => (only r.arrow r.mono _).mp (k.belongs r)⟩

end FromClassifier

/-! ### Finite limits -/

section Finite

open FamiliarLimits

/-- cat.complete.finitely-complete. Every diagram with finitely many indices and finitely many edges has
a limit. Indices and edges are taken from the lowest universe, where all shapes used here are found. -/
def FinitelyComplete (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type) [Quiver.{0} J] [Finite J] [Finite (Σ i j : J, i ⟶ j)] (D : Diagram J C),
    ∃ (L : C) (l : ∀ i, L ⟶ D.obj i), Limit D l

variable {C : Type u} [Category.{v} C]

theorem hasTerminal (h : FinitelyComplete C) : ∃ T : C, Terminal T := by
  let D : Diagram (Points Empty) C := family fun e => e.elim
  have : Finite (Points Empty) := inferInstanceAs (Finite Empty)
  have : IsEmpty (Points Empty) := inferInstanceAs (IsEmpty Empty)
  obtain ⟨L, l, hl⟩ := h (Points Empty) D
  exact ⟨L, ((noIndex D).2.2 l).mp hl⟩

theorem hasPullbacks (h : FinitelyComplete C) : TradingLimits.HasPullbacks C := by
  intro X Y Z f g
  have : Finite PullbackLaws.Cor := Finite.of_surjective
    (fun i : Fin 3 => match i with | 0 => .left | 1 => .right | 2 => .corner)
    fun | .left => ⟨0, rfl⟩ | .right => ⟨1, rfl⟩ | .corner => ⟨2, rfl⟩
  have : Finite (Σ i j : PullbackLaws.Cor, i ⟶ j) := Finite.of_surjective
    (fun b : Bool => match b with
      | true => ⟨.left, .corner, PullbackLaws.CorEdge.f⟩
      | false => ⟨.right, .corner, PullbackLaws.CorEdge.g⟩)
    fun | ⟨_, _, .f⟩ => ⟨true, rfl⟩ | ⟨_, _, .g⟩ => ⟨false, rfl⟩
  obtain ⟨L, l, hl⟩ := h PullbackLaws.Cor (PullbackLaws.corner f g)
  have comm := (PullbackLaws.corner_cone f g l).mp hl.cone
  refine ⟨L, l .left, l .right, (PullbackLaws.pullback_iff_limit f g _ _).mpr ?_⟩
  have legs : PullbackLaws.cornerLegs f g (l .left) (l .right) ((l .left : L ⟶ X) ≫ f) = l :=
    funext fun | .left => rfl | .right => rfl | .corner => comm.1
  exact legs.symm ▸ hl

theorem hasEqualisers (h : FinitelyComplete C) : Equalisers.HasEqualisers C := by
  intro X Y f g
  have : Finite Par := Finite.of_surjective (fun b : Bool => if b then .source else .target)
    fun | .source => ⟨true, rfl⟩ | .target => ⟨false, rfl⟩
  have : Finite (Σ i j : Par, i ⟶ j) := Finite.of_surjective
    (fun b : Bool => match b with
      | true => ⟨.source, .target, ParEdge.f⟩
      | false => ⟨.source, .target, ParEdge.g⟩)
    fun | ⟨_, _, .f⟩ => ⟨true, rfl⟩ | ⟨_, _, .g⟩ => ⟨false, rfl⟩
  obtain ⟨L, l, hl⟩ := h Par (par f g)
  have fork := (parCone f g l).mp hl.cone
  have legs : parLegs f g (l .source) ((l .source : L ⟶ X) ≫ f) = l :=
    funext fun | .source => rfl | .target => fork.1
  have both := parallelPair f g (l .source)
  exact ⟨L, l .source, both.2.mp (both.1.mp (legs.symm ▸ hl))⟩

/-- A finitely complete category has a product of any two objects. -/
theorem hasChoice (h : FinitelyComplete C) : Nonempty (Choice C) := by
  obtain ⟨_, one⟩ := hasTerminal h
  exact chosen fun X Y => TradingLimits.productsExist one (hasPullbacks h) X Y

/-- cat.power-objects.from-classifier.proof step 4, clause 2. -/
theorem fromAll (hf : FinitelyComplete C) (hE : HasExponentials C) (hc : HasClassifier C) :
    HasPowerObjects C := by
  obtain ⟨c⟩ := hasChoice hf
  obtain ⟨One, Ω, tr, h⟩ := hc
  intro Y
  obtain ⟨E, ev, he⟩ := (hasExponentials_iff c).mp hE Y Ω
  obtain ⟨N, ε, q, pb⟩ := hasPullbacks hf ev tr
  exact ⟨beside c Y, E, N, ε, (fromOne h he pb).choose⟩

end Finite

/-! ### cat.power-objects.give-classifier -/

section GiveClassifier

variable {C : Type u} [Category.{v} C] {One P N S X : C}

/-- The projection `π_X : X × 1 ⟶ X`, an isomorphism. -/
noncomputable def drop (one : Terminal One) (p : With C One) (X : C) : p.prod X ≅ X :=
  have inv := TerminalFactors.dropSecond one (bang one X) (p.binary X)
  ⟨p.fst X, _, inv.1, inv.2⟩

/-- cat.power-objects.give-classifier.proof step 1, the claim. -/
theorem removeFactor (one : Terminal One) (p : With C One) (ε : N ⟶ p.prod P) (f : X ⟶ P) (s : S ⟶ X)
    (g : S ⟶ N) : Pullback f (ε ≫ p.fst P) s g ↔ Pullback (p.along f) ε (s ≫ (drop one p X).inv) g := by
  -- Equation (1).
  have square : p.along f ≫ (drop one p P).hom = (drop one p X).hom ≫ f := along_fst p f
  constructor
  · intro h
    have back : f ≫ (drop one p P).inv = (drop one p X).inv ≫ p.along f := by
      rw [Iso.comp_inv_eq, Category.assoc, square, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have := carried h (drop one p P).symm (drop one p X).symm back
    have e : (ε ≫ p.fst P) ≫ (drop one p P).symm.hom = ε :=
      (Category.assoc _ _ _).trans ((congrArg (ε ≫ ·) (drop one p P).hom_inv_id).trans (Category.comp_id ε))
    rwa [e] at this
  · intro h
    have := carried h (drop one p P) (drop one p X) square
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this

/-- cat.power-objects.give-classifier.proof. Only products with `1` are used. -/
theorem classifierFrom (one : Terminal One) {p : With C One} {ε : N ⟶ p.prod P} (h : PowerObject p ε) :
    Terminal N ∧ Classifier (ε ≫ p.fst P) := by
  -- Step 2.
  have mono : Mono (ε ≫ p.fst P) := (moved (drop one p P) ⟨N, ε, h.mono⟩).mono
  have generic : Generic (ε ≫ p.fst P) := by
    intro S X s hs
    obtain ⟨f, ⟨g, b⟩, only⟩ := h.only _ (moved (drop one p X).symm ⟨S, s, hs⟩).mono
    exact ⟨f, ⟨g, (removeFactor one p ε f s g).mpr b⟩, fun f' ⟨g', b'⟩ =>
      only f' ⟨g', (removeFactor one p ε f' s g').mp b'⟩⟩
  -- Step 3.
  exact terminalSource _ mono generic

end GiveClassifier

/-! ### cat.power-objects.singleton -/

section Singleton

variable {C : Type u} [Category.{v} C] {Z P N T : C} {p : With C Z} {ε : N ⟶ p.prod P}

/-- The graph `⟨1_T, a⟩`. -/
noncomputable def graph (p : With C Z) (a : T ⟶ Z) : T ⟶ p.prod T := pairing (p.binary T) (𝟙 T) a

/-- cat.power-objects.singleton.proof step 1. The diagonal is the case `a = 1`. -/
theorem graphMonic (p : With C Z) (a : T ⟶ Z) : Mono (graph p a) := by
  have e : graph p a ≫ p.fst T = 𝟙 T := pairing_fst _ _ _
  exact Retractions.firstFactor _ (p.fst T) (e ▸ Retractions.identityMonic T)

/-- The graph of `a`, as a subobject of `T × Z`. -/
noncomputable def graphs (p : With C Z) (a : T ⟶ Z) : Monic (p.prod T) := ⟨T, graph p a, graphMonic p a⟩

/-- cat.power-objects.singleton.proof step 2. -/
theorem graphPullback (p : With C Z) (a : T ⟶ Z) : Pullback (p.along a) (graph p (𝟙 Z)) (graph p a) a := by
  have g₁ {T : C} (a : T ⟶ Z) : graph p a ≫ p.fst T = 𝟙 T := pairing_fst _ _ _
  have g₂ {T : C} (a : T ⟶ Z) : graph p a ≫ p.snd T = a := pairing_snd _ _ _
  refine ⟨sameReadings (p.binary Z) _ _ ?_ ?_, fun W t d e => ⟨t ≫ p.fst T, ⟨?_, ?_⟩, fun u hu => ?_⟩⟩
  · rw [Category.assoc, along_fst, ← Category.assoc, g₁, Category.assoc, g₁, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, along_snd, g₂, Category.assoc, g₂, Category.comp_id]
  · -- The two components of the condition.
    have first : (t ≫ p.fst T) ≫ a = d := by
      have := congrArg (· ≫ p.fst Z) e
      rwa [Category.assoc, along_fst, Category.assoc, g₁, Category.comp_id, ← Category.assoc] at this
    have second : t ≫ p.snd T = d := by
      have := congrArg (· ≫ p.snd Z) e
      rwa [Category.assoc, along_snd, Category.assoc, g₂, Category.comp_id] at this
    refine sameReadings (p.binary T) _ _ ?_ ?_
    · rw [Category.assoc, g₁, Category.comp_id]
    · rw [Category.assoc, g₂, first, second]
  · have := congrArg (· ≫ p.fst Z) e
    rwa [Category.assoc, along_fst, Category.assoc, g₁, Category.comp_id, ← Category.assoc] at this
  · rw [← hu.1, Category.assoc, g₁, Category.comp_id]

/-- The singleton arrow `σ_Z`. -/
noncomputable def PowerObject.single (h : PowerObject p ε) : Z ⟶ P := h.of (graphs p (𝟙 Z))

/-- cat.power-objects.singleton.proof step 2, the conclusion. -/
theorem singleAfter (h : PowerObject p ε) (a : T ⟶ Z) : a ≫ h.single = h.of (graphs p a) :=
  (pulling h a (graphs p (𝟙 Z)) (graphPullback p a)).choose_spec.symm

/-- cat.power-objects.singleton.proof step 3. -/
theorem singleMonic (h : PowerObject p ε) : Mono h.single := by
  refine ⟨fun {T} a b e => ?_⟩
  have same : h.of (graphs p a) = h.of (graphs p b) := by rw [← singleAfter, ← singleAfter, e]
  obtain ⟨⟨(u : T ⟶ T), (hu : u ≫ graph p b = graph p a)⟩, _⟩ := (equivalent h _ _).mpr same
  have first : u = 𝟙 T := by
    have := congrArg (· ≫ p.fst T) hu
    rwa [Category.assoc, graph, pairing_fst, graph, pairing_fst, Category.comp_id] at this
  have second : u ≫ b = a := by
    have := congrArg (· ≫ p.snd T) hu
    rwa [Category.assoc, graph, pairing_snd, graph, pairing_snd] at this
  rw [← second, first, Category.id_comp]

end Singleton

/-! ### cat.power-objects.give-exponentials -/

section Exponentials

variable {C : Type u} [Category.{v} C]

/-- What the proof uses: a classifier, power objects of `Y`, `Z` and `Y × Z`, and pullbacks. -/
structure Data (c : Choice C) (Y Z : C) where
  {One Ω : C}
  {tr : One ⟶ Ω}
  h : Classifier tr
  {PY NY : C}
  {εY : NY ⟶ (beside c Y).prod PY}
  hY : PowerObject (beside c Y) εY
  {PZ NZ : C}
  {εZ : NZ ⟶ (beside c Z).prod PZ}
  hZ : PowerObject (beside c Z) εZ
  {Q NQ : C}
  {εQ : NQ ⟶ (beside c (c.prod Y Z)).prod Q}
  hQ : PowerObject (beside c (c.prod Y Z)) εQ
  pull : TradingLimits.HasPullbacks C

/-- cat.families.regroup, from `X × (Y × Z)` to `(X × Y) × Z`. -/
noncomputable def re (c : Choice C) (X Y Z : C) : c.prod X (c.prod Y Z) ≅ c.prod (c.prod X Y) Z :=
  (FiniteProducts.regroup (c.binary X Y) (c.binary (c.prod X Y) Z) (c.binary Y Z)
    (c.binary X (c.prod Y Z))).2.2.exists.choose.symm

theorem re_spec (c : Choice C) (X Y Z : C) :
    (re c X Y Z).inv ≫ c.fst X (c.prod Y Z) = c.fst (c.prod X Y) Z ≫ c.fst X Y ∧
    (re c X Y Z).inv ≫ c.snd X (c.prod Y Z) ≫ c.fst Y Z = c.fst (c.prod X Y) Z ≫ c.snd X Y ∧
    (re c X Y Z).inv ≫ c.snd X (c.prod Y Z) ≫ c.snd Y Z = c.snd (c.prod X Y) Z :=
  (FiniteProducts.regroup (c.binary X Y) (c.binary (c.prod X Y) Z) (c.binary Y Z)
    (c.binary X (c.prod Y Z))).2.2.exists.choose_spec.1

/-- The two arrows `h × 1` correspond under the regrouping. Compare the three components. -/
theorem re_cross (c : Choice C) {X X' : C} (k : X' ⟶ X) (Y Z : C) :
    cross c k (c.prod Y Z) ≫ (re c X Y Z).hom = (re c X' Y Z).hom ≫ cross c (cross c k Y) Z := by
  obtain ⟨a₁, a₂, a₃⟩ := re_spec c X Y Z
  obtain ⟨b₁, b₂, b₃⟩ := re_spec c X' Y Z
  have back : (re c X' Y Z).inv ≫ cross c k (c.prod Y Z) = cross c (cross c k Y) Z ≫ (re c X Y Z).inv := by
    refine sameReadings (c.binary X (c.prod Y Z)) _ _ ?_ (sameReadings (c.binary Y Z) _ _ ?_ ?_)
    · rw [Category.assoc, cross_fst, ← Category.assoc, b₁, Category.assoc, Category.assoc, a₁,
        ← Category.assoc (cross c _ Z), cross_fst, Category.assoc, cross_fst]
    · simp only [Category.assoc]
      rw [a₂, ← Category.assoc (cross c k (c.prod Y Z)), cross_snd, b₂, ← Category.assoc, cross_fst,
        Category.assoc, cross_snd]
    · simp only [Category.assoc]
      rw [a₃, ← Category.assoc (cross c k (c.prod Y Z)), cross_snd, b₃, cross_snd]
  rw [← Iso.inv_comp_eq, ← Category.assoc, back, Category.assoc, Iso.inv_hom_id, Category.comp_id]

namespace Data

variable {c : Choice C} {Y Z : C} (D : Data c Y Z) {X X' : C}

/-- The subobject of `X × (Y × Z)` that belongs to `g`. -/
noncomputable def relation (g : X ⟶ D.Q) : Monic (c.prod X (c.prod Y Z)) :=
  (every D.hQ g (D.pull _ _)).choose

theorem relation_spec (g : X ⟶ D.Q) : D.hQ.of (D.relation g) = g :=
  (every D.hQ g (D.pull _ _)).choose_spec.1

/-- The subobject of `X × Y` that belongs to `q`. -/
noncomputable def part (q : c.prod X Y ⟶ D.Ω) : Monic (c.prod X Y) :=
  (Classifiers.every D.h q (D.pull _ _)).choose

theorem part_spec (q : c.prod X Y ⟶ D.Ω) : D.h.of (D.part q) = q :=
  (Classifiers.every D.h q (D.pull _ _)).choose_spec.1

/-- cat.power-objects.give-exponentials.proof step 1. The translation `α`. -/
noncomputable def α (g : X ⟶ D.Q) : c.prod X Y ⟶ D.PZ := D.hZ.of (moved (re c X Y Z) (D.relation g))

/-- The same step. The translation `β`. -/
noncomputable def β (q : c.prod X Y ⟶ D.Ω) : X ⟶ D.PY := D.hY.of (D.part q)

/-- `α` may be computed from any subobject that belongs to `g`. -/
theorem α_of (r : Monic (c.prod X (c.prod Y Z))) : D.α (D.hQ.of r) = D.hZ.of (moved (re c X Y Z) r) :=
  (equivalent D.hZ _ _).mp ((movedSame _ _ _).mpr ((equivalent D.hQ _ _).mpr (D.relation_spec _)))

theorem β_of (r : Monic (c.prod X Y)) : D.β (D.h.of r) = D.hY.of r :=
  (equivalent D.hY _ _).mp ((equivalence D.h _ _).mpr (D.part_spec _))

theorem α_bijective (X : C) : Function.Bijective (D.α (X := X)) := by
  constructor
  · intro g g' e
    have same := (movedSame _ _ _).mp ((equivalent D.hZ _ _).mpr e)
    rw [← D.relation_spec g, (equivalent D.hQ _ _).mp same, D.relation_spec]
  · intro k
    obtain ⟨r, hr, _⟩ := every D.hZ k (D.pull _ _)
    exact ⟨D.hQ.of (moved (re c X Y Z).symm r),
      (D.α_of _).trans (((equivalent D.hZ _ _).mp (movedBack (re c X Y Z) r)).trans hr)⟩

theorem β_bijective (X : C) : Function.Bijective (D.β (X := X)) := by
  constructor
  · intro q q' e
    exact (D.part_spec q).symm.trans
      (((equivalence D.h _ _).mp ((equivalent D.hY _ _).mpr e)).trans (D.part_spec q'))
  · intro k
    obtain ⟨r, hr, _⟩ := every D.hY k (D.pull _ _)
    exact ⟨D.h.of r, (D.β_of r).trans hr⟩

/-- The first equation in (1). -/
theorem α_comp (k : X' ⟶ X) (g : X ⟶ D.Q) : D.α (k ≫ g) = cross c k Y ≫ D.α g := by
  let r := D.relation g
  obtain ⟨R', r', q, pb⟩ := D.pull (cross c k (c.prod Y Z)) r.arrow
  obtain ⟨m, e⟩ := pulling D.hQ k r pb
  obtain ⟨_, e'⟩ := pulling D.hZ (cross c k Y) (moved (re c X Y Z) r) (carried pb _ _ (re_cross c k Y Z))
  have e'' : D.hQ.of ⟨R', r', m⟩ = k ≫ g := e.trans (congrArg (k ≫ ·) (D.relation_spec g))
  exact (congrArg D.α e'').symm.trans ((D.α_of ⟨R', r', m⟩).trans e')

/-- The second equation in (1). -/
theorem β_comp (k : X' ⟶ X) (q : c.prod X Y ⟶ D.Ω) : D.β (cross c k Y ≫ q) = k ≫ D.β q := by
  let r := D.part q
  obtain ⟨R', r', g, pb⟩ := D.pull (cross c k Y) r.arrow
  obtain ⟨m, e⟩ := Classifiers.pulling D.h (cross c k Y) r.mono pb
  obtain ⟨_, e'⟩ := pulling D.hY k r pb
  have e'' : D.h.of ⟨R', r', m⟩ = cross c k Y ≫ q := e.trans (congrArg (_ ≫ ·) (D.part_spec q))
  rw [← e'', D.β_of]
  exact e'

/-- cat.power-objects.give-exponentials.proof step 2. The characteristic arrow of `σ`. -/
noncomputable def τ : D.PZ ⟶ D.Ω := D.h.char D.hZ.single (singleMonic D.hZ)

/-- The same step. The arrows of the form `σ ∘ f`. -/
theorem oneValue (k : c.prod X Y ⟶ D.PZ) :
    k ≫ D.τ = everywhere D.h.one D.tr (c.prod X Y) ↔ ∃! f : c.prod X Y ⟶ Z, f ≫ D.hZ.single = k := by
  have test : k ≫ D.τ = _ ↔ Below k D.hZ.single := D.h.members D.hZ.single (singleMonic D.hZ) _ k
  refine test.trans ⟨fun ⟨f, hf⟩ => ⟨f, hf, fun f' hf' => ?_⟩, fun ⟨f, hf, _⟩ => ⟨f, hf⟩⟩
  exact (singleMonic D.hZ).right_cancellation f' f (hf'.trans hf.symm)

/-- cat.power-objects.give-exponentials.proof step 3. -/
noncomputable def θ : D.Q ⟶ D.PY := D.β (D.α (𝟙 D.Q) ≫ D.τ)

/-- The same step. -/
noncomputable def lam : D.One ⟶ D.PY := D.β (everywhere D.h.one D.tr (c.prod D.One Y))

/-- The same step. The condition on `X × Y` becomes a condition on `X`. -/
theorem condition (g : X ⟶ D.Q) : D.α g ≫ D.τ = everywhere D.h.one D.tr (c.prod X Y) ↔
    g ≫ D.θ = bang D.h.one X ≫ D.lam := by
  have left : D.β (D.α g ≫ D.τ) = g ≫ D.θ := by
    have : D.α g = cross c g Y ≫ D.α (𝟙 D.Q) := by rw [← D.α_comp, Category.comp_id]
    rw [this, Category.assoc, D.β_comp, θ]
  have right : D.β (everywhere D.h.one D.tr (c.prod X Y)) = bang D.h.one X ≫ D.lam := by
    rw [← everywhere_comp D.h.one D.tr (cross c (bang D.h.one X) Y), D.β_comp, lam]
  rw [← left, ← right]
  exact (D.β_bijective X).1.eq_iff.symm

variable {E : C} {i : E ⟶ D.Q}

/-- cat.power-objects.give-exponentials.proof step 4. The arrows into `E`. -/
theorem through (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (g : X ⟶ D.Q) :
    g ≫ D.θ = bang D.h.one X ≫ D.lam ↔ ∃! w : X ⟶ E, w ≫ i = g := by
  have change : g ≫ bang D.h.one D.Q ≫ D.lam = bang D.h.one X ≫ D.lam := by
    rw [← Category.assoc, bang_comp]
  constructor
  · exact fun e => hi.mediate X g (e.trans change.symm)
  · rintro ⟨w, rfl, _⟩
    rw [← change, Category.assoc, Category.assoc, hi.fork]

/-- The same step. The arrow `Φ_X(f)`. -/
theorem exists_Φ (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (f : c.prod X Y ⟶ Z) :
    ∃! w : X ⟶ E, D.α (w ≫ i) = f ≫ D.hZ.single := by
  obtain ⟨g, hg⟩ := (D.α_bijective X).2 (f ≫ D.hZ.single)
  have two : D.α g ≫ D.τ = everywhere D.h.one D.tr _ := (D.oneValue _).mpr
    ⟨f, hg.symm, fun f' hf' => (singleMonic D.hZ).right_cancellation f' f (hf'.trans hg)⟩
  obtain ⟨w, hw, only⟩ := (D.through hi g).mp ((D.condition g).mp two)
  exact ⟨w, (congrArg D.α hw).trans hg, fun w' hw' =>
    only w' ((D.α_bijective X).1 (hw'.trans hg.symm))⟩

/-- The same step. -/
noncomputable def Φ (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (f : c.prod X Y ⟶ Z) : X ⟶ E :=
  (D.exists_Φ hi f).exists.choose

theorem Φ_spec (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (f : c.prod X Y ⟶ Z) :
    D.α (D.Φ hi f ≫ i) = f ≫ D.hZ.single := (D.exists_Φ hi f).exists.choose_spec

theorem Φ_only (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (f : c.prod X Y ⟶ Z) {w : X ⟶ E}
    (hw : D.α (w ≫ i) = f ≫ D.hZ.single) : w = D.Φ hi f := (D.exists_Φ hi f).unique hw (D.Φ_spec hi f)

/-- The same step. The bijection. -/
theorem Φ_bijective (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (X : C) :
    Function.Bijective (D.Φ (X := X) hi) := by
  constructor
  · intro f f' e
    refine (singleMonic D.hZ).right_cancellation f f' ?_
    rw [← D.Φ_spec hi f, e, D.Φ_spec]
  · intro w
    obtain ⟨f, hf, _⟩ := (D.oneValue _).mp ((D.condition _).mpr ((D.through hi (w ≫ i)).mpr
      ⟨w, rfl, fun w' hw' => Equalisers.monic hi w' w hw'⟩))
    exact ⟨f, (D.Φ_only hi f hf.symm).symm⟩

/-- cat.power-objects.give-exponentials.proof step 5. -/
theorem Φ_comp (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) (f : c.prod X Y ⟶ Z) (k : X' ⟶ X) :
    D.Φ hi (cross c k Y ≫ f) = k ≫ D.Φ hi f := by
  refine (D.Φ_only hi _ ?_).symm
  rw [Category.assoc, D.α_comp, D.Φ_spec, Category.assoc]

/-- cat.power-objects.give-exponentials.proof step 6. -/
theorem evaluation (hi : Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam)) :
    ∃ ev : c.prod E Y ⟶ Z, D.Φ hi ev = 𝟙 E ∧ IsExp c ev := by
  obtain ⟨ev, hev⟩ := (D.Φ_bijective hi E).2 (𝟙 E)
  have back {X : C} (w : X ⟶ E) : D.Φ hi (cross c w Y ≫ ev) = w := by
    rw [D.Φ_comp, hev, Category.comp_id]
  refine ⟨ev, hev, fun X f => ⟨D.Φ hi f, (D.Φ_bijective hi X).1 (back _), fun w hw => ?_⟩⟩
  rw [← hw, back]

end Data

/-- Power objects for one choice of products. -/
theorem forChoice (c : Choice C) (h : HasPowerObjects C) (Y : C) :
    ∃ (P N : C) (ε : N ⟶ (beside c Y).prod P), PowerObject (beside c Y) ε := by
  obtain ⟨p, P, N, ε, k⟩ := h Y
  exact ⟨P, N, _, other k (beside c Y)⟩

/-- cat.power-objects.give-classifier, for a category with all power objects. -/
theorem classifierOfPowers {One : C} (one : Terminal One) (h : HasPowerObjects C) : HasClassifier C := by
  obtain ⟨p, P, N, ε, k⟩ := h One
  exact ⟨N, P, _, (classifierFrom one k).2⟩

/-- cat.power-objects.give-exponentials.proof, clause 1. -/
theorem exponentialsOfPowers (hf : FinitelyComplete C) (h : HasPowerObjects C) : HasExponentials C := by
  obtain ⟨c⟩ := hasChoice hf
  obtain ⟨_, one⟩ := hasTerminal hf
  obtain ⟨_, _, _, k⟩ := classifierOfPowers one h
  refine (hasExponentials_iff c).mpr fun Y Z => ?_
  obtain ⟨_, _, _, hY⟩ := forChoice c h Y
  obtain ⟨_, _, _, hZ⟩ := forChoice c h Z
  obtain ⟨_, _, _, hQ⟩ := forChoice c h (c.prod Y Z)
  let D : Data c Y Z := ⟨k, hY, hZ, hQ, hasPullbacks hf⟩
  obtain ⟨E, i, hi⟩ := hasEqualisers hf _ _ D.θ (bang D.h.one D.Q ≫ D.lam)
  obtain ⟨ev, _, hev⟩ := D.evaluation hi
  exact ⟨E, ev, hev⟩

end Exponentials

/-! ### Sets -/

section Sets

/-- The products `X × Y` of sets. -/
abbrev pairs (Y : Type u) : With (Type u) Y := beside setChoice Y

theorem along_pair {Y X X' : Type u} (f : X ⟶ X') (x : X) (y : Y) : (pairs Y).along f (x, y) = (f x, y) :=
  setTimes f (𝟙 Y) x y

/-- The image of `(x, y)` lies in a subset of the product. -/
theorem inSubset {Y X V : Type u} (H : V × Y → Prop) (f : X ⟶ V) (x : X) (y : Y) :
    (pairs Y).along f (x, y) ∈ Set.range (Subtype.val : {a // H a} → V × Y) ↔ H (f x, y) := by
  have e := along_pair f x y
  exact ⟨fun ⟨a, h⟩ => (h.trans e) ▸ a.2, fun m => ⟨⟨_, m⟩, e.symm⟩⟩

/-- The pairs `(U, y)` with `y ∈ U`. -/
def elements (Y : Type u) : {a : Set Y × Y // a.2 ∈ a.1} ⟶ (Set Y × Y : Type u) := ↾Subtype.val

theorem elementsMonic (Y : Type u) : Mono (elements Y) := (Cancellation.monoSet _).mpr Subtype.val_injective

/-- The square test of cat.cues.square for the pairs `(U, y)`. -/
theorem setBelongs {Y X R : Type u} (r : R ⟶ (X × Y : Type u)) (hr : Mono r) (f : X ⟶ Set Y) :
    Belongs (pairs Y) (elements Y) r f ↔ ∀ x y, (x, y) ∈ Set.range r ↔ y ∈ (f x : Set Y) := by
  refine (setSquare r hr (elements Y) (elementsMonic Y) _).trans ⟨fun h x y => (h (x, y)).trans ?_,
    fun h ⟨x, y⟩ => (h x y).trans ?_⟩
  · exact inSubset (fun a : Set Y × Y => a.2 ∈ a.1) f x y
  · exact (inSubset (fun a : Set Y × Y => a.2 ∈ a.1) f x y).symm

/-- cat.power-objects.power-object, the sets. -/
theorem setPower (Y : Type u) : PowerObject (pairs Y) (elements Y) := by
  refine ⟨elementsMonic Y, fun {R X} r hr => ⟨↾fun x => {y | (x, y) ∈ Set.range r},
    (setBelongs r hr _).mpr fun _ _ => Iff.rfl, fun f' b => ?_⟩⟩
  exact ConcreteCategory.hom_ext f' _ fun (x : X) => Set.ext fun (y : Y) => ((setBelongs r hr f').mp b x y).symm

theorem setOf {Y X : Type u} (r : Monic (X × Y : Type u)) (x : X) :
    ((setPower Y).of r x : Set Y) = {y | (x, y) ∈ Set.range r.arrow} :=
  Set.ext fun y => ((setBelongs r.arrow r.mono _).mp ((setPower Y).belongs r) x y).symm

/-- The functions from `Y` to the two values, as in cat.power-objects.unique. Yes is `true`. -/
def marks (Y : Type u) : {a : (Y → ULift.{u} Bool) × Y // (a.1 a.2).down = true} ⟶
    ((Y → ULift.{u} Bool) × Y : Type u) := ↾Subtype.val

/-- The marked pairs are a pullback of the evaluation and yes. -/
theorem marksPullback (Y : Type u) : Pullback (setEv Y (ULift.{u} Bool)) (pick true) (marks Y) (bang point _) := by
  refine (truthTable true (marks Y) ((Cancellation.monoSet _).mpr Subtype.val_injective) _).mpr fun x => ?_
  exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem marksPower (Y : Type u) : PowerObject (pairs Y) (marks Y) :=
  (fromOne (setClassifier true) (setExp Y _) (marksPullback Y)).choose

/-- The square test for the functions. -/
theorem marksBelongs {Y X R : Type u} (r : R ⟶ (X × Y : Type u)) (hr : Mono r)
    (f : X ⟶ (Y → ULift.{u} Bool)) : Belongs (pairs Y) (marks Y) r f ↔
      ∀ x y, (x, y) ∈ Set.range r ↔ ((f x : Y → ULift.{u} Bool) y).down = true := by
  refine (setSquare r hr (marks Y) (marksPower Y).mono _).trans ⟨fun h x y => (h (x, y)).trans ?_,
    fun h ⟨x, y⟩ => (h x y).trans ?_⟩
  · exact inSubset (fun a : (Y → ULift.{u} Bool) × Y => (a.1 a.2).down = true) f x y
  · exact (inSubset (fun a : (Y → ULift.{u} Bool) × Y => (a.1 a.2).down = true) f x y).symm

/-- The function `j` sends each subset to its characteristic function exactly when it
has the square of cat.power-objects.unique. -/
theorem setCompare {Y : Type u} (j : Set Y ⟶ (Y → ULift.{u} Bool)) :
    Belongs (pairs Y) (marks Y) (elements Y) j ↔
      ∀ (U : Set Y) (y : Y), y ∈ U ↔ ((j U : Y → ULift.{u} Bool) y).down = true := by
  rw [marksBelongs _ (elementsMonic Y)]
  refine forall₂_congr fun U y => iff_congr ⟨fun ⟨a, e⟩ => ?_, fun m => ⟨⟨_, m⟩, rfl⟩⟩ Iff.rfl
  have := a.2
  rwa [show a.1 = (U, y) from e] at this

/-- The relation of the example, with `1, 2, 3` written as `0, 1, 2` and `a, b` as `false, true`. -/
def exampleRelation : Monic (Fin 3 × Bool : Type) :=
  Subobjects.subset {a | a = (0, false) ∨ a = (0, true) ∨ a = (2, true)}

/-- cat.power-objects.power-object, the remarks: `g` is determined by `f`, sets, the example, the choice of
products, and the order of the factors. -/
theorem powerObject :
    (∀ {C : Type u} [Category.{v} C] {Y P N : C} {p : With C Y} {ε : N ⟶ p.prod P}, PowerObject p ε →
      ∀ {R X : C} (r : R ⟶ p.prod X) (f : X ⟶ P) (g g' : R ⟶ N), Pullback (p.along f) ε r g →
        Pullback (p.along f) ε r g' → g = g') ∧
    (∀ Y : Type u, PowerObject (pairs Y) (elements Y) ∧ ∀ {X : Type u} (r : Monic (X × Y : Type u)) (x : X),
      ((setPower Y).of r x : Set Y) = {y | (x, y) ∈ Set.range r.arrow}) ∧
    (((setPower Bool).of exampleRelation (0 : Fin 3) : Set Bool) = {false, true} ∧
      ((setPower Bool).of exampleRelation (1 : Fin 3) : Set Bool) = ∅ ∧
      ((setPower Bool).of exampleRelation (2 : Fin 3) : Set Bool) = {true}) ∧
    (∀ {C : Type u} [Category.{v} C] {Y P N : C} (p p' : With C Y) (ε : N ⟶ p.prod P),
      (∀ X, (change p p' X).hom ≫ p'.fst X = p.fst X ∧ (change p p' X).hom ≫ p'.snd X = p.snd X) ∧
      (∀ {X : C} (f : X ⟶ P), p.along f ≫ (change p p' P).hom = (change p p' X).hom ≫ p'.along f) ∧
      (PowerObject p ε ↔ PowerObject p' (ε ≫ (change p p' P).hom))) ∧
    ∀ {C : Type u} [Category.{v} C] (c : Choice C) {Y P N : C} (ε : N ⟶ c.prod P Y),
      PowerObject (beside c Y) ε ↔
        PowerObject (before c Y) (ε ≫ (change (beside c Y) (before c Y) P).hom) := by
  have value (x : Fin 3) (y : Bool) : y ∈ ((setPower Bool).of exampleRelation x : Set Bool) ↔
      (x, y) = (0, false) ∨ (x, y) = (0, true) ∨ (x, y) = (2, true) := by
    rw [setOf]
    exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩
  refine ⟨fun h _ _ r f g g' pb pb' => h.mono.right_cancellation g g' (pb.comm.symm.trans pb'.comm),
    fun Y => ⟨setPower Y, setOf⟩, ⟨?_, ?_, ?_⟩, fun p p' ε => ⟨fun X => ⟨change_fst p p' X, change_snd p p' X⟩,
      change_along p p', otherProducts p p' ε⟩, fun c Y _ _ ε => otherProducts (beside c Y) (before c Y) ε⟩
  all_goals
    ext y
    rw [value]
    cases y <;> simp

/-- cat.power-objects.unique, with the paragraph on sets. -/
theorem uniqueness :
    (∀ {C : Type u} [Category.{v} C] {Y P N P' N' : C} {p : With C Y} {ε : N ⟶ p.prod P}
      {ε' : N' ⟶ p.prod P'}, PowerObject p ε → PowerObject p ε' →
      (∃ j : P ≅ P', Belongs p ε' ε j.hom ∧ ∀ j' : P ⟶ P', Belongs p ε' ε j' → j' = j.hom) ∧
      Pullback (𝟙 (p.prod P)) ε ε (𝟙 N)) ∧
    ∀ Y : Type u, PowerObject (pairs Y) (marks Y) ∧ ∀ j : Set Y ⟶ (Y → ULift.{u} Bool),
      Belongs (pairs Y) (marks Y) (elements Y) j ↔
        ∀ (U : Set Y) (y : Y), y ∈ U ↔ ((j U : Y → ULift.{u} Bool) y).down = true :=
  ⟨unique, fun Y => ⟨marksPower Y, setCompare⟩⟩

/-- x.cat.power-objects.unique.solution. In (b) the set `{1, 2}` is `Bool`, with `1` as `false` and `2` as
`true`, and the table lists its four subsets. -/
theorem solution :
    (∀ {C : Type u} [Category.{v} C] {Y P N P' N' : C} {p : With C Y} {ε : N ⟶ p.prod P}
      {ε' : N' ⟶ p.prod P'}, PowerObject p ε → PowerObject p ε' →
      ∃ (j : P ⟶ P') (k : P' ⟶ P), Belongs p ε' ε j ∧ Belongs p ε ε' k ∧ j ≫ k = 𝟙 P ∧ k ≫ j = 𝟙 P') ∧
    ∃ j j' : Set Bool ⟶ (Bool → ULift.{0} Bool),
      (∀ U y, ((j U : Bool → ULift Bool) y).down = true ↔ y ∈ U) ∧
      (∀ U y, ((j' U : Bool → ULift Bool) y).down = true ↔ y ∉ U) ∧
      Belongs (pairs Bool) (marks Bool) (elements Bool) j ∧
      ((j ∅ : Bool → ULift Bool) = fun y => ⟨match y with | false => false | true => false⟩) ∧
      ((j {false} : Bool → ULift Bool) = fun y => ⟨match y with | false => true | true => false⟩) ∧
      ((j {true} : Bool → ULift Bool) = fun y => ⟨match y with | false => false | true => true⟩) ∧
      ((j {false, true} : Bool → ULift Bool) = fun y => ⟨match y with | false => true | true => true⟩) ∧
      Function.Bijective j' ∧ ¬ Belongs (pairs Bool) (marks Bool) (elements Bool) j' ∧
      (false ∈ ({false} : Set Bool) ∧ ((j' {false} : Bool → ULift Bool) false).down = false) := by
  classical
  constructor
  · intro C _ Y P N P' N' p ε ε' h h'
    have hj := h'.belongs ⟨N, ε, h.mono⟩
    have hk := h.belongs ⟨N', ε', h'.mono⟩
    exact ⟨_, _, hj, hk, thereAndBack h hj hk, thereAndBack h' hk hj⟩
  · let j : Set Bool ⟶ (Bool → ULift.{0} Bool) := ↾fun U y => ⟨decide (y ∈ U)⟩
    let j' : Set Bool ⟶ (Bool → ULift.{0} Bool) := ↾fun U y => ⟨decide (y ∉ U)⟩
    have hj (U : Set Bool) (y : Bool) : ((j U : Bool → ULift Bool) y).down = true ↔ y ∈ U := decide_eq_true_iff
    have hj' (U : Set Bool) (y : Bool) : ((j' U : Bool → ULift Bool) y).down = true ↔ y ∉ U := decide_eq_true_iff
    have table (U : Set Bool) (f : Bool → Bool) (h : ∀ y, y ∈ U ↔ f y = true) :
        (j U : Bool → ULift Bool) = fun y => ⟨f y⟩ :=
      funext fun y => ULift.ext (Bool.eq_iff_iff.mpr ((hj U y).trans (h y)))
    refine ⟨j, j', hj, hj', (setCompare j).mpr fun U y => (hj U y).symm, ?_, ?_, ?_, ?_, ⟨fun U V e => ?_,
      fun f => ⟨{y | (f y).down = false}, ?_⟩⟩, fun b => ?_, rfl, ?_⟩
    · exact table _ (fun y => match y with | false => false | true => false) fun y => by cases y <;> simp
    · exact table _ (fun y => match y with | false => true | true => false) fun y => by cases y <;> simp
    · exact table _ (fun y => match y with | false => false | true => true) fun y => by cases y <;> simp
    · exact table _ (fun y => match y with | false => true | true => true) fun y => by cases y <;> simp
    · refine Set.ext fun y => not_iff_not.mp ((hj' U y).symm.trans (Iff.trans ?_ (hj' V y)))
      rw [e]
    · refine funext fun y => ULift.ext (Bool.eq_iff_iff.mpr ((hj' _ y).trans ?_))
      change ¬ (f y).down = false ↔ _
      rw [Bool.not_eq_false]
    · exact (hj' {false} false).mp (((setCompare j').mp b {false} false).mp rfl) rfl
    · exact Bool.eq_false_iff.mpr fun e => (hj' {false} false).mp e rfl

/-- cat.power-objects.matching, with clause 4 for sets. -/
theorem matchingSets (Y : Type u) (s : Monic Y) :
    ((setPower Y).name point s PUnit.unit : Set Y) = Set.range s.arrow := by
  refine (setOf _ _).trans (Set.ext fun y => ?_)
  have e (a : s.source) : (moved (dropOne point (pairs Y)).symm s).arrow a = (PUnit.unit, s.arrow a) := by
    exact Prod.ext rfl (types_congr_hom (((matching (setPower Y)).2.2.2.1 point).2.1 s) a)
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Prod.snd ((e a).symm.trans ha)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, e a⟩

/-- cat.power-objects.from-classifier, both clauses and the paragraph on sets. -/
theorem fromClassifier :
    (∀ {C : Type u} [Category.{v} C] {c : Choice C} {One Ω Y E N : C} {tr : One ⟶ Ω} {ev : c.prod E Y ⟶ Ω}
      {ε : N ⟶ c.prod E Y} {q : N ⟶ One} (h : Classifier tr) (hE : IsExp c ev), Pullback ev tr ε q →
      ∃ k : PowerObject (beside c Y) ε, ∀ {X : C} (r : Monic (c.prod X Y)), k.of r = sharp hE (h.of r)) ∧
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete C → HasExponentials C → HasClassifier C →
      HasPowerObjects C) ∧
    ∀ Y : Type u, Pullback (setEv Y (ULift.{u} Bool)) (pick true) (marks Y) (bang point _) ∧
      ∀ {X : Type u} (r : Monic (X × Y : Type u)) (x : X) (y : Y),
        ((sharp (setExp Y (ULift.{u} Bool)) ((setClassifier true).of r) x : Y → ULift.{u} Bool) y).down = true ↔
          (x, y) ∈ Set.range r.arrow := by
  refine ⟨fromOne, fromAll, fun Y => ⟨marksPullback Y, fun r x y => ?_⟩⟩
  rw [setSharp]
  exact (charAt true r.arrow r.mono (x, y)).symm

/-- cat.power-objects.give-classifier, with its consequence, the remark on products with `1`, and the
paragraph on sets. -/
theorem giveClassifier :
    (∀ {C : Type u} [Category.{v} C] {One P N : C}, Terminal One → ∀ {p : With C One} {ε : N ⟶ p.prod P},
      PowerObject p ε → Terminal N ∧ Classifier (ε ≫ p.fst P)) ∧
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete C → HasPowerObjects C → HasClassifier C) ∧
    (∀ {C : Type u} [Category.{v} C] {One : C}, Terminal One → Nonempty (With C One)) ∧
    (∀ U : Set PUnit.{u + 1}, U = ∅ ∨ U = {PUnit.unit}) ∧ (∅ : Set PUnit.{u + 1}) ≠ {PUnit.unit} ∧
    ∃ a : {a : Set PUnit.{u + 1} × PUnit.{u + 1} // a.2 ∈ a.1}, a.1 = ({PUnit.unit}, PUnit.unit) ∧
      (∀ b, b = a) ∧ (elements PUnit.{u + 1} ≫ (pairs PUnit.{u + 1}).fst (Set PUnit.{u + 1})) a = {PUnit.unit} := by
  have two (U : Set PUnit.{u + 1}) : U = ∅ ∨ U = {PUnit.unit} := by
    by_cases h : PUnit.unit ∈ U
    · exact .inr (Set.ext fun _ => ⟨fun _ => rfl, fun _ => h⟩)
    · exact .inl (Set.ext fun _ => ⟨fun m => h m, fun m => m.elim⟩)
  refine ⟨fun one => classifierFrom one, fun hf h => ?_, fun {_ _ One} one => ?_, two, fun e => ?_,
    ⟨({PUnit.unit}, PUnit.unit), rfl⟩, rfl, ?_, rfl⟩
  · obtain ⟨_, one⟩ := hasTerminal hf
    exact classifierOfPowers one h
  · exact ⟨⟨fun X => X, fun X => 𝟙 X, fun X => bang one X, fun X => (TerminalFactors.isProduct one _).2⟩⟩
  · have : PUnit.unit ∈ (∅ : Set PUnit.{u + 1}) := e ▸ rfl
    exact this
  · rintro ⟨⟨U, ⟨⟩⟩, m⟩
    refine Subtype.ext (Prod.ext ((two U).resolve_left ?_) rfl)
    rintro rfl
    exact m

/-- The graph of a function of sets. -/
theorem setGraph {T Z : Type u} (a : T ⟶ Z) (t : T) : graph (pairs Z) a t = (t, a t) := setPairing _ _ t

theorem setSingle {Z : Type u} (z : Z) : ((setPower Z).single z : Set Z) = {z} := by
  refine (setOf _ _).trans (Set.ext fun z' => ⟨?_, ?_⟩)
  · rintro ⟨w, hw⟩
    have e := (setGraph (𝟙 Z) w).symm.trans hw
    exact (congrArg Prod.snd e).symm.trans (congrArg Prod.fst e)
  · rintro rfl
    exact ⟨z', setGraph (𝟙 Z) z'⟩

/-- cat.power-objects.singleton, both clauses, with the diagonal and the paragraph on sets. -/
theorem singleton :
    (∀ {C : Type u} [Category.{v} C] (c : Choice C) (Z : C),
      graph (beside c Z) (𝟙 Z) = diagonal (c.binary Z Z) ∧ Mono (diagonal (c.binary Z Z))) ∧
    (∀ {C : Type u} [Category.{v} C] {Z P N : C} {p : With C Z} {ε : N ⟶ p.prod P} (h : PowerObject p ε),
      (∀ {T : C} (a : T ⟶ Z), Mono (graph p a) ∧ Pullback (p.along a) (graph p (𝟙 Z)) (graph p a) a ∧
        a ≫ h.single = h.of (graphs p a)) ∧ Mono h.single) ∧
    (∀ {T Z : Type u} (a : T ⟶ Z) (t : T), graph (pairs Z) a t = (t, a t)) ∧
    ∀ {Z : Type u}, (∀ z : Z, ((setPower Z).single z : Set Z) = {z}) ∧
      ∀ z z' : Z, ({z} : Set Z) = {z'} → z = z' := by
  refine ⟨fun c Z => ⟨rfl, graphMonic (beside c Z) (𝟙 Z)⟩, fun h => ⟨fun a => ⟨graphMonic _ a,
    graphPullback _ a, singleAfter h a⟩, singleMonic h⟩, setGraph, fun {Z} => ⟨setSingle, fun z z' e => ?_⟩⟩
  exact (Cancellation.monoSet _).mp (singleMonic (setPower Z)) ((setSingle z).trans (e.trans (setSingle z').symm))

/-- The construction of cat.power-objects.give-exponentials.proof in sets. -/
noncomputable def setData (Y Z : Type u) : Data setChoice Y Z where
  h := setClassifier true
  hY := setPower Y
  hZ := setPower Z
  hQ := setPower (Y × Z)
  pull f g := ⟨PullbackLaws.Pairs f g, ↾fun a => a.1.1, ↾fun a => a.1.2, PullbackLaws.ofFunctions
    (funext fun a => a.2) fun _ a b e => ⟨fun t => ⟨(a t, b t), congrFun e t⟩, ⟨rfl, rfl⟩, fun _ hm =>
      funext fun t => Subtype.ext (Prod.ext (congrFun hm.1 t) (congrFun hm.2 t))⟩⟩

/-- The arrow `α(g)` in sets. -/
noncomputable def setα {X Y Z : Type u} (g : X ⟶ Set (Y × Z)) : (X × Y : Type u) ⟶ Set Z := (setData Y Z).α g

/-- In sets `α(g)` sends `(x, y)` to the set of all `z` with `(y, z) ∈ g(x)`. -/
theorem setAlpha {X Y Z : Type u} (g : X ⟶ Set (Y × Z)) (x : X) (y : Y) (z : Z) :
    z ∈ (setα g (x, y) : Set Z) ↔ (y, z) ∈ (g x : Set (Y × Z)) := by
  let r := (setData Y Z).relation g
  have hr : (setPower (Y × Z)).of r = g := (setData Y Z).relation_spec g
  have left : (setα g (x, y) : Set Z) =
      {z | ((x, y), z) ∈ Set.range (moved (re setChoice X Y Z) r).arrow} := setOf _ _
  have right : (g x : Set (Y × Z)) = {a | (x, a) ∈ Set.range r.arrow} := by rw [← hr, setOf]
  rw [left, right]
  have back : (re setChoice X Y Z).inv ((x, y), z) = (x, (y, z)) := by
    obtain ⟨a₁, a₂, a₃⟩ := re_spec setChoice X Y Z
    exact Prod.ext (types_congr_hom a₁ ((x, y), z))
      (Prod.ext (types_congr_hom a₂ ((x, y), z)) (types_congr_hom a₃ ((x, y), z)))
  have there : (re setChoice X Y Z).hom (x, (y, z)) = ((x, y), z) := by
    rw [← back]
    exact types_congr_hom (re setChoice X Y Z).inv_hom_id ((x, y), z)
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← back, ← hw]
    exact (types_congr_hom (re setChoice X Y Z).hom_inv_id (r.arrow w)).symm
  · rintro ⟨w, hw⟩
    exact ⟨w, (congrArg (re setChoice X Y Z).hom hw).trans there⟩

/-- cat.power-objects.give-exponentials, the paragraph on sets: `E` consists of the subsets of `Y × Z` with
one value at each place. -/
theorem setConstruction {Y Z E : Type u} {i : E ⟶ Set (Y × Z)}
    (hi : Equaliser i (setData Y Z).θ (bang (setData Y Z).h.one (setData Y Z).Q ≫ (setData Y Z).lam)) :
    Function.Injective i ∧ Set.range i = {F : Set (Y × Z) | ∀ y, ∃! z, (y, z) ∈ F} := by
  refine ⟨(Cancellation.monoSet i).mp ⟨fun a b e => Equalisers.monic hi a b e⟩, Set.ext fun F => ?_⟩
  let g : (PUnit : Type u) ⟶ Set (Y × Z) := ↾fun _ => F
  have test := ((setData Y Z).oneValue ((setData Y Z).α g)).symm.trans
    (((setData Y Z).condition g).trans ((setData Y Z).through hi g))
  -- The points of `E`.
  have point : F ∈ Set.range i ↔ ∃! w : (PUnit : Type u) ⟶ E, w ≫ i = g := by
    constructor
    · rintro ⟨e, he⟩
      have hw : (↾fun _ : PUnit => e) ≫ i = g := ConcreteCategory.hom_ext _ _ fun _ => he
      exact ⟨_, hw, fun w' hw' => Equalisers.monic hi w' _ (hw'.trans hw.symm)⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨w PUnit.unit, types_congr_hom hw PUnit.unit⟩
  refine point.trans (test.symm.trans ?_)
  constructor
  · rintro ⟨f, hf, _⟩ y
    have value : (setα g (PUnit.unit, y) : Set Z) = {f (PUnit.unit, y)} :=
      (types_congr_hom hf (PUnit.unit, y)).symm.trans (setSingle _)
    have iff (z : Z) : (y, z) ∈ F ↔ z = f (PUnit.unit, y) :=
      (setAlpha g PUnit.unit y z).symm.trans (by rw [value]; rfl)
    exact ⟨_, (iff _).mpr rfl, fun z hz => (iff z).mp hz⟩
  · intro h
    choose f hf only using h
    have hw : (↾fun a : PUnit × Y => f a.2) ≫ (setData Y Z).hZ.single = (setData Y Z).α g := by
      refine ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => (setSingle (f y)).trans (Set.ext fun z => ?_)
      exact Iff.trans ⟨fun e => by rw [show z = f y from e]; exact hf y, only y z⟩ (setAlpha g x y z).symm
    exact ⟨_, hw, fun f' hf' => (singleMonic (setData Y Z).hZ).right_cancellation f' _ (hf'.trans hw.symm)⟩

/-- cat.power-objects.give-exponentials, both clauses, what the proof uses, and the paragraph on sets. -/
theorem giveExponentials :
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete C → HasPowerObjects C → HasExponentials C) ∧
    (∀ {C : Type u} [Category.{v} C], FinitelyComplete C →
      (HasPowerObjects C ↔ HasExponentials C ∧ HasClassifier C)) ∧
    (∀ {C : Type u} [Category.{v} C] {c : Choice C} {Y Z : C} (D : Data c Y Z) {E : C} {i : E ⟶ D.Q},
      Equaliser i D.θ (bang D.h.one D.Q ≫ D.lam) → ∃ ev : c.prod E Y ⟶ Z, IsExp c ev) ∧
    ∀ {Y Z E : Type u} {i : E ⟶ Set (Y × Z)},
      Equaliser i (setData Y Z).θ (bang (setData Y Z).h.one (setData Y Z).Q ≫ (setData Y Z).lam) →
      Function.Injective i ∧ Set.range i = {F : Set (Y × Z) | ∀ y, ∃! z, (y, z) ∈ F} :=
  -- Step 7.
  ⟨exponentialsOfPowers, fun hf => ⟨fun h => ⟨exponentialsOfPowers hf h, giveClassifier.2.1 hf h⟩,
    fun h => fromAll hf h.1 h.2⟩, fun D _ _ hi => (D.evaluation hi).imp fun _ h => h.2, setConstruction⟩

end Sets

end Arche.Lessons.Category.PowerObjects
