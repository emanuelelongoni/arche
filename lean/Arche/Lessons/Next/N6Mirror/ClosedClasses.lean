import Arche.Lessons.Category.FormalDuality
import Mathlib.CategoryTheory.Types.Epimorphisms

/-!
When a class of categories may be turned round: cat.mirror.closed-classes.proof,
x.cat.mirror.closed-or-not.solution and x.cat.mirror.broken-line.solution.
Sentences, their duals and truth in a category are those of `FormalDuality`. In Lean `f ≫ g` is the
prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.ClosedClasses

open CategoryTheory Opposite
open Arche.Lessons.Category Arche.Lessons.Category.FormalDuality
open Arche.Lessons.Category.IsomorphismRules (Arr)

universe u v

set_option linter.checkUnivs false in
/-- A class of categories, with objects in `Type u` and arrows in `Type v`. -/
abbrev CatClass : Type (max (u + 1) (v + 1)) := ∀ (C : Type u) [Category.{v} C], Prop

/-- The class contains with each category its opposite. -/
def Closed (K : CatClass.{u, v}) : Prop := ∀ (C : Type u) [Category.{v} C], K C → K Cᵒᵖ

/-- The sentence is true in all categories of the class. -/
def TrueInAll (K : CatClass.{u, v}) (φ : Sentence) : Prop :=
  ∀ (C : Type u) [Category.{v} C], K C → Holds (ofCategory C) φ

/-- The class of all categories in which every sentence of `Γ` is true. -/
def ModelsOf (Γ : Set Sentence) : CatClass.{u, v} := fun C _ => ∀ γ ∈ Γ, Holds (ofCategory C) γ

/-- cat.duality.opposite-reading for a sentence: there are no variables to assign. -/
theorem sentenceReading (C : Type u) [Category.{v} C] (φ : Sentence) :
    Holds (ofCategory Cᵒᵖ) φ ↔ Holds (ofCategory C) φ.op := by
  have h := (oppositeReading C φ Fin.elim0 Fin.elim0).1
  have noObj : (fun i : Fin 0 => op (Fin.elim0 i : C)) = Fin.elim0 := funext fun i => i.elim0
  have noArr : (fun i : Fin 0 => star (Fin.elim0 i : Arr C)) = Fin.elim0 :=
    funext fun i => i.elim0
  rwa [noObj, noArr] at h

/-- Step 1, one direction. -/
theorem dualTrue {K : CatClass.{u, v}} (closed : Closed K) {φ : Sentence} (h : TrueInAll K φ) :
    TrueInAll K φ.op := by
  intro C _ hC
  have inOpposite : Holds (ofCategory Cᵒᵖ) φ := h Cᵒᵖ (closed C hC)
  exact (sentenceReading C φ).mp inOpposite

/-- Step 1. For the converse apply this to `φ.op`, whose dual is `φ`. -/
theorem partA {K : CatClass.{u, v}} (closed : Closed K) (φ : Sentence) :
    TrueInAll K φ ↔ TrueInAll K φ.op := by
  refine ⟨dualTrue closed, fun h => ?_⟩
  have twice := dualTrue closed h
  rwa [φ.op_op] at twice

/-- Step 2. -/
theorem partB (Γ : Set Sentence) :
    Closed (ModelsOf.{u, v} Γ) ↔ ∀ γ ∈ Γ, TrueInAll (ModelsOf.{u, v} Γ) γ.op := by
  constructor
  · intro closed γ hγ
    exact (partA closed γ).mp fun C _ hC => hC γ hγ
  · intro h C _ hC γ hγ
    have dual : Holds (ofCategory C) γ.op := h γ hγ C hC
    exact (sentenceReading C γ).mpr dual

/-- cat.mirror.closed-classes.proof: parts (a) and (b), and the remark that no axioms at all give
the duality principle. -/
theorem closedClasses :
    (∀ K : CatClass.{u, v}, Closed K → ∀ φ : Sentence, TrueInAll K φ ↔ TrueInAll K φ.op) ∧
    (∀ Γ : Set Sentence,
      Closed (ModelsOf.{u, v} Γ) ↔ ∀ γ ∈ Γ, TrueInAll (ModelsOf.{u, v} Γ) γ.op) ∧
    ((∀ (C : Type u) [Category.{v} C], ModelsOf ∅ C) ∧
      ∀ φ : Sentence, Valid.{u, v} φ ↔ Valid.{u, v} φ.op) := by
  have all : ∀ (C : Type u) [Category.{v} C], ModelsOf ∅ C := fun _ _ _ h => h.elim
  refine ⟨fun K closed => partA closed, partB, all, fun φ => ?_⟩
  have h := partA (K := ModelsOf.{u, v} ∅) (fun C _ _ => all Cᵒᵖ) φ
  exact ⟨fun k C _ => h.mp (fun D _ _ => k D) C (all C),
    fun k C _ => h.mpr (fun D _ _ => k D) C (all C)⟩

/-! ### Which kinds of categories may be turned round? -/

/-- (a) Every arrow is an isomorphism. -/
def AllIso : CatClass.{u, v} := fun C _ => ∀ {A B : C} (f : A ⟶ B), IsIso f
/-- (b) At most one arrow from any object to any other. -/
def AtMostOne : CatClass.{u, v} := fun C _ => ∀ {A B : C} (f g : A ⟶ B), f = g
/-- (c) There is a terminal object. -/
def HasTerminal : CatClass.{u, v} := fun C _ => ∃ T : C, Universal.Terminal T
/-- (d) There are an initial and a terminal object. -/
def HasBoth : CatClass.{u, v} :=
  fun C _ => (∃ I : C, Universal.Initial I) ∧ ∃ T : C, Universal.Terminal T
/-- (e) Every arrow that is monic and epic is an isomorphism. -/
def Balanced : CatClass.{u, v} := fun C _ => ∀ {A B : C} (f : A ⟶ B), Mono f → Epi f → IsIso f
/-- (f) Every epic arrow has a section. -/
def EpicsSplit : CatClass.{u, v} :=
  fun C _ => ∀ {A B : C} (f : A ⟶ B), Epi f → ∃ s : B ⟶ A, s ≫ f = 𝟙 B

/-- Step 1. The conditions (a), (b), (d) and (e) do not change when they are read in `Cᵒᵖ`. -/
theorem fourClosed : Closed AllIso.{u, v} ∧ Closed AtMostOne.{u, v} ∧ Closed HasBoth.{u, v} ∧
    Closed Balanced.{u, v} := by
  refine ⟨fun C _ h A B f => ?_, fun C _ h A B f g => ?_, fun C _ h => ?_,
    fun C _ h A B f mono epi => ?_⟩
  · exact (isoNotions f.unop).2.mp (h f.unop)
  · -- The arrows `A ⟶ B` of the opposite are the arrows `B ⟶ A`.
    exact Quiver.Hom.unop_inj (h f.unop g.unop)
  · obtain ⟨⟨I, hI⟩, ⟨T, hT⟩⟩ := h
    exact ⟨⟨op T, (endNotions T).2.mp hT⟩, ⟨op I, (endNotions I).1.mp hI⟩⟩
  · have epi' : Epi f.unop := (cancelNotions f.unop).2.mpr mono
    have mono' : Mono f.unop := (cancelNotions f.unop).1.mpr epi
    exact (isoNotions f.unop).2.mp (h f.unop mono' epi')

/-- Step 2. In `ℕᵒᵖ` there is an arrow `m ⟶ n` exactly if `m ≥ n`. The number 0 is terminal. In the
opposite category a terminal object would be at least as large as every number. -/
theorem numbersDown : (∀ m n : ℕ, Nonempty (op m ⟶ op n) ↔ m ≥ n) ∧
    Universal.Terminal (op 0 : ℕᵒᵖ) ∧ ¬ ∃ T : ℕᵒᵖᵒᵖ, Universal.Terminal T := by
  refine ⟨fun m n => ⟨fun ⟨f⟩ => leOfHom f.unop, fun h => ⟨(homOfLE h).op⟩⟩, ?_, ?_⟩
  · rintro ⟨n⟩
    exact ⟨(homOfLE (Nat.zero_le n)).op, fun g => Subsingleton.elim _ _⟩
  · rintro ⟨⟨⟨m⟩⟩, h⟩
    obtain ⟨f, _⟩ := h (op (op (m + 1)))
    exact Nat.not_succ_le_self m (leOfHom f.unop.unop)

/-- Step 3. Every epic function has a section, but the function from the empty set to a set with one
element, which is epic in the opposite category, has none there. -/
theorem setsSections : EpicsSplit (Type u) ∧ ¬ EpicsSplit (Type u)ᵒᵖ := by
  constructor
  · intro A B f epi
    have onto : Function.Surjective f := (epi_iff_surjective f).mp epi
    choose s hs using onto
    exact ⟨TypeCat.ofHom s, by ext b; exact hs b⟩
  · intro h
    let f : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun x => x.elim
    have injective : Mono f := ⟨fun g k _ => by ext x; exact (g x).elim⟩
    obtain ⟨r, _⟩ := h f.op ((cancelNotions f).1.mp injective)
    exact (r.unop PUnit.unit).elim

/-- x.cat.mirror.closed-or-not.solution: (a), (b), (d) and (e) may be turned round, (c) and (f) may
not, with the counterexamples. -/
theorem closedOrNot :
    (Closed AllIso.{u, v} ∧ Closed AtMostOne.{u, v} ∧ Closed HasBoth.{u, v} ∧
      Closed Balanced.{u, v}) ∧
    (¬ Closed HasTerminal.{0, 0} ∧ HasTerminal ℕᵒᵖ ∧ ¬ HasTerminal ℕᵒᵖᵒᵖ) ∧
    (¬ Closed EpicsSplit.{u + 1, u} ∧ EpicsSplit (Type u) ∧ ¬ EpicsSplit (Type u)ᵒᵖ) :=
  ⟨fourClosed,
    ⟨fun h => numbersDown.2.2 (h ℕᵒᵖ ⟨_, numbersDown.2.1⟩), ⟨_, numbersDown.2.1⟩,
      numbersDown.2.2⟩,
    ⟨fun h => setsSections.2 (h (Type u) setsSections.1), setsSections⟩⟩

/-! ### The line that does not turn -/

/-- The axiom (E): every arrow whose target is an initial object is an isomorphism. -/
def AxiomE : CatClass.{u, v} :=
  fun C _ => ∀ {X I : C} (f : X ⟶ I), Universal.Initial I → IsIso f

/-- The mirror image of (E): every arrow whose source is a terminal object is an isomorphism. -/
def MirrorE : CatClass.{u, v} :=
  fun C _ => ∀ {T X : C} (f : T ⟶ X), Universal.Terminal T → IsIso f

/-- The mirror image of (E) is (E) in the opposite category. -/
theorem mirrorE_iff (C : Type u) [Category.{v} C] : MirrorE C ↔ AxiomE Cᵒᵖ := by
  constructor
  · intro h X I f hI
    exact (isoNotions f.unop).2.mp (h f.unop ((endNotions I.unop).2.mpr hI))
  · intro h T X f hT
    exact (isoNotions f).2.mpr (h f.op ((endNotions T).2.mp hT))

/-- The initial objects of the category of sets are the empty sets. -/
theorem initialEmpty (I : Type u) : Universal.Initial I ↔ IsEmpty I := by
  constructor
  · intro h
    obtain ⟨f, _⟩ := h PEmpty.{u + 1}
    exact ⟨fun x => (f x).elim⟩
  · intro empty X
    exact ⟨TypeCat.ofHom fun x => (empty.false x).elim, fun g => by
      ext x; exact (empty.false x).elim⟩

/-- Step 1. A function into the empty set has the empty set as its source. -/
theorem setsE : AxiomE (Type u) := by
  intro X I f hI
  have none : IsEmpty I := (initialEmpty I).mp hI
  have source : IsEmpty X := ⟨fun x => none.false (f x)⟩
  exact ⟨TypeCat.ofHom fun x => (none.false x).elim,
    by ext x; exact (source.false x).elim, by ext x; exact (none.false x).elim⟩

/-- Step 2, the lines after the first. If `f : X ⟶ I` is an isomorphism and `I` is initial, the
only arrow `X ⟶ Y` is `k ∘ f`. -/
theorem afterFirstLine {C : Type u} [Category.{v} C] {X I : C} (f : X ⟶ I)
    (iso : IsIso f) (hI : Universal.Initial I) : Universal.Initial X := by
  intro Y
  obtain ⟨k, only⟩ := hI Y
  refine ⟨f ≫ k, fun w => ?_⟩
  have back : inv f ≫ w = k := only _
  rw [← back, IsIso.hom_inv_id_assoc]

/-- Step 4. The same lines turned round are correct in every category. -/
theorem afterFirstLineMirror {C : Type u} [Category.{v} C] {T X : C} (f : T ⟶ X)
    (iso : IsIso f) (hT : Universal.Terminal T) : Universal.Terminal X := by
  intro Y
  obtain ⟨k, only⟩ := hT Y
  refine ⟨k ≫ f, fun w => ?_⟩
  have back : w ≫ inv f = k := only _
  rw [← back, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Step 3. A set with one element is terminal, it has a function to a set with two elements, and
that set is not terminal. -/
theorem pointInPair : ∃ (T X : Type u) (_ : T ⟶ X), Universal.Terminal T ∧
    ¬ Universal.Terminal X := by
  refine ⟨PUnit, ULift Bool, TypeCat.ofHom fun _ => ⟨true⟩, fun Y => ?_, fun h => ?_⟩
  · exact ⟨TypeCat.ofHom fun _ => PUnit.unit, fun g => rfl⟩
  · obtain ⟨f, only⟩ := h PUnit
    let yes : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨true⟩
    let no : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨false⟩
    have same : yes = no := (only yes).trans (only no).symm
    have value : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ :=
      congrArg (fun g : PUnit.{u + 1} ⟶ ULift.{u} Bool => g PUnit.unit) same
    exact Bool.noConfusion (congrArg ULift.down value)

/-- x.cat.mirror.broken-line.solution, parts (a) to (d). -/
theorem brokenLine :
    -- (a) The category of sets satisfies (E).
    AxiomE (Type u) ∧
    -- (b) From (E): what has an arrow to an initial object is initial.
    (∀ (C : Type u) [Category.{v} C], AxiomE C → ∀ {X I : C} (_ : X ⟶ I),
      Universal.Initial I → Universal.Initial X) ∧
    -- (c) The mirror image of the conclusion is false for sets.
    (¬ ∀ {T X : Type u} (_ : T ⟶ X), Universal.Terminal T → Universal.Terminal X) ∧
    -- (d) The first line is lost: the mirror image of (E), which is (E) in the opposite, fails for
    -- sets, and the arrow of (c) breaks it. The other lines, turned round, hold in every category.
    ((∀ (C : Type u) [Category.{v} C], MirrorE C ↔ AxiomE Cᵒᵖ) ∧ ¬ MirrorE (Type u) ∧
      (∀ {T X : Type u} (f : T ⟶ X), Universal.Terminal T → ¬ Universal.Terminal X →
        ¬ IsIso f) ∧
      ∀ (C : Type u) [Category.{v} C] {T X : C} (f : T ⟶ X), IsIso f →
        Universal.Terminal T → Universal.Terminal X) := by
  have broken {T X : Type u} (f : T ⟶ X) (hT : Universal.Terminal T)
      (hX : ¬ Universal.Terminal X) : ¬ IsIso f :=
    fun iso => hX (afterFirstLineMirror f iso hT)
  obtain ⟨T, X, f, hT, hX⟩ := pointInPair.{u}
  refine ⟨setsE, fun C _ e X I g hI => ?_, fun h => hX (h f hT),
    fun C _ => mirrorE_iff C, fun h => broken f hT hX (h f hT), broken,
    fun C _ _ _ g => afterFirstLineMirror g⟩
  -- The first line quotes (E).
  have iso : IsIso g := e g hI
  exact afterFirstLine g iso hI

end Arche.Lessons.Next.N6Mirror.ClosedClasses
