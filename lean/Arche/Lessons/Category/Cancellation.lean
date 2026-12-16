import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Arche.Lessons.Category.RoundTrips

/-! M016. In the reading, u ≫ v is written v ∘ u. We work in the
category of an order, in Type u with all functions, and in an arbitrary
category for the loop argument. -/

namespace Arche.Cancellation
open CategoryTheory

universe u v

/-- D is false and S is true. Preorder.smallCategory composes by transitivity. -/
def fileArrow : false ⟶ true := homOfLE (by decide)

theorem moveLaws {a b c d : Bool} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    a ≤ c ∧ 𝟙 a ≫ f = f ∧ f ≫ 𝟙 b = f ∧ (f ≫ g) ≫ h = f ≫ g ≫ h :=
  ⟨le_trans f.le g.le, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem noReturn : IsEmpty (true ⟶ false) :=
  ⟨fun r => (by decide : ¬ true ≤ false) (leOfHom r)⟩

theorem filing : Mono fileArrow ∧ Epi fileArrow ∧ IsEmpty (true ⟶ false) ∧
    (¬ IsIso fileArrow) ∧ ¬ CategoryTheory.Balanced Bool := by
  -- Arrive. Either both arrows wait at D, or one would come down from S.
  have arrives : Mono fileArrow := by
    constructor
    intro X g h _
    cases X
    · exact (show g = 𝟙 false from Subsingleton.elim _ _).trans (Subsingleton.elim _ _)
    · exact (noReturn.false g).elim
  -- Leave. Either a return is required, or both arrows wait at S.
  have leaves : Epi fileArrow := by
    constructor
    intro X g h _
    cases X
    · exact (noReturn.false g).elim
    · exact (show g = 𝟙 true from Subsingleton.elim _ _).trans (Subsingleton.elim _ _)
  -- A two-sided inverse in particular needs an arrow back.
  have fails : ¬ IsIso fileArrow := fun i => noReturn.false i.out.choose
  exact ⟨arrives, leaves, noReturn, fails, fun bal => fails (bal.isIso_of_mono_of_epi fileArrow)⟩

section Sets
variable {A B : Type u}

/-- Theorems 12 and 13, Set parts. -/
theorem monoSet (f : A ⟶ B) : Mono f ↔ Function.Injective f := by
  -- Cancel point by point.
  have cancel (inj : Function.Injective f) : Mono f := by
    constructor
    intro X g h eq
    apply TypeCat.homEquiv.injective
    funext x
    exact inj (types_congr_hom eq x)
  -- A collision gives two different jobs on one input.
  refine ⟨?_, cancel⟩
  intro mono a b same
  by_contra diff
  let g : PUnit.{u+1} ⟶ A := TypeCat.ofHom fun _ => a
  let h : PUnit.{u+1} ⟶ A := TypeCat.ofHom fun _ => b
  have jobs : g ≠ h := fun eq => diff (types_congr_hom eq PUnit.unit)
  have agree : g ≫ f = h ≫ f := by
    apply TypeCat.homEquiv.injective
    funext _
    exact same
  exact jobs (mono.right_cancellation g h agree)

/-- Theorems 14 and 15, Set parts. Use blue (false) and gold (true). -/
theorem epiSet (f : A ⟶ B) : Epi f ↔ Function.Surjective f := by
  classical
  -- A disagreement is reached by some input.
  have cancel (onto : Function.Surjective f) : Epi f := by
    constructor
    intro Y g h eq
    by_contra diff
    have dispute : ∃ y, g y ≠ h y := by
      by_contra! same
      exact diff (TypeCat.homEquiv.injective (funext same))
    obtain ⟨y, hy⟩ := dispute
    obtain ⟨x, rfl⟩ := onto y
    exact hy (types_congr_hom eq x)
  -- Colour the whole complement, not just one missed value.
  refine ⟨?_, cancel⟩
  intro epi y
  by_contra missed
  let g : B ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ => ⟨false⟩
  let h : B ⟶ ULift.{u} Bool :=
    TypeCat.ofHom fun z => ⟨if ∃ x, f x = z then false else true⟩
  have jobs : g ≠ h := by
    intro eq
    have conflict := congrArg ULift.down (types_congr_hom eq y)
    change false = (if ∃ x, f x = y then false else true) at conflict
    rw [ite_eq_right missed] at conflict
    contradiction
  have agree : f ≫ g = f ≫ h := by
    apply TypeCat.homEquiv.injective
    funext x
    apply ULift.ext
    exact (ite_eq_left (show ∃ a, f a = f x from ⟨x, rfl⟩)).symm
  exact jobs (epi.left_cancellation g h agree)

/-- Send y to the unique preimage and check each round trip. -/
theorem balancedSet : CategoryTheory.Balanced (Type u) := by
  constructor
  intro A B f mono epi
  have inj := (monoSet f).mp mono
  have onto := (epiSet f).mp epi
  choose r out using onto
  have back (x) : r (f x) = x := inj (out _)
  exact ⟨TypeCat.ofHom r, TypeCat.homEquiv.injective (funext back),
    TypeCat.homEquiv.injective (funext out)⟩

theorem noEmptyTarget [Nonempty A] [IsEmpty B] : IsEmpty (A ⟶ B) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨fun g => isEmptyElim (g a)⟩

theorem emptyCases (f : A ⟶ B) [IsEmpty A] :
    Mono f ∧ (IsEmpty B → Epi f ∧ IsIso f) ∧
    (Nonempty B → (¬ Epi f) ∧ IsEmpty (B ⟶ A)) := by
  have mono : Mono f := (monoSet f).mpr fun {a} => isEmptyElim a
  refine ⟨mono, ?_, ?_⟩
  · intro empty
    have epi : Epi f := (epiSet f).mpr fun b => empty.false b |>.elim
    exact ⟨epi, balancedSet.isIso_of_mono_of_epi f⟩
  · intro present
    refine ⟨?_, noEmptyTarget⟩
    intro epi
    obtain ⟨b⟩ := present
    obtain ⟨a, _⟩ := (epiSet f).mp epi b
    exact isEmptyElim a

end Sets

/-- Definition 38, unpacking both quantifiers and trying both roles. -/
theorem orderEnds :
    (∀ X : Bool, ∃! _f : false ⟶ X, True) ∧ (∀ X : Bool, ∃! _f : X ⟶ true, True) ∧
    (¬ ∀ X : Bool, ∃! _f : true ⟶ X, True) ∧ (¬ ∀ X : Bool, ∃! _f : X ⟶ false, True) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    cases X
    · exact ⟨𝟙 false, trivial, fun _ _ => Subsingleton.elim _ _⟩
    · exact ⟨fileArrow, trivial, fun _ _ => Subsingleton.elim _ _⟩
  · intro X
    cases X
    · exact ⟨fileArrow, trivial, fun _ _ => Subsingleton.elim _ _⟩
    · exact ⟨𝟙 true, trivial, fun _ _ => Subsingleton.elim _ _⟩
  · intro h
    obtain ⟨g, _, _⟩ := h false
    exact noReturn.false g
  · intro h
    obtain ⟨g, _, _⟩ := h true
    exact noReturn.false g

theorem initialSet (I : Type u) :
    (∀ X : Type u, ∃! _f : I ⟶ X, True) ↔ IsEmpty I := by
  -- Start empty. No input can distinguish two functions.
  have start (empty : IsEmpty I) (X : Type u) : ∃! _f : I ⟶ X, True := by
    refine ⟨TypeCat.ofHom (fun i => (empty.false i).elim), trivial, ?_⟩
    intro g _
    apply TypeCat.homEquiv.injective
    funext i
    exact (empty.false i).elim
  refine ⟨?_, start⟩
  intro initial
  obtain ⟨f, _, _⟩ := initial PEmpty.{u+1}
  exact ⟨fun i => (f i).elim⟩

theorem terminalSet (T : Type u) :
    (∀ X : Type u, ∃! _f : X ⟶ T, True) ↔ ∃! _t : T, True := by
  -- Finish at one point. Every input has a forced value.
  have finish (one : ∃! _t : T, True) (X : Type u) : ∃! _f : X ⟶ T, True := by
    obtain ⟨t, _, only⟩ := one
    refine ⟨TypeCat.ofHom (fun _ => t), trivial, ?_⟩
    intro g _
    apply TypeCat.homEquiv.injective
    funext x
    exact only (g x) trivial
  refine ⟨?_, finish⟩
  intro terminal
  obtain ⟨f, _, only⟩ := terminal PUnit.{u+1}
  refine ⟨f PUnit.unit, trivial, ?_⟩
  intro t _
  exact types_congr_hom (only (TypeCat.ofHom fun _ => t) trivial) PUnit.unit

/-- Insert a loop at B, use the test equation under precomposition by s,
then remove the loop. No assumption on the trip from A is used. -/
theorem loop {C : Type u} [Category.{v} C] {A B : C}
    (p : A ⟶ B) (s : B ⟶ A) (sectionEq : s ≫ p = 𝟙 B) : Epi p := by
  constructor
  intro Z g h eq
  calc
    g = 𝟙 B ≫ g := (Category.id_comp g).symm
    _ = (s ≫ p) ≫ g := congrArg (· ≫ g) sectionEq.symm
    _ = s ≫ (p ≫ g) := Category.assoc _ _ _
    _ = s ≫ (p ≫ h) := congrArg (s ≫ ·) eq
    _ = (s ≫ p) ≫ h := (Category.assoc _ _ _).symm
    _ = 𝟙 B ≫ h := congrArg (· ≫ h) sectionEq
    _ = h := Category.id_comp h

def writer : ℤ ⟶ (ℤ × ℤ) := TypeCat.ofHom RoundTrips.write
def reader : (ℤ × ℤ) ⟶ ℤ := TypeCat.ofHom RoundTrips.readSlip

/-- Only use the function equations from M013, in Set. -/
theorem slips : (writer ≫ reader = 𝟙 ℤ) ∧ Epi reader ∧
    reader (4, 7) = 3 ∧ writer 3 = (3, 6) ∧ reader ≫ writer ≠ 𝟙 (ℤ × ℤ) := by
  obtain ⟨_, _, _, _, recover, r, w, fails⟩ := RoundTrips.slips
  have sectionEq : writer ≫ reader = 𝟙 ℤ := TypeCat.homEquiv.injective recover
  exact ⟨sectionEq, loop reader writer sectionEq, r, w,
    fun eq => fails (congrArg TypeCat.homEquiv eq)⟩

/-- The complete Set exercise, including both empty-domain branches and
the impossible nonempty-to-empty case. -/
theorem setPractice :
    (∀ {A B : Type u} (f : A ⟶ B), Mono f ↔ Function.Injective f) ∧
    (∀ {A B : Type u} (f : A ⟶ B), Epi f ↔ Function.Surjective f) ∧
    CategoryTheory.Balanced (Type u) ∧
    (∀ {A B : Type u} (f : A ⟶ B) [IsEmpty A],
      Mono f ∧ (IsEmpty B → Epi f ∧ IsIso f) ∧
      (Nonempty B → (¬ Epi f) ∧ IsEmpty (B ⟶ A))) ∧
    (∀ {A B : Type u} [Nonempty A] [IsEmpty B], IsEmpty (A ⟶ B)) :=
  ⟨fun f => monoSet f, fun f => epiSet f, balancedSet, fun f _ => emptyCases f,
    fun _ _ => noEmptyTarget⟩

/-- The four roles and the two classifications in the endpoint exercise. -/
theorem endpointPractice :
    ((∀ X : Bool, ∃! _f : false ⟶ X, True) ∧ (∀ X : Bool, ∃! _f : X ⟶ true, True) ∧
      (¬ ∀ X : Bool, ∃! _f : true ⟶ X, True) ∧ (¬ ∀ X : Bool, ∃! _f : X ⟶ false, True)) ∧
    (∀ I : Type u, (∀ X : Type u, ∃! _f : I ⟶ X, True) ↔ IsEmpty I) ∧
    (∀ T : Type u, (∀ X : Type u, ∃! _f : X ⟶ T, True) ↔ ∃! _t : T, True) :=
  ⟨orderEnds, initialSet, terminalSet⟩

end Arche.Cancellation
