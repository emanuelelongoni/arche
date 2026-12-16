import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.ULift
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Small.Defs
import Arche.Lessons.Category.RoundTrips

/-! M014. Fix U = Type 0 and V = Type 1 throughout the examples.
Objects of Grp(U) are implementations, not isomorphism classes. -/
namespace Arche.GroupSize
open CategoryTheory

/-- Smith's product rule also supplies the unit field required by GrpCat. -/
def fromRule {G H : GrpCat.{0}} (f : G → H) (rule : ∀ a b, f (a * b) = f a * f b) :
    G ⟶ H :=
  GrpCat.ofHom {
    toFun := f
    map_mul' := rule
    map_one' := by
      apply mul_left_cancel (a := f 1)
      rw [← rule, one_mul, mul_one] }

def dot : Bool → GrpCat.{0}
  | false => GrpCat.of PUnit
  | true => GrpCat.of (Multiplicative ℤ)

theorem differentDots : Function.Injective dot := by
  have ne : dot false ≠ dot true := by
    intro eq
    have single : Subsingleton (dot false) := inferInstanceAs (Subsingleton PUnit.{1})
    rw [eq] at single
    exact (by decide : (0 : ℤ) ≠ 1) (Subsingleton.elim
      (α := dot true) (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)))
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

/-- Each arrow carries a single field, the ambient arrow with the given ends.
The induced category inherits identities and composition at those ends. -/
abbrev Dots : Type := InducedCategory GrpCat dot
def keepAll (A B : Dots) : (A ⟶ B) ≃ (dot A ⟶ dot B) := InducedCategory.homEquiv

theorem inherited (A B C : Dots) (f : A ⟶ B) (g : B ⟶ C) :
    keepAll A A (𝟙 A) = 𝟙 (dot A) ∧
    keepAll A C (f ≫ g) = keepAll A B f ≫ keepAll B C g := ⟨rfl, rfl⟩

theorem loops : ∃ f g : dot true ⟶ dot true,
    f (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) ∧
    g (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (0 : ℤ) ∧
    (∀ x, f x = x) ∧ (∀ x, g x = Multiplicative.ofAdd (0 : ℤ)) ∧ f ≠ g := by
  let f : dot true ⟶ dot true := fromRule id (fun _ _ => rfl)
  let g : dot true ⟶ dot true := fromRule (fun _ => 1) (fun _ _ => (one_mul _).symm)
  refine ⟨f, g, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro eq
  have collapse := congrArg (fun h : dot true ⟶ dot true => h (Multiplicative.ofAdd (1 : ℤ))) eq
  exact (by decide : (1 : ℤ) ≠ 0) collapse

abbrev copy (G : GrpCat.{0}) : GrpCat.{1} := GrpCat.of (ULift.{1} G)
abbrev upDot (A : Dots) : GrpCat.{1} := copy (dot A)

theorem differentCopies : Function.Injective upDot := by
  have ne : upDot false ≠ upDot true := by
    intro eq
    have single : Subsingleton (upDot false) :=
      inferInstanceAs (Subsingleton (ULift.{1} PUnit.{1}))
    rw [eq] at single
    have collapse := Subsingleton.elim (α := upDot true)
      (ULift.up (Multiplicative.ofAdd (0 : ℤ))) (ULift.up (Multiplicative.ofAdd (1 : ℤ)))
    exact (by decide : (0 : ℤ) ≠ 1) (congrArg ULift.down collapse)
  intro i j h
  change Bool at i j
  cases i <;> cases j
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

variable {G H K : GrpCat.{0}}

def liftArrow (f : G ⟶ H) : copy G ⟶ copy H :=
  GrpCat.ofHom {
    toFun := fun x => ULift.up (f x.down)
    map_one' := congrArg ULift.up (map_one f.hom)
    map_mul' := fun x y => congrArg ULift.up (map_mul f.hom x.down y.down) }

def lowerArrow (h : copy G ⟶ copy H) : G ⟶ H :=
  GrpCat.ofHom {
    toFun := fun x => (h (ULift.up x)).down
    map_one' := congrArg ULift.down (map_one h.hom)
    map_mul' := fun x y => congrArg ULift.down (map_mul h.hom (ULift.up x) (ULift.up y)) }

/-- Lowering after lifting fixes each old value. In the other direction
test at a wrapped input, which accounts for every element upstairs. -/
def transport (G H : GrpCat.{0}) : (G ⟶ H) ≃ (copy G ⟶ copy H) where
  toFun := liftArrow
  invFun := lowerArrow
  left_inv f := GrpCat.ext fun x => Eq.refl (f x)
  right_inv h := GrpCat.ext fun ⟨x⟩ => Eq.refl (h (ULift.up x))

theorem liftIdle (G : GrpCat.{0}) : liftArrow (𝟙 G) = 𝟙 (copy G) :=
  GrpCat.ext fun ⟨_⟩ => rfl

theorem liftComposite (f : G ⟶ H) (g : H ⟶ K) :
    liftArrow (f ≫ g) = liftArrow f ≫ liftArrow g :=
  GrpCat.ext fun ⟨x⟩ => Eq.refl (ULift.up (g (f x)))

def liftBox (A B : Dots) : (A ⟶ B) ≃ (upDot A ⟶ upDot B) :=
  (keepAll A B).trans (transport _ _)

def liftTriples : (Σ A B : Dots, A ⟶ B) ≃ (Σ A B : Dots, upDot A ⟶ upDot B) :=
  Equiv.sigmaCongrRight fun A => Equiv.sigmaCongrRight (liftBox A)

/-- Put 1 at the address of each function reading 0 there, and 0 elsewhere. -/
theorem diagonal (X : Type) (j : (X → ℤ) → X) : ¬ Function.Injective j := by
  classical
  intro inj
  let test := fun x => ∃ s, j s = x ∧ s x = 0
  let d : X → ℤ := fun x => if test x then 1 else 0
  by_cases zero : d (j d) = 0
  · have yes : test (j d) := ⟨d, rfl, zero⟩
    exact (by decide : (1 : ℤ) ≠ 0) ((ite_eq_left yes).symm.trans zero)
  · have no : ¬ test (j d) := by
      rintro ⟨s, addr, value⟩
      obtain rfl := inj addr
      exact zero value
    exact zero (ite_eq_right no)

variable {I : Type}

/-- Pool a proposed list of small carriers and tag any purported match. -/
theorem escapes (C : I → Type) (i : I) : ¬ Nonempty (((Σ k, C k) → ℤ) ≃ C i) := by
  rintro ⟨e⟩
  let tag : C i → Σ k, C k := Sigma.mk i
  have separate : Function.Injective tag := sigma_mk_injective
  exact diagonal _ (tag ∘ e) (separate.comp e.injective)

theorem missingGroup (F : I → GrpCat.{0}) :
    ∃ G : GrpCat.{0}, ∀ i, ¬ Nonempty (G ≃ F i) := by
  let X := Σ i, (F i).carrier
  refine ⟨GrpCat.of (Multiplicative (X → ℤ)), ?_⟩
  rintro i ⟨e⟩
  exact escapes (fun k => (F k).carrier) i ⟨Multiplicative.ofAdd.trans e⟩

theorem missingIso (F : I → GrpCat.{0}) :
    ∃ G : GrpCat.{0}, ∀ i, ¬ Nonempty (G ≃* F i) := by
  obtain ⟨G, missed⟩ := missingGroup F
  exact ⟨G, fun i ⟨e⟩ => missed i ⟨e.toEquiv⟩⟩

/-- A small copy would list every object. A small copy of the triples
would do so too, by projecting their sources and testing identities. -/
theorem noLists (C : Type 1) [Category.{0} C]
    (miss : ∀ {J : Type} (F : J → C), ¬ Function.Surjective F) :
    ¬ Small.{0} C ∧ ¬ Small.{0} (Σ A B : C, A ⟶ B) := by
  constructor
  · rintro ⟨J, ⟨e⟩⟩
    exact miss e.symm e.symm.surjective
  · rintro ⟨J, ⟨e⟩⟩
    apply miss (fun j => (e.symm j).1)
    intro A
    refine ⟨e ⟨A, A, 𝟙 A⟩, ?_⟩
    exact congrArg Sigma.fst (e.symm_apply_apply ⟨A, A, 𝟙 A⟩)

theorem groupSizes : ¬Small.{0} GrpCat.{0} ∧ ¬Small.{0} (Σ A B : GrpCat.{0}, A ⟶ B) := by
  apply noLists
  intro J F all
  obtain ⟨G, missed⟩ := missingGroup F
  obtain ⟨i, rfl⟩ := all G
  exact missed i ⟨Equiv.refl _⟩

/-- The arrow in the discrete example gives equality of the labels.
After substituting that equality the arrow is the identity. -/
theorem onlyIdentities {X : Type} {a b : Discrete X} (f : a ⟶ b) :
    ∃ h : a = b, f = eqToHom h := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  have eq : x = y := f.eq
  subst y
  exact ⟨rfl, rfl⟩

theorem missingCategory (F : I → Cat.{0,0}) :
    ∃ C : Cat.{0,0}, ∀ i, ¬ Nonempty (C ≃ F i) := by
  let X := Σ i, (F i).α
  refine ⟨Cat.of (Discrete (X → ℤ)), ?_⟩
  rintro i ⟨e⟩
  exact escapes (fun k => (F k).α) i ⟨discreteEquiv.symm.trans e⟩

theorem categorySizes : ¬Small.{0} Cat.{0,0} ∧ ¬Small.{0} (Σ A B : Cat.{0,0}, A ⟶ B) := by
  apply noLists
  intro J F all
  obtain ⟨C, missed⟩ := missingCategory F
  obtain ⟨i, rfl⟩ := all C
  exact missed i ⟨Equiv.refl _⟩

/-- Cat(U) itself as one object after changing the bound on objects. -/
def bounded : Cat.{0,1} := Cat.of Cat.{0,0}

/-- Return exercise. Both indexing choices are small, and only the
individual boxes require small copies. -/
theorem collect (D : Type) (box : D → D → Type 1) (h : ∀ i j, Small.{0} (box i j)) :
    Small.{0} (Σ i j : D, box i j) := by
  let _ (i j : D) : Small.{0} (box i j) := h i j
  exact small_sigma (fun i => Σ j, box i j)

end Arche.GroupSize
