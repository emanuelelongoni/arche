import Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Levels
import Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy
import TauCeti.ModelTheory.SetTheory.Pair

/-! A finite specification of a truth table for (A, ∈).

An environment is a stack. Extending an assignment by x is the ordered
pair (x, e). The selectors are graphs of constants and projections on
these stacks. Their two recursion equations only have to hold on pushes.
R is a family of truth sets of environments. Closure ensures that no
formulas are lost. Conversely a tag on each truth set, decreasing on
subformulas, prevents any extra predicates from entering the family.

All quantifiers below are bounded. In particular these conditions can
be inspected in a transitive set with the witnesses as elements. -/
set_option autoImplicit false
namespace Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared
noncomputable section
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory
universe u


variable (A E U R H Q : ZFSet.{u})

def Total (f : ZFSet.{u}) :=
  ∀ e ∈ E, ∃ x ∈ A, ∀ y ∈ A, pair e y ∈ f ↔ y = x

def Head (f : ZFSet.{u}) :=
  ∀ e ∈ E, ∀ x ∈ A, pair (pair x e) x ∈ f

def Shift (f g : ZFSet.{u}) :=
  ∀ e ∈ E, ∀ x ∈ A, ∀ y ∈ A, pair (pair x e) y ∈ g ↔ pair e y ∈ f

def Selectors :=
  (∃ e ∈ E, e = e) ∧ (∀ e ∈ E, ∀ x ∈ A, pair x e ∈ E) ∧
  (∀ f ∈ U, Total A E f) ∧ (∃ f ∈ U, Head A E f) ∧
  (∀ x ∈ A, ∃ f ∈ U, ∀ e ∈ E, pair e x ∈ f) ∧
  (∀ f ∈ U, ∃ g ∈ U, Shift A E f g) ∧
  (∀ f ∈ U, Head A E f ∨ ∃ g ∈ U, Shift A E g f)

def BotRow (r : ZFSet.{u}) := ∀ e ∈ E, e ∉ r

def EqRow (f g r : ZFSet.{u}) :=
  ∀ e ∈ E, ∀ a ∈ A, ∀ b ∈ A, pair e a ∈ f → pair e b ∈ g → (e ∈ r ↔ a = b)

def MemRow (f g r : ZFSet.{u}) :=
  ∀ e ∈ E, ∀ a ∈ A, ∀ b ∈ A, pair e a ∈ f → pair e b ∈ g → (e ∈ r ↔ a ∈ b)

def ImpRow (p q r : ZFSet.{u}) := ∀ e ∈ E, e ∈ r ↔ (e ∈ p → e ∈ q)

def AllRow (p r : ZFSet.{u}) := ∀ e ∈ E, e ∈ r ↔ ∀ x ∈ A, pair x e ∈ p

def Closed :=
  (∃ r ∈ R, BotRow E r) ∧
  (∀ f ∈ U, ∀ g ∈ U, ∃ r ∈ R, EqRow A E f g r) ∧
  (∀ f ∈ U, ∀ g ∈ U, ∃ r ∈ R, MemRow A E f g r) ∧
  (∀ p ∈ R, ∀ q ∈ R, ∃ r ∈ R, ImpRow E p q r) ∧
  (∀ p ∈ R, ∃ r ∈ R, AllRow A E p r)

def Earlier (t p : ZFSet.{u}) := ∃ i ∈ H, i ∈ t ∧ pair i p ∈ Q

def Justified (t r : ZFSet.{u}) :=
  BotRow E r ∨
  (∃ f ∈ U, ∃ g ∈ U, EqRow A E f g r ∨ MemRow A E f g r) ∨
  (∃ p ∈ R, ∃ q ∈ R, Earlier H Q t p ∧ Earlier H Q t q ∧ ImpRow E p q r) ∨
  (∃ p ∈ R, Earlier H Q t p ∧ AllRow A E p r)

def Grounded :=
  (∀ r ∈ R, ∃ t ∈ H, pair t r ∈ Q) ∧
  (∀ r ∈ R, ∀ t ∈ H, pair t r ∈ Q → Justified A E U R H Q t r)

def Section (e r y : ZFSet.{u}) :=
  (∀ a ∈ y, a ∈ A) ∧ ∀ x ∈ A, x ∈ y ↔ pair x e ∈ r

def Sections (B : ZFSet.{u}) :=
  (∀ e ∈ E, ∀ r ∈ R, ∃ y ∈ B, Section A e r y) ∧
  (∀ y ∈ B, ∃ e ∈ E, ∃ r ∈ R, Section A e r y)

/-- One finite certificate that B consists of all definable subsets of A.
When A is empty the only such subset is empty as well. -/
def Table (X A B : ZFSet.{u}) :=
  ((∀ x ∈ A, x ≠ x) ∧ A ∈ B ∧ ∀ y ∈ B, y = A) ∨
  (∃ E ∈ X, ∃ U ∈ X, ∃ R ∈ X, ∃ H ∈ X, ∃ Q ∈ X,
    Selectors A E U ∧ Closed A E U R ∧ Grounded A E U R H Q ∧ Sections A E R B)

lemma defs_eq (A : ZFSet.{u}) :
    Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.defs A = Levels.Def A := by
  ext x
  rw [Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.mem_defs, Levels.mem_Def]
  rfl

/-- Identify the hierarchy of the original size argument with that in
the merged ZF construction. -/
theorem stages (a : Ordinal.{u}) :
    Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.L a = Levels.L a := by
  ext x
  rw [Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy.mem_L, Levels.mem_L]
  refine exists_congr fun b => and_congr_right fun h => ?_
  rw [stages b, Levels.mem_Def]
  rfl
termination_by a

namespace Selectors

variable {A E U : ZFSet.{u}} (s : Selectors A E U)

def push (x : A) (e : E) : E := ⟨pair x.val e.val, s.2.1 e.val e.property x.val x.property⟩

include s in
lemma exists_value (f : U) (e : E) :
    ∃ a : A, ∀ b : A, pair e.val b.val ∈ f.val ↔ b = a := by
  obtain ⟨x,hx,h⟩ := s.2.2.1 _ f.property _ e.property
  exact ⟨⟨x,hx⟩,fun b => (h _ b.property).trans ⟨fun k => Subtype.ext k,fun k => congrArg Subtype.val k⟩⟩

def read (f : U) (e : E) : A := (s.exists_value f e).choose

lemma value (f : U) (e : E) : pair e.val (s.read f e).val ∈ f.val :=
  ((s.exists_value f e).choose_spec _).mpr rfl

lemma spec (f : U) (e : E) (x : A) : pair e.val x.val ∈ f.val ↔ x = s.read f e :=
  (s.exists_value f e).choose_spec x

lemma top {f : U} (h : Head A E f.val) (x : A) (e : E) : s.read f (s.push x e) = x :=
  ((s.spec _ _ _).mp (h _ e.property _ x.property)).symm

lemma tail {f g : U} (h : Shift A E f.val g.val) (x : A) (e : E) :
    s.read g (s.push x e) = s.read f e :=
  ((s.spec _ _ _).mp ((h _ e.property _ x.property _ (s.read f e).property).mpr
    (s.value f e))).symm

lemma all_rule {p r : ZFSet.{u}} (h : AllRow A E p r) (e : E) :
    e.val ∈ r ↔ ∀ x : A, (s.push x e).val ∈ p :=
  (h _ e.property).trans ⟨fun h x => h _ x.property, fun h a ha => h ⟨a,ha⟩⟩

end Selectors

end
end Arche.Lessons.Astra.LogicSetsLMissingLogicDynamicsNature1.Shared

