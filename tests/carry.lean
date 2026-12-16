import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Carry

example (a g : ZMod 2) : inclusion dial a = (2 * a.val : ZMod 4) ∧
    lamp pair (a,g) = g := ⟨rfl, rfl⟩
example (g : ZMod 4) : lamp dial g = (g.val : ZMod 2) := rfl
example (a : ZMod 2) : inclusion pair a = (a,0) := rfl

example : CentralChain dial ∧ CentralChain pair := chains
example : (∀ s, Normal dial s ↔ s = press 1 ∨ s = press 3) ∧
    (∀ s, Normal pair s ↔ s = press (0,1) ∨ s = press (1,1)) := switches
example : Table dial 1 1 ∧ Table dial 3 1 ∧
    Table pair (0,1) 0 ∧ Table pair (1,1) 0 := tables
example : ¬ Splits dial ∧ Splits pair := contrast
example : IsCentral dial ∧ ¬ Splits dial := obstruction
example : IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := noProduct
#print axioms chains
#print axioms switches
#print axioms tables
#print axioms contrast
#print axioms obstruction
#print axioms noProduct

example : Preserves (press ((0,1) : Lamps)) ∧ Preserves (press ((1,1) : Lamps)) := pairSums
example : ∃ e : Lamps ≃+ Lamps,
    (∀ a x, e (a,x) = inclusion pair a + press (0,1) x) ∧
    (∀ a, e (a,0) = inclusion pair a) ∧ (∀ g, lamp pair (e g) = g.2) := product
#print axioms pairSums
#print axioms product

example (a : ZMod 5) (g : ZMod 10) :
    inclusion wheel a = (2 * a.val : ZMod 10) ∧ lamp wheel g = (g.val : ZMod 2) := ⟨rfl,rfl⟩
example : IsCentral wheel ∧ Table wheel 3 3 ∧
    (∀ b, Table wheel (3 + inclusion wheel b) (3 + 2*b)) ∧
    (∀ b, Preserves (press (3 + inclusion wheel b)) ↔ b = 1) ∧
    3 + inclusion wheel 1 = 5 ∧ (5 : ZMod 10) + 5 = 0 ∧ Splits wheel := repair
#print axioms repair
#print axioms labels
#print axioms miss

open Multiplicative Arche.Sections

example {A E : Type*} [AddCommGroup A] [AddGroup E] {S : Ext A E}
    (central : IsCentral S) (s : S.Section) (hs : s 1 = 1) (b : A) :
    ∃ t : S.Section, t 1 = 1 ∧
      (∀ x, t (ofAdd x) = inc S (press b x) * s (ofAdd x)) ∧
      (∀ x y, factor t (ofAdd x) (ofAdd y) = factor s (ofAdd x) (ofAdd y) +
        (press b x + press b y - press b (x+y))) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1) + (b+b) :=
  adjust central s hs b
#print axioms adjust
#print axioms readTable
#print axioms returnToDials

example : (CentralChain dial ∧ CentralChain Arche.Carry.pair) ∧ AllTables ∧
    (¬ Splits dial ∧ Splits Arche.Carry.pair ∧ ∀ s, Normal Arche.Carry.pair s → Preserves s) ∧
    ProductVerdicts := switchAnswer
example : let f := fun b : ZMod 5 => 3 + 2*b
    [f 0, f 1, f 2, f 3, f 4] = [3,0,2,4,1] ∧ (∀ b, f b = 0 ↔ b = 1) := labels
example : asSection initial.1 1 = 1 ∧
    factor (asSection initial.1) (ofAdd 1) (ofAdd 1) ≠ 0 ∧ Splits wheel := miss
#print axioms switchAnswer
#print axioms Arche.Sections.expand

example {A E : Type*} [AddCommGroup A] [AddGroup E] {S : Ext A E} {u : E} {a : A}
    (h : Table S u a) (x y : Bit) :
    factor (asSection h.1) (ofAdd x) (ofAdd y) = if x = 1 ∧ y = 1 then a else 0 :=
  readTable h x y

example :
    (∀ s : dial.Section, s 1 = 1 → ∀ b, ∃ t : dial.Section,
      t 1 = 1 ∧ t (ofAdd 1) = inc dial b * s (ofAdd 1) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1)) ∧
    (∀ s : Arche.Carry.pair.Section, s 1 = 1 → ∀ b, ∃ t : Arche.Carry.pair.Section,
      t 1 = 1 ∧ t (ofAdd 1) = inc Arche.Carry.pair b * s (ofAdd 1) ∧
      factor t (ofAdd 1) (ofAdd 1) = factor s (ofAdd 1) (ofAdd 1)) ∧
    ∃ t : wheel.Section, t 1 = 1 ∧ t (ofAdd 1) = ofAdd 5 ∧
      factor t (ofAdd 1) (ofAdd 1) = (3 : ZMod 5) + 2 ∧
      factor t (ofAdd 1) (ofAdd 1) = 0 := returnToDials
