import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.WordCounts Multiplicative

variable (b : Bool) {H : Type*} [Group H]

example (f : FreeGroup Bool →* H) :
    (f r = 1 ∧ f (extra b) = 1) ↔
      ∃! g : G b →* H, g.comp (PresentedGroup.mk (rels b)) = f :=
  (descent b f).2

example : extra true ∈ Subgroup.normalClosure (rels true) ∧
    extra true ∉ Subgroup.normalClosure (rels false) :=
  lostOrder.2

example : counts r = ofAdd (2, 2) ∧ counts (extra b) = ofAdd (4, 4) :=
  rows b

example : Function.Surjective (q b) ∧
    q b (PresentedGroup.of false) = ofAdd (1, -1) ∧
    q b (PresentedGroup.of true) = ofAdd (0, 1) :=
  coordinates b

example {A : Type*} [CommGroup A] (f : G b →* A) :
    ∃! k : Output →* A, k.comp (q b) = f := universal b f

noncomputable example : Group.Abelianization (G b) ≃* Multiplicative (ZMod 2 × ℤ) := identify b

example (f : FreeGroup Bool →* H) :
    f r = 1 ∧ f (extra b) = 1 ↔ Subgroup.normalClosure (rels b) ≤ f.ker :=
  (descent b f).1

example {A : Type*} [CommGroup A] (f : FreeGroup Bool →* A) :
    (evaluate (f x) (f y)).comp counts = f ∧ f c = 1 ∧
    ((∃! g : G b →* A, g.comp (PresentedGroup.mk (rels b)) = f) ↔
      (f x * f y) ^ 2 = 1) :=
  ⟨viaCounts f, additiveTest b f⟩

example (i j : ℤ) :
    (∃ w ∈ Subgroup.normalClosure (rels b), counts w = ofAdd (i,j)) ↔
    ∃ k : ℤ, i = 2*k ∧ j = 2*k :=
  image b i j

example (i j : ℤ) :
    i • ((1, 1) : ℤ × ℤ) + (j-i) • ((0, 1) : ℤ × ℤ) = (i,j) ∧
    (∀ m n : ℤ, m • ((1, 1) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ) = (i,j) →
      m = i ∧ n = j-i) :=
  (basis i j).2

example :
    P * matrix = !![2, 2; 0, 0] ∧ P * matrix * Q = !![2, 0; 0, 0] ∧
    P * !![1, 0; 2, 1] = 1 ∧ !![1, 0; 2, 1] * P = 1 ∧
    Q * !![1, 1; 0, 1] = 1 ∧ !![1, 1; 0, 1] * Q = 1 :=
  reduction

example (w : G b) :
    identify b (Group.Abelianization.of w) = q b w :=
  compareQuotient b w

example :
    extra true ∈ Subgroup.normalClosure (rels true) ∧
    extra true ∉ Subgroup.normalClosure (rels false) ∧
    counts (extra true) = counts (extra false) ∧
    ∃ e : Group.Abelianization (G b) ≃* Output, ∀ w, e (Group.Abelianization.of w) = q b w :=
  answer b

example :
    (∃! g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting 2) ∧
    (¬ ∃ g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting 3) ∧
    (1+2 : ZMod 6) ≠ 0 ∧ (1+3)+(1+3 : ZMod 6) = 2 ∧
    q b (PresentedGroup.mk (rels b) message) = ofAdd (1,4) ∧
    setting 2 message = ofAdd 5 :=
  clock b

example : probe x = a ∧ probe y = d ∧ a ^ 2 = 1 ∧ d ^ 2 = 1 ∧
    d⁻¹ 0 = 0 ∧ a⁻¹ 0 = 1 ∧ d 1 = 2 ∧ a 2 = 2 ∧
    probe r = 1 ∧ probe (extra false) = 1 ∧ probe (extra true) 0 = 2 :=
  swaps

example :
    matrix 0 0 = (counts r).toAdd.1 ∧ matrix 0 1 = (counts r).toAdd.2 ∧
    matrix 1 0 = (counts (extra b)).toAdd.1 ∧ matrix 1 1 = (counts (extra b)).toAdd.2 :=
  sameMatrix b

example :
    (1+2)+(1+2 : ZMod 6) = 0 ∧ (1+2 : ZMod 6) ≠ 0 := half

example :
    counts c = counts 1 ∧ probe c 0 = 2 ∧ probe 1 0 = 0 := messages

example :
    Function.Surjective (q b) ∧
    q b (PresentedGroup.of false) = ofAdd (1, -1) ∧
    q b (PresentedGroup.of true) = ofAdd (0, 1) ∧
    ∀ w, q b (PresentedGroup.mk (rels b) w) = encode (counts w) :=
  counter b

example :
    ∃ e : Group.Abelianization (G b) ≃* Output, ∀ w, e (Group.Abelianization.of w) = q b w :=
  quotient b

#print axioms Arche.WordCounts.tryPair
#print axioms Arche.WordCounts.descent
#print axioms Arche.WordCounts.lostOrder
#print axioms Arche.WordCounts.viaCounts
#print axioms Arche.WordCounts.invisible
#print axioms Arche.WordCounts.additiveTest
#print axioms Arche.WordCounts.sameMatrix
#print axioms Arche.WordCounts.reduction
#print axioms Arche.WordCounts.basis
#print axioms Arche.WordCounts.image
#print axioms Arche.WordCounts.counter
#print axioms Arche.WordCounts.universal
#print axioms Arche.WordCounts.quotient
#print axioms Arche.WordCounts.answer
#print axioms Arche.WordCounts.clock
#print axioms Arche.WordCounts.half
#print axioms Arche.WordCounts.messages
