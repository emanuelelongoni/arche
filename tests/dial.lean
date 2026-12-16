import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Gear unitInterval

example : IsCoveringMap (fun x : AddCircle (1 : ℝ) => (3 : ℤ) • x) := covering

example (r : ℝ) : Function.Bijective (fun i : Fin 3 => pin r (i.val : ℤ)) :=
  three r

example (r : ℝ) (i j : ℤ) : pin r i = pin r j ↔ 3 ∣ i - j := labels r i j

#print axioms Arche.Gear.covering
#print axioms Arche.Gear.three

example (n k : ℤ) :
    (p ∘ lift k n = ⇑(film n)) ∧ lift k n 0 = (pin 0 k).val ∧
    lift k n 1 = (pin 0 (k + n)).val ∧
    ∀ f : C(I, Wheel), p ∘ f = ⇑(film n) → f 0 = (pin 0 k).val → f = lift k n :=
  follow k n

example (x : Fibre 0) (u v : Path ((0 : ℝ) : Wheel) ((0 : ℝ) : Wheel)) (h : u.Homotopic v) :
    covering.liftPath u x.val (u.source.trans x.property.symm) 1 =
    covering.liftPath v x.val (v.source.trans x.property.symm) 1 :=
  fixedEnds x u v h

example (g : FundamentalGroup Wheel ((0 : ℝ) : Wheel)) (k : ℤ) :
    covering.monodromy g.asHom (pin 0 k) = pin 0 (k + AddCircle.windingNumber g) :=
  byWinding g k

#print axioms Arche.Gear.follow
#print axioms Arche.Gear.fixedEnds
#print axioms Arche.Gear.byWinding
#print axioms Arche.Gear.twoStarts
#print axioms Arche.Gear.cycle

example (x : Tooth) (m n : ℤ) :
    move 0 x = x ∧ move (m + n) x = move m (move n x) ∧ move (-n) (move n x) = x :=
  commands x m n

example (x y : Tooth) : ∃ n : ℤ, move n x = y := travel x y

example (x : Tooth) (n : ℤ) : move n x = x ↔ 3 ∣ n := stabiliser x n

example (i j n : ℤ) : move n (pin 0 i) = pin 0 j ↔ 3 ∣ (n - (j - i)) :=
  logbook i j n

#print axioms Arche.Gear.commands
#print axioms Arche.Gear.travel
#print axioms Arche.Gear.stabiliser
#print axioms Arche.Gear.logbook
#print axioms Arche.Gear.blur

example (j : ℤ) : Function.Bijective (matchTooth j) ∧
    matchTooth j 0 = pin 0 j ∧
    ∀ (k n : ℤ), matchTooth j (coset k + coset n) = move n (matchTooth j (coset k)) :=
  marked j

example (x : Tooth) (n : ℤ) : (move (-n) x = x ↔ 3 ∣ n) ∧ move 3 x = x :=
  reversed x n

example (j : ℤ) : IsCoveringMap (p ∘ draw j) ∧
    (∀ s : ℝ, p (draw j s) = (s : Wheel)) ∧
    ∀ k : ℤ, draw j (k : ℝ) = (matchTooth j (coset k)).val :=
  rebuild j

#print axioms Arche.Gear.marked
#print axioms Arche.Gear.reversed
#print axioms Arche.Gear.orientation
#print axioms Arche.Gear.rebuild
#print axioms Arche.Gear.strip

example (j k : ℤ) (t : I) :
    draw j ((k : ℝ) + (t : ℝ) : ℝ) = lift (j + k) 1 t ∧
    p (draw j ((k : ℝ) + (t : ℝ) : ℝ)) = (↑(t : ℝ) : Wheel) :=
  (strip j k).1 t

example :
    p ∘ lift 0 1 = ⇑(film 1) ∧ p ∘ lift 1 1 = ⇑(film 1) ∧
    lift 0 1 0 ≠ lift 1 1 0 ∧ lift 0 1 1 ≠ lift 1 1 1 :=
  twoStarts

#print axioms Arche.Gear.shift
#print axioms Arche.Gear.lapAnswer
#print axioms Arche.Gear.repairAnswer

example : Fibres ∧ Laps ∧ Monodromy ∧ Returns :=
  ⟨fibres, laps, monodromy, returns⟩

example (j : ℤ) : Matching j ∧ GeneratorTest ∧ Reconstruction j :=
  ⟨matching j, generatorTest, reconstruction j⟩

#print axioms Arche.Gear.fibres
#print axioms Arche.Gear.laps
#print axioms Arche.Gear.monodromy
#print axioms Arche.Gear.returns
#print axioms Arche.Gear.matching
#print axioms Arche.Gear.generatorTest
#print axioms Arche.Gear.reconstruction

#print axioms Arche.Gear.liftingTheorem
#print axioms Arche.Gear.unitWinding
#print axioms Arche.Gear.rescale
