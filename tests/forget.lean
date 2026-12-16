import Arche.Lessons.Category.Forget
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Arche.Forget
universe u

example : (forget GrpCat.{u}).Faithful := faithful
example : ¬ (forget GrpCat.{u}).Full := missing
example : (forget GrpCat.{u}).ReflectsIsomorphisms := conservative
example {G H : GrpCat.{u}} (f : G ⟶ H) (h : Function.Bijective f) :
    ∃ r : H ⟶ G, f ≫ r = 𝟙 G ∧ r ≫ f = 𝟙 H := ticket f h

#print axioms Arche.Forget.faithful
#print axioms Arche.Forget.missing
#print axioms Arche.Forget.conservative
#print axioms Arche.Forget.ticket

example (G H : GrpCat.{u}) : Type u := tables G H
example (a b : S.{u}) : Type u := point a ⟶ point b
example (G H : GrpCat.{u}) (f : G ⟶ H) (r : H → G)
    (l : ∀ a, r (f a) = a) (d : ∀ x, f (r x) = x) :
    ∃ g : H ⟶ G, (∀ x, g x = r x) ∧ f ≫ g = 𝟙 G ∧ g ≫ f = 𝟙 H :=
  liftBack f r l d
example : (∀ x : S.{u}, swap (swap x) = x) ∧ ¬ ∃ f : S.{u} ⟶ S.{u}, U.map f = swap :=
  ⟨switch.2.2.1, switch.2.2.2.2.2⟩
example : (diagram.{u}.map' 0 2 = reset) ∧
    (∀ x : S.{u}, U.map reset x = 1 ∧ U.map reset (U.map reset x) = 1) :=
  ⟨paths.2.2.1, paths.2.2.2⟩
example : E.{u} ≠ P ∧ IsEmpty (E.{u} ⟶ P) ∧
    (∀ f : P.{u} ⟶ E, f = send p) ∧ (∀ f : P.{u} ⟶ P, f = 𝟙 P) ∧
    (send (1 : S.{u}) ≠ 𝟙 E) ∧ (∀ f : E.{u} ⟶ E, f = 𝟙 E ∨ f = send 1) := routes
example (G H : GrpCat.{u}) (f : G ⟶ H) (a : G) (b : H) (j : G → G) (k : H → H)
    (h : Function.Bijective f) (s : f a = b) (t : ∀ x, f (j x) = k (f x)) :
    ∃ g : H ⟶ G, f ≫ g = 𝟙 G ∧ g ≫ f = 𝟙 H ∧ g b = a ∧ ∀ y, g (k y) = j (g y) :=
  clock f a b j k h s t

#print axioms Arche.Forget.switch
#print axioms Arche.Forget.laws
#print axioms Arche.Forget.liftBack
#print axioms Arche.Forget.paths
#print axioms Arche.Forget.post
#print axioms Arche.Forget.marked
#print axioms Arche.Forget.routes
#print axioms Arche.Forget.clock
#print axioms Arche.Forget.phase

example (a : S.{u}) : (probe X).map (U.map reset) (mark a) = mark 1 ∧
    send a ≫ send 1 = send a := ⟨(marked a).1, (marked a).2.2.1⟩
example (m : X ⟶ U.obj S.{u}) : m = mark 1 ∨ m = mark p := marks m
example : translates 1 p swap.{u} ∧ translates p 1 swap.{u} ∧
    (∀ x : S.{u}, swap (swap x) = x) ∧ ¬ ∃ f : S.{u} ⟶ S, translates 1 p (U.map f) := phase
example {G H : Type u} [Group G] [Group H] (f : G → H)
    (mul : ∀ a b, f (a * b) = f a * f b) : f 1 = 1 := idle f mul
example {X Y Z W : Type u} (m : X ⟶ Y) (k : Y ⟶ Z) (l : Z ⟶ W) :
    (probe X).map (𝟙 Y) m = m ∧ (probe X).map k m = m ≫ k ∧
    (probe X).map (k ≫ l) m = (probe X).map l ((probe X).map k m) :=
  ⟨(post m k l).1, (post m k l).2.1, (post m k l).2.2.1⟩

#print axioms Arche.Forget.idle
#print axioms Arche.Forget.marks
#print axioms Arche.Forget.choices
