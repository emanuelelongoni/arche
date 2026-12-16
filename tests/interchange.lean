import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

namespace Arche.Interchange

example {A : Type*} (H V : A → A → A) (e : A)
    (hu : ∀ a, H e a = a ∧ H a e = a)
    (vu : ∀ a, V e a = a ∧ V a e = a)
    (grid : ∀ a b c d, H (V a c) (V b d) = V (H a b) (H c d)) :
    H = V ∧ (∀ x y, H x y = H y x) ∧ (∀ x y, V x y = V y x) :=
  diagonals H V e hu vu grid

#print axioms diagonals

example :
    (∀ a, across 1 a = a ∧ across a 1 = a ∧ down 1 a = a ∧ down a 1 = a) ∧
    across p q 0 = 1 ∧ down p q 0 = 2 ∧
    across p q ≠ down p q ∧ across p q ≠ across q p ∧ down p q ≠ down q p ∧
    across (down p 1) (down 1 q) ≠ down (across p 1) (across 1 q) := switches

#print axioms switches

open unitInterval

section
variable {Y : Type*} [TopologicalSpace Y] {o : Y}

example (f : Square o) (s t : I) : turn f s t = f t s := rfl
example (f : Square o) : turn (turn f) = f := turn_twice f

example {f f' g g' : Square o} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (f.trans g).Homotopic (f'.trans g') ∧
    (vertical f g).Homotopic (vertical f' g') := descend hf hg

example (a b c d : Square o) :
    (vertical a c).trans (vertical b d) = vertical (a.trans b) (c.trans d) :=
  quadrants a b c d

example (x : Classes o) :
    (H blank x = x ∧ H x blank = x) ∧ (V blank x = x ∧ V x blank = x) :=
  units x

example (x y : Classes o) :
    H x y = V x y ∧ H x y = H y x ∧ V x y = V y x := squares x y

example (x y : FundamentalGroup (Path o o) (Path.refl o)) : x * y = y * x :=
  doubleLoops x y

#print axioms turnFamily
#print axioms descend
#print axioms units
#print axioms quadrants
#print axioms squares
#print axioms doubleLoops

end

example (m : ℕ) (X : Based) (p q : Higher m X) : p * q = q * p := higher m X p q

example (m : ℕ) (X : Based) (F : SphereClasses (m + 2) X ≃ Higher m X)
    (x y : SphereClasses (m + 2) X) :
    F.symm (F x * F y) = F.symm (F y * F x) := sphere m X F x y

#print axioms higher
#print axioms sphere

end Arche.Interchange
