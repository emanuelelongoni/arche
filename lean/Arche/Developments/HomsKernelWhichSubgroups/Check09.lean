import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check09

open Equiv
abbrev S := Perm (Fin 3)
abbrev Z := ZMod 6
abbrev a : S := swap 0 1
abbrev b : S := swap 0 2
abbrev c : S := swap 1 2

def parity (x : Z) := x.val % 2
def pairs (x : Z) := x.val / 2
def cosets (x : S) : ℕ :=
  if x = 1 ∨ x = a then 0 else if x = b ∨ x = a*c then 1 else 2
def evenBlock (x : S) := decide (x = 1 ∨ x = a*c ∨ x = c*a)
def isolated (x : Z) := decide (x = 0)

def admits {G X : Type*} (m : G → G → G) (f : G → X) :=
  ∃ op : X → X → X, ∀ x y, f (m x y) = op (f x) (f y)

/-- Any naming of the same blocks gives the same test. -/
lemma test {G X Y : Type*} (m : G → G → G) (label : G → Y)
    (f : G → X) (onto : Function.Surjective f)
    (blocks : ∀ x y, f x = f y ↔ label x = label y) :
    admits m f ↔ ∀ x y z w, label x = label y → label z = label w →
      label (m x z) = label (m y w) := by
  constructor
  · rintro ⟨op,h⟩ x y z w u v
    exact (blocks _ _).mp (by rw [h, h, (blocks _ _).mpr u, (blocks _ _).mpr v])
  · intro h
    choose r hr using onto
    exact ⟨fun x y => f (m (r x) (r y)), fun x y =>
      (blocks _ _).mpr (h _ _ _ _ ((blocks _ _).mp (hr _).symm)
        ((blocks _ _).mp (hr _).symm))⟩

def answer {G Y : Type*} (X : Type*) (m : G → G → G) (label : G → Y) (p : Prop) :=
  ∀ f : G → X, Function.Surjective f → (∀ x y, f x = f y ↔ label x = label y) →
    (admits m f ↔ p)

set_option maxHeartbeats 1500000 in
theorem certificate (X : Type*) :
    answer X (· + ·) parity True ∧ answer X (· + ·) pairs False ∧
    answer X (· * ·) cosets False ∧ answer X (· * ·) evenBlock True ∧
    answer X (· + ·) isolated False ∧
    (∀ x : S, (cosets x = 2 ↔ x = c ∨ x = c*a) ∧
      (evenBlock x = false ↔ x = a ∨ x = b ∨ x = c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro f hf h
    rw [test _ parity f hf h, iff_true]
    decide +kernel
  · intro f hf h
    rw [test _ pairs f hf h, iff_false]
    intro bad
    exact (by decide : pairs (0+0) ≠ pairs (1+1)) (bad 0 1 0 1 rfl rfl)
  · intro f hf h
    rw [test _ cosets f hf h, iff_false]
    intro bad
    exact (by decide : cosets (1*b) ≠ cosets (a*b)) (bad 1 a b b (by decide) rfl)
  · intro f hf h
    rw [test _ evenBlock f hf h, iff_true]
    have sign : ∀ x y : S, evenBlock x = evenBlock y ↔ Perm.sign x = Perm.sign y := by
      decide +kernel
    intro x y z w u v
    apply (sign _ _).mpr
    rw [map_mul, map_mul, (sign _ _).mp u, (sign _ _).mp v]
  · intro f hf h
    rw [test _ isolated f hf h, iff_false]
    intro bad
    exact (by decide : isolated (1+5) ≠ isolated (2+5)) (bad 1 2 5 5 (by decide) rfl)

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check09
