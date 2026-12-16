import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Balance
open LinearMap (ker range)
open Submodule.Quotient (mk)

section
variable {R U V W : Type*} [Ring R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (a : U →ₗ[R] V) (b : V →ₗ[R] W)

example : b.comp a = 0 ↔ range a ≤ ker b := test a b

#print axioms Arche.Balance.test
variable (e : b.comp a = 0)

example (x : ker b) : x ∈ boundaries a b e ↔ (x : V) ∈ range a :=
  memBoundaries a b e x

example (x y : ker b) :
    (mk x : ker b ⧸ boundaries a b e) = mk y ↔ x.val - y.val ∈ range a :=
  sameClass a b e x y

example : (∀ c : ker b ⧸ boundaries a b e, c = 0) ↔ range a = ker b :=
  vanishing a b e

#print axioms Arche.Balance.vanishing
end

example (n x y : ℤ) : f n = (2*n, 2*n) ∧ g (x,y) = x-y ∧ h n = (2*n,n) :=
  ⟨rfl, rfl, rfl⟩

example (n x y : ℤ) :
    ((x,y) ∈ ker g ↔ x = y) ∧
    ((x,y) ∈ range f ↔ ∃ k : ℤ, (x,y) = (2*k,2*k)) ∧
    g ((x,y) + f n) = g (x,y) ∧ g.comp f = 0 ∧ range f < ker g ∧
    (1,1) ∈ ker g ∧ (1,1) ∉ range f := missed n x y

example (n : ℤ) : g (h n) = n ∧ (2,1) ∈ range h ∧ (2,1) ∉ ker g ∧
    g.comp h ≠ 0 ∧ ¬ range h ≤ ker g := changed n

#print axioms Arche.Balance.missed
#print axioms Arche.Balance.changed

example (t s : ℤ) :
    (recordOf t = recordOf s ↔ ∃ n : ℤ, t - s = 2*n) ∧
    (recordOf t = recordOf s ↔ (t : ZMod 2) = s) := labels t s

example :
    (∃ e : (ker g ⧸ boundaries f g still) ≃+ ZMod 2, (∀ t, e (recordOf t) = t) ∧
      (∀ t s, e (recordOf t + recordOf s) = (t : ZMod 2) + s)) ∧
    recordOf 1 ≠ 0 := parity

#print axioms Arche.Balance.parity

example (n x y : ℤ) : p n = (n,-n) ∧ q (x,y) = x+y := ⟨rfl, rfl⟩

example (x y : ℤ) :
    q.comp p = 0 ∧ ((x,y) ∈ ker q ↔ y = -x) ∧
    ((x,y) ∈ ker q → p x = (x,y)) ∧ range p = ker q ∧
    (∀ c : ker q ⧸ boundaries p q balanced, c = 0) := transfer x y

example (s t n : ℤ) : (s,s) + f n = (t,t) ↔ t - s = 2*n := turn s t n

example (t n : ℤ) : f n = (t,t) ↔ 2*n = t := fromHome t n

#print axioms Arche.Balance.transfer
#print axioms Arche.Balance.turn
#print axioms Arche.Balance.fromHome

example (n x y t s : ℤ) :
    ((x,y) ∈ ker g ↔ x = y) ∧ ((x,y) ∈ range f ↔ ∃ k : ℤ, (x,y) = (2*k,2*k)) ∧
    g ((x,y) + f n) = g (x,y) ∧ g.comp f = 0 ∧ range f < ker g ∧
    (1,1) ∈ ker g ∧ (1,1) ∉ range f ∧
    ((s,s) + f n = (t,t) ↔ t - s = 2*n) ∧
    (recordOf t = recordOf s ↔ ∃ k : ℤ, t - s = 2*k) ∧
    (recordOf t = recordOf s ↔ (t : ZMod 2) = s) ∧
    (∃ e : H ≃+ ZMod 2, (∀ a, e (recordOf a) = a) ∧
      (∀ a b, e (recordOf a + recordOf b) = (a : ZMod 2) + b)) ∧
    recordOf 1 ≠ 0 ∧ g (h n) = n ∧ (2,1) ∈ range h ∧ (2,1) ∉ ker g ∧
    g.comp h ≠ 0 ∧ ¬ range h ≤ ker g := counters n x y t s

example {R U V W : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a : U →ₗ[R] V) (b : V →ₗ[R] W) :
    b.comp (0 : U →ₗ[R] V) = 0 ∧ (0 : V →ₗ[R] W).comp a = 0 := tails a b

#print axioms Arche.Balance.tails
#print axioms Arche.Balance.counters
