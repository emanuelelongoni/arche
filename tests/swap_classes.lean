import Arche
import Arche.Lessons.Actions.SwapClasses
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.SwapClasses Subgroup

example : Nat.card (Equiv.Perm (Fin 3)) = 6 := six
example (g : S) :
    (g * t * g⁻¹) (g 0) = g 1 ∧ (g * t * g⁻¹) (g 1) = g 0 ∧
    (g * t * g⁻¹) (g 2) = g 2 := rename g
example (g : S) :
    (g * t * g⁻¹ = t ↔ g = 1 ∨ g = t) ∧
    (g * t * g⁻¹ = u ↔ g = v ∨ g = r⁻¹) ∧
    (g * t * g⁻¹ = v ↔ g = u ∨ g = r) := piles g

example (g : S) :
    (g 2 = 2 ↔ g = 1 ∨ g = t) ∧ (g 2 = 1 ↔ g = v ∨ g = r⁻¹) ∧
    (g 2 = 0 ↔ g = u ∨ g = r) := seat g

#print axioms six
#print axioms rename
#print axioms piles

example : (centralizer ({t} : Set S) : Set S) = {1, t} ∧
    (centralizer ({t} : Set S)).index = 3 ∧
    Nat.card (Set.range fun g : S => g * t * g⁻¹) = 3 := byAction

example : (centralizer ({t} : Set S) : Set S) = {1, t} ∧
    (centralizer ({t} : Set S)).index = 3 ∧
    Nat.card (Set.range fun g : S => g * t * g⁻¹) = 3 := byCosets

example {G : Type*} [Group G] (a : G) :
    (Arche.Lessons.Cosets.ClassSize.classSizeByOrbitStabiliser a).equivalence =
    (Arche.Lessons.Cosets.ClassSize.classSizeByCosetBijection a).equivalence :=
  sameRule a

#print axioms byAction
#print axioms byCosets
#print axioms sameRule

example {G : Type*} [Group G] (K : Subgroup G) (a : G) :
    {g : G | g ∈ K ∧ g * a * g⁻¹ = a} = (K : Set G) ∩ centralizer ({a} : Set G) :=
  filter K a

example : (H : Set S) = {1, v} ∧ t ∉ H ∧
    {g : S | g ∈ H ∧ g * t * g⁻¹ = t} = {1} ∧
    {x : S | ∃ g ∈ H, g * t * g⁻¹ = x} = {t, u} ∧
    v ∈ cl t ∧ v ∉ {x : S | ∃ g ∈ H, g * t * g⁻¹ = x} := restricted

#print axioms restricted
#print axioms partners
#print axioms filter

example : cl (1 : S) = {1} ∧ cl r = {r, r⁻¹} ∧ cl t = {t, u, v} ∧
    (center S : Set S) = {1} ∧ (C r).index = 2 ∧ (C t).index = 3 ∧
    Nat.card S = Nat.card (center S) + (C r).index + (C t).index :=
  equation

example (a : S) : cl a = cl (1 : S) ∨ cl a = cl r ∨ cl a = cl t :=
  allClasses a

#print axioms allClasses
#print axioms equation

example : (fun c : S => v * c) '' (C t : Set S) = {v, r⁻¹} ∧
    (fun c : S => u * c) '' (C t : Set S) = {u, r} ∧
    (fun c : S => (1 : S) * c) '' (C t : Set S) = {1, t} :=
  blocks

example : r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 0 ∧ r⁻¹ 0 = 2 ∧ r⁻¹ 1 = 0 ∧ r⁻¹ 2 = 1 :=
  directions

example (g : S) : (g * r * g⁻¹ = r ↔ g = 1 ∨ g = r ∨ g = r⁻¹) ∧
    (g * r * g⁻¹ = r⁻¹ ↔ g = t ∨ g = u ∨ g = v) := roundTrips g

#print axioms blocks
#print axioms roundTrips
#print axioms directions
