import Arche.Lessons.Actions.Pointed
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Pointed MulAction

variable (G : Type*) [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

-- Check the actual quotient map at every representative and on both marked points.
example (x : X) :
    ∃ e : (G ⧸ stabilizer G x) ≃ ↥(orbit G x),
      (∀ g : G, (e (QuotientGroup.mk g)).val = g • x) ∧
      (e (QuotientGroup.mk 1)).val = x ∧
      (∀ (k : G) c, e (k • c) = k • e c) :=
  pointedOrbit G x

#print axioms pointedOrbit

-- The target need not be transitive or even inhabited.
example (x : X) (allX : ∀ u, ∃ g : G, g • x = u) :
    Function.Bijective
      (fun f : {f : X → Y // ∀ (k : G) u, f (k • u) = k • f u} =>
        (⟨f.val x, evalFixes G x f⟩ : {y : Y // stabilizer G x ≤ stabilizer G y})) :=
  classify G x allX

example (x : X) (y : Y) (allX : ∀ u, ∃ g : G, g • x = u) (allY : ∀ v, ∃ g : G, g • y = v) :
    (∃ f : X → Y, (∀ (k : G) u, f (k • u) = k • f u) ∧ f x = y ∧ Function.Bijective f) ↔
      stabilizer G x = stabilizer G y :=
  withMarks G x y allX allY

example (x : X) (y : Y) (allX : ∀ u, ∃ g : G, g • x = u) (allY : ∀ v, ∃ g : G, g • y = v) :
    (∃ f : X → Y, (∀ (k : G) u, f (k • u) = k • f u) ∧ Function.Bijective f) ↔
      ∃ a : G, ∀ h : G, h • x = x ↔ (a⁻¹ * h * a) • y = y :=
  eraseMarks G x y allX allY

example (L : Subgroup G) :
    (∀ c : G ⧸ L, ∃ g : G, g • (QuotientGroup.mk 1 : G ⧸ L) = c) ∧
      stabilizer G (QuotientGroup.mk 1 : G ⧸ L) = L :=
  realise L

#print axioms commands
#print axioms classify
#print axioms withMarks
#print axioms eraseMarks
#print axioms realise

-- The two orbits are sets in one ambient action. The asserted bijection acts on the orbits.
example :
    Disjoint (orbit S (lamp false 0)) (orbit S (lamp true 0)) ∧
    stabilizer S (lamp false 0) = stabilizer S (lamp true 0) ∧
    (∃ e : Row false ≃ Row true, (∀ i, e (light false i) = light true i) ∧
      (∀ (g : S) u, e (g • u) = g • e u)) :=
  rows

example :
    ¬ ∃ f : Row false → Row true,
      (∀ (g : S) u, f (g • u) = g • f u) ∧ f (light false 0) = light true 1 :=
  obstruction

#print axioms rows
#print axioms obstruction

example (i : Fin 3) : ∃ e : (S ⧸ stabilizer S i) ≃ Fin 3,
    (∀ g : S, e (QuotientGroup.mk g) = g i) ∧ (∀ (k : S) c, e (k • c) = k (e c)) :=
  labels i

example :
    (∃ e : (S ⧸ H) ≃ (S ⧸ K), (∀ (k : S) c, e (k • c) = k • e c) ∧
      (∀ g : S, e (QuotientGroup.mk g) = QuotientGroup.mk (g * swap12)) ∧
      (∀ f : Maps S (S ⧸ H) (S ⧸ K), f.val = e)) ∧
    (¬ ∃ f : Maps S (S ⧸ H) (S ⧸ K),
      f.val (QuotientGroup.mk 1) = QuotientGroup.mk 1) ∧
    H ≠ K ∧ (∀ h : S, h ∈ H ↔ swap12⁻¹ * h * swap12 ∈ K) :=
  threeCosets

example (f : Maps S (Row false) (Row true)) : f.val (light false 0) = light true 0 :=
  onlyPartner f

#print axioms labels
#print axioms threeCosets
#print axioms onlyPartner
