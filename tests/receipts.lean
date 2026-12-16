import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Receipts

example (X A B : Record) :
    (X = noneHere ∨ X = signed ∨ X = both) ∧
    (X ≤ meet A B ↔ X ≤ A ∧ X ≤ B) ∧
    (join A B ≤ X ↔ A ≤ X ∧ B ≤ X) ∧
    (X ≤ implies A B ↔ meet X A ≤ B) :=
  ⟨listRecords X, meetTest X A B, joinTest X A B, greatest X A B⟩

example : implies noneHere noneHere = both ∧ implies noneHere signed = both ∧
    implies noneHere both = both ∧ implies signed noneHere = noneHere ∧
    implies signed signed = both ∧ implies signed both = both ∧
    implies both noneHere = noneHere ∧ implies both signed = signed ∧
    implies both both = both := table

example : (signed.valᶜ = {false}) ∧ ¬(false ∈ signed.valᶜ → true ∈ signed.valᶜ) ∧
    implies signed noneHere = noneHere ∧ meet signed (implies signed noneHere) = noneHere ∧
    join signed (implies signed noneHere) = signed ∧ signed < both ∧
    ¬∃ X, meet X signed = noneHere ∧ join signed X = both := failure

example (U : Set Bool) : U = ∅ ∨ U = {false} ∨ U = {true} ∨ U = Set.univ :=
  Arche.TwoMaps.fourSets U

#print axioms Arche.TwoMaps.fourSets
#print axioms listRecords
#print axioms meetTest
#print axioms joinTest
#print axioms greatest
#print axioms table
#print axioms Arche.Receipts.failure

open CategoryTheory
universe u

example (f : Arrow (Type u)) : ∃! _ : f ⟶ form, True := terminalForm f
example (f : Arrow (Type u)) (m : f ⟶ form) :
    Mono m ↔ Subsingleton f.left ∧ Subsingleton f.right := probes m

example (f : Arrow (Type u)) (m : f ⟶ form) [Mono m] :
    records (Subobject.mk m) = support f := rfl
example (U : Record) : records (realise.{u} U) = U := realise_support U
example (S T : Subobject form.{u}) : records S ≤ records T ↔ S ≤ T :=
  records.map_rel_iff
example : (∀ X : Subobject form.{u},
    X ≤ realise noneHere ↔ (∀ Y, Y ≤ X → Y ≤ realise signed → Y ≤ realise noneHere)) ∧
    (∀ X : Subobject form.{u}, realise signed ≤ X ∧ realise noneHere ≤ X ↔ realise signed ≤ X) ∧
    realise.{u} signed < realise both := excluded.{u}

example : (∀ X : Subobject form.{u},
    X ≤ realise noneHere ↔ (∀ Y, Y ≤ X → Y ≤ realise signed → Y ≤ realise noneHere)) ∧
    (∀ X : Subobject form.{u}, realise signed ≤ X ∧ realise noneHere ≤ X ↔ realise signed ≤ X) ∧
    realise.{u} signed < realise both := excludedDirect.{u}

#print axioms excludedDirect
#print axioms terminalForm
#print axioms probes
#print axioms records
#print axioms excluded

example {D : Type u} (A B X : Set D) :
    (X ⊆ Aᶜ ∪ B ↔ X ∩ A ⊆ B) ∧ A ∩ Aᶜ = ∅ ∧ A ∪ Aᶜ = Set.univ :=
  classicalCase A B X
noncomputable example (D : Type u) : Subobject D ≃o Set D := classicalOrder D

example {D S : Type u} (i : S ⟶ D) [Mono i] :
    classicalOrder D (Subobject.mk i) = Set.range i := imageOfMono i

#print axioms classicalCase
#print axioms classicalOrder
#print axioms imageOfMono

open Stage
example : Negative {s} {r} ∧ Negative {r} {s} ∧
    ({s} : Set Stage) ∪ {r} = {s, r} ∧ b ∉ (({s} : Set Stage) ∪ {r}) := fork

#print axioms fork

example (X A B : Record) :
    (X = noneHere ∨ X = signed ∨ X = both) ∧ (noneHere < signed ∧ signed < both) ∧
    (X ≤ meet A B ↔ X ≤ A ∧ X ≤ B) ∧
    (join A B ≤ X ↔ A ≤ X ∧ B ≤ X) := lattice X A B
example (X A B : Record) : X ≤ implies A B ↔ meet X A ≤ B := (implication X A B).1
example (X A B : Record) : ¬∃ C, meet C signed = noneHere ∧ join signed C = both :=
  (desk X A B).2.2.2.2.2.2.2.2
example : (∀ X : Subobject form.{u}, realise noneHere ≤ X ∧ X ≤ realise both) ∧
    realise.{u} noneHere < realise signed := extremes.{u}
example (X A B : Subobject form.{u}) :
    (X ≤ realise (meet (records A) (records B)) ↔ X ≤ A ∧ X ≤ B) ∧
    (realise (join (records A) (records B)) ≤ X ↔ A ≤ X ∧ B ≤ X) ∧
    (X ≤ realise (implies (records A) (records B)) ↔
      realise (meet (records X) (records A)) ≤ B) := transport X A B
example {D : Type u} (A X : Set D) :
    (X ⊆ Aᶜ ↔ X ∩ A ⊆ ∅) ∧ A ∩ Aᶜ = ∅ ∧ A ∪ Aᶜ = Set.univ := setNegative A X

#print axioms Arche.Receipts.lattice
#print axioms implication
#print axioms desk
#print axioms extremes
#print axioms Arche.Receipts.transport
#print axioms setNegative
