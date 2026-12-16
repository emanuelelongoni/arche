import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Factors

example : (⊥ < R ∧ R < ⊤) ∧ (⊥ < C ∧ C < ⊤) ∧ R ≠ C := strict
example (x : ZMod 2 × ZMod 3) : x ∈ R ↔ x.1 = 0 := Iff.rfl
example (x : ZMod 2 × ZMod 3) : x ∈ C ↔ x.2 = 0 := Iff.rfl
example (x : G) : readRow (QuotientAddGroup.mk x) = x.1 := rfl
example (x : R) : alongRow (QuotientAddGroup.mk x) = x.val.2 := rfl
example (x : G) : readCol (QuotientAddGroup.mk x) = x.2 := rfl
example (x : C) : alongCol (QuotientAddGroup.mk x) = x.val.1 := rfl
example : IsSimpleAddGroup (G ⧸ R) ∧ IsSimpleAddGroup (R ⧸ (⊥ : AddSubgroup R)) ∧
    IsSimpleAddGroup (G ⧸ C) ∧ IsSimpleAddGroup (C ⧸ (⊥ : AddSubgroup C)) ∧
    Nonempty ((G ⧸ R) ≃+ (C ⧸ (⊥ : AddSubgroup C))) ∧
    Nonempty ((R ⧸ (⊥ : AddSubgroup R)) ≃+ (G ⧸ C)) := cross
#print axioms strict
#print axioms cross

example : R.Normal ∧ C.Normal ∧
    List.Sublist [⊤, ⊥] [⊤, R, ⊥] ∧ List.Sublist [⊤, ⊥] [⊤, C, ⊥] ∧
    AbelianSteps R ∧ AbelianSteps C ∧ AddGroup.IsSolvable G := board

example : List.Sublist [⊤, R, ⊥] [⊤, R, R, ⊥] ∧
    (∀ x : R, (QuotientAddGroup.mk x : R ⧸ (⊤ : AddSubgroup R)) = 0) ∧
    ¬ IsSimpleAddGroup (R ⧸ (⊤ : AddSubgroup R)) ∧
    (∀ x y : R ⧸ (⊤ : AddSubgroup R), x + y = y + x) ∧
    AbelianSteps R ∧ AddGroup.IsSolvable G := repeatRow
#print axioms board
#print axioms repeatRow

example : let P := Equiv.Perm (Fin 3)
    let K := MulAction.stabilizer P (0 : Fin 3)
    let a : P := Equiv.swap 1 2
    let b : P := Equiv.swap 0 1
    ⊥ < K ∧ K < ⊤ ∧ (b⁻¹ * a * b) 0 = 2 ∧ ¬ K.Normal ∧
      (QuotientGroup.mk (1 : P) : P ⧸ K) = QuotientGroup.mk a ∧
      (QuotientGroup.mk (a*b) : P ⧸ K) ≠ QuotientGroup.mk b := obstruction
#print axioms obstruction

example (A : Type*) [AddCommGroup A] : IsSimpleAddGroup A ↔ IsSimpleModule ℤ A :=
  scalarTest A

example {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    ∃ f : A ≃ₗ[ℤ] B, ∀ x, f x = e x := keepMap e

example : IsSimpleModule ℤ (G ⧸ R) ∧ IsSimpleModule ℤ (lower R) ∧
    IsSimpleModule ℤ (G ⧸ C) ∧ IsSimpleModule ℤ (lower C) ∧
    Nonempty ((G ⧸ R) ≃ₗ[ℤ] lower C) ∧ Nonempty (lower R ≃ₗ[ℤ] (G ⧸ C)) := transfer
#print axioms scalarTest
#print axioms keepMap
#print axioms transfer

example : (∀ x : G, x = (0,0) ∨ x = (0,1) ∨ x = (0,2) ∨
    x = (1,0) ∨ x = (1,1) ∨ x = (1,2)) ∧
    (∀ x y : G, x+y = (x.1+y.1, x.2+y.2)) ∧
    (∀ x : G, x ∈ R ↔ x.1 = 0) ∧ (∀ x : G, x ∈ C ↔ x.2 = 0) := picture
#print axioms picture
#print axioms maps

example : ((⊥ < R ∧ R < ⊤) ∧ (⊥ < C ∧ C < ⊤) ∧ R ≠ C) ∧
    (∀ x : G, readRow (QuotientAddGroup.mk x) = x.1) ∧
    (∀ x : R, alongRow (QuotientAddGroup.mk x) = x.val.2) ∧
    (∀ x : G, readCol (QuotientAddGroup.mk x) = x.2) ∧
    (∀ x : C, alongCol (QuotientAddGroup.mk x) = x.val.1) := maps

example (H : AddSubgroup G) : AbelianSteps H ↔
    (∀ x y : G ⧸ H, x+y = y+x) ∧
    (∀ x y : H ⧸ (⊥ : AddSubgroup H), x+y = y+x) := Iff.rfl
example : AddGroup.IsSolvable G := bySteps C board.2.2.2.2.2.1
#print axioms bySteps
