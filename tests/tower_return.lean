import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.FiniteTowers Arche.Frobenius Arche.TowerReturn
open IntermediateField

example {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → Q) (g : Q → P)
    (test : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) (y : Q) :
    f (g (f x)) = f x ∧ g (f (g y)) = g y := triples f g test x y

example {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {I : Type} {s : Degrees I} (T : Tower s F E) (H : Subgroup Gal(E/F)) :
    ((fixedField H).fixingSubgroup : Set Gal(E/F)) = closure (H : Set Gal(E/F)) :=
  identify T H

variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

example (b : Binary) : ∃ τ : Gal(Ω/F), forgetOdd ((full F Ω).record τ) = b :=
  liftExists F Ω b

example (τ : Gal(Ω/F)) (b : Binary) (hb : ∀ n : ℕ, 3 * b.val n = 1)
    (ht : forgetOdd ((full F Ω).record τ) = b) :
    (∀ x ∈ U F Ω, (τ ^ 3) x = phi F Ω x) ∧
    (¬ ∀ x ∈ K F Ω 3, (τ ^ 3) x = phi F Ω x) ∧
    ¬ K F Ω 3 ≤ U F Ω := cubic F Ω τ b hb ht

example : (∀ σ τ : Gal(Ω/F), σ = τ ↔ ∀ n : ℕ, 0 < n →
    ∀ x ∈ K F Ω n.factorial, σ x = τ x) ∧
    powerResult F Ω ∧ powerResult F (U F Ω) := compareTowers F Ω

example : (∀ x : Ω, x ∈ V F Ω ↔ ∃ n : ℕ, x ∈ K F Ω (3 * 2 ^ n)) :=
  memV F Ω

example (τ : Gal(Ω/F)) (b : Binary) (hb : ∀ n : ℕ, 3 * b.val n = 1)
    (ht : forgetOdd ((full F Ω).record τ) = b) :
    K F Ω 3 ≤ V F Ω ∧ (∀ x ∈ V F Ω, (τ ^ 9) x = (phi F Ω ^ 3) x) ∧
    (¬ ∀ x ∈ K F Ω 9, (τ ^ 9) x = (phi F Ω ^ 3) x) ∧ ¬ K F Ω 9 ≤ V F Ω ∧
    (phi F Ω ^ 3)⁻¹ * τ ^ 9 ∈ (V F Ω).fixingSubgroup ∧
    (phi F Ω ^ 3)⁻¹ * τ ^ 9 ≠ 1 ∧ phi F Ω ∉ (V F Ω).fixingSubgroup ∧
    IsClosed ((V F Ω).fixingSubgroup : Set Gal(Ω/F)) :=
  mixed F Ω τ b hb ht

example : (∃ τ : Gal(Ω/F), forgetOdd ((full F Ω).record τ) = third) ∧
    ∀ n : ℕ, 3 * third.val n = 1 := ⟨liftExists F Ω third, third_eq⟩

example : fixedField (Subgroup.zpowers (phi F Ω)) = ⊥ ∧
    ¬ IsClosed (Subgroup.zpowers (phi F Ω) : Set Gal(Ω/F)) :=
  ⟨(compareTowers F Ω).2.1.1, (compareTowers F Ω).2.1.2.2.2.2⟩

example : fixedField (Subgroup.zpowers (phi F (U F Ω))) = ⊥ ∧
    ¬ IsClosed (Subgroup.zpowers (phi F (U F Ω)) : Set Gal((U F Ω)/F)) :=
  ⟨(compareTowers F Ω).2.2.1, (compareTowers F Ω).2.2.2.2.2.2⟩

example {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {I : Type} {s : Degrees I} (T : Tower s F E) (H : Subgroup Gal(E/F)) :
    fixedField (fixedField H).fixingSubgroup = fixedField H ∧
    ((fixedField H).fixingSubgroup = H ↔ IsClosed (H : Set Gal(E/F))) ∧
    IsClosed ((fixedField H).fixingSubgroup : Set Gal(E/F)) :=
  ⟨returnField H, recover T H, returnedClosed T H⟩

open Lean in
run_cmd do
  for (decl, steps) in [
      (``triples, [``extensive, ``Arche.TowerReturn.reverse]),
      (``roundTrip, [``triples, ``Arche.TowerReturn.reverse]),
      (``returnField, [``triples, ``testFix]),
      (``stageTest, [``Tower.krull, ``mem_closure_iff_nhds]),
      (``finiteMatch, [``restrictStage, ``IntermediateField.fixingSubgroup_fixedField]),
      (``identify, [``finiteMatch, ``stageTest, ``Tower.cover]),
      (``recover, [``identify, ``closure_eq_iff_isClosed]),
      (``returnedClosed, [``recover, ``returnField]),
      (``powers, [``Tower.fixedField, ``identify, ``recover]),
      (``compareTowers, [``factorialTest, ``powers, ``fullOutside, ``outside]),
      (``liftExists, [``onto, ``Tower.record_glue]),
      (``cubic, [``Tower.sameStage, ``Tower.triple, ``memU]),
      (``scale, [``Nat.ModEq.mul_left', ``ZMod.natCast_eq_natCast_iff]),
      (``agreeMixed, [``scale, ``Tower.reduceAt, ``Tower.sameStage, ``Tower.triple]),
      (``differentNine, [``Tower.triple, ``Tower.sameStage]),
      (``mixedClosed, [``triples, ``testFix, ``recover]),
      (``mixed, [``agreeMixed, ``differentNine, ``excludesFrobenius, ``mixedClosed])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
