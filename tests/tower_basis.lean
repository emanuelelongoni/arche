import Arche
open Module Arche.TowerBasis

variable {F K E I J : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [Fintype I] [Fintype J] (a : Basis I K E) (b : Basis J F K)

example :
    Function.Injective (fun p : I × J => b p.2 • a p.1) ∧
    LinearIndependent F (fun p : I × J => b p.2 • a p.1) ∧
    Submodule.span F (Set.range (fun p : I × J => b p.2 • a p.1)) = ⊤ ∧
    (∀ x : E, ∃! c : I × J → F, ∑ p, c p • (b p.2 • a p.1) = x) :=
  product a b

include a b in
example : finrank F E = finrank K E * finrank F K := degrees a b
example [Finite F] [FiniteDimensional F E] :
    Finite E ∧ Nat.card E = Nat.card F ^ finrank F E := countMessages F E

variable {Ω : Type*} [Field Ω] [Algebra F Ω]

example {K E : IntermediateField F Ω} [FiniteDimensional F E] (h : K ≤ E) :
    finrank F K ∣ finrank F E :=
  obstruction h

example [Finite F] {K E : IntermediateField F Ω}
    [FiniteDimensional F K] [FiniteDimensional F E]
    (q : Nat.card F = 2) (hk : finrank F K = 3) (he : finrank F E = 8) :
    Nat.card K = 8 ∧ ¬ K ≤ E ∧ Nat.card E = 256 ∧ Nat.card K < Nat.card E :=
  relay q hk he

open IntermediateField in
example :
    Infinite ℚ ∧ FiniteDimensional ℚ ℚ⟮Complex.I⟯ ∧
    FiniteDimensional ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ∧
    finrank ℚ ℚ⟮Complex.I⟯ = 2 ∧ finrank ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ = 2 ∧
    finrank ℚ ℚ⟮Complex.I⟯ ∣ finrank ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ∧
    ¬ ℚ⟮Complex.I⟯ ≤ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ :=
  proposal

example (u : K) (v w : E) (A : Basis (Fin 3) K E) (B : Basis (Fin 2) F K)
    (hu : ⇑A = ![1, v, w]) (hl : ⇑B = ![1, u]) :
    (∑ p : Fin 3 × Fin 2, (![![1,1], ![1,-1], ![0,1]] p.1 p.2 : F) •
      (B p.2 • A p.1)) =
      (1 + u) • (1 : E) + (1 - u) • v + u • w ∧
    finrank F E = 6 ∧
    (Finite F → Nat.card E = Nat.card F ^ 6 ∧ (Nat.card F = 2 → Nat.card E = 64)) :=
  message u v w A B hu hl

#print axioms Arche.TowerBasis.product
#print axioms Arche.TowerBasis.message
#print axioms Arche.TowerBasis.relay
#print axioms Arche.TowerBasis.proposal

open Lean in
run_cmd do
  for (decl, steps) in [
      (``regroup, [``Fintype.sum_prod_type, ``Finset.sum_smul, ``smul_assoc]),
      (``testZero, [``regroup, ``Fintype.linearIndependent_iff]),
      (``fill, [``regroup, ``Basis.sum_repr]),
      (``spanning, [``fill]),
      (``Arche.TowerBasis.product, [``testZero, ``spanning, ``key_apply, ``Basis.equivFun, ``LinearEquiv.injective]),
      (``degrees, [``Arche.TowerBasis.key, ``finrank_eq_card_basis, ``Fintype.card_prod]),
      (``countMessages, [``Basis.equivFun, ``Nat.card_congr, ``Nat.card_fun]),
      (``message, [``regroup, ``degrees, ``countMessages]),
      (``obstruction, [``degrees, ``FiniteDimensional.left, ``FiniteDimensional.right]),
      (``relay, [``obstruction, ``countMessages]),
      (``Arche.TowerBasis.quadratic, [``minpoly.dvd, ``minpoly.two_le_natDegree_iff,
        ``IntermediateField.adjoin.finrank]),
      (``nonReal, [``IntermediateField.adjoin_simple_le_iff, ``Complex.im]),
      (``proposal, [``Arche.TowerBasis.quadratic, ``nonReal, ``irrational_sqrt_two])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
