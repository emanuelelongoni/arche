import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open LinearMap (range ker)
open Submodule.Quotient (mk)
open Arche.Presentation

example (A D : Plane →ₗ[ℤ] Plane) (S T : Plane ≃ₗ[ℤ] Plane)
    (h : T.toLinearMap.comp (A.comp S.toLinearMap) = D) :
    range (A.comp S.toLinearMap) = range A ∧
    (range A).map T.toLinearMap = range D ∧
    ∃ e : Coker A ≃ₗ[ℤ] Coker D,
      (∀ z, e (mk z) = mk (T z)) ∧ ∀ z, e.symm (mk z) = mk (T.symm z) :=
  transport A D S T h

example (n : ℕ) (hn : 0 < n) :
    Function.Surjective (label n) ∧ ker (label n) = range (step n) ∧
    (∃ e : Coker (step n) ≃ₗ[ℤ] ZMod 2 × ZMod n, ∀ x y : ℤ,
      e (mk (x,y)) = (↑x,↑y)) ∧ Nat.card (Coker (step n)) = 2*n :=
  diagonal n hn

example : A (1,0) = (2,2) ∧ A (0,1) = (4,10) ∧ A (-2,1) = (0,6) ∧
    S (1,0) = (1,0) ∧ S (0,1) = (-2,1) ∧
    (∀ a b, S.symm (a,b) = (a+2*b,b)) ∧
    (∀ u v, A (S (u,v)) = (2*u,2*u+6*v)) ∧
    T.symm (1,0) = (1,1) ∧ T.symm (0,1) = (0,1) ∧
    (∀ r s, T.symm (r,s) = (r,r+s)) ∧
    T.toLinearMap.comp (A.comp S.toLinearMap) = step 6 := reduce

example (x y : ℤ) : colour (x,y) = (↑x, ↑(y-x)) := rfl
example : (∃ e : Coker A ≃ₗ[ℤ] ZMod 2 × ZMod 6, ∀ z, e (mk z) = colour z) ∧
    (∀ z w, colour z = colour w ↔ z - w ∈ range A) ∧ Nat.card (Coker A) = 12 ∧
    (∀ a b : ℤ, a • (2,2) + b • (4,10) = A (a,b)) ∧
    (1 < 2 ∧ 1 < 6 ∧ 2 ∣ (6 : ℕ)) := colours

example : Reduction ∧ Labels 6 ∧ Colours ∧ colour (8,14) = (0,0) ∧
    A (2,1) = (8,14) ∧ colour (8,12) = (0,4) ∧ (8,12) ∉ range A := walk

example : (∀ u v, step 20 (u,v) = step 10 (u,2*v)) ∧
    (∀ r s, rational 10 (r/2,s/10) = (r,s)) ∧
    (∀ r s, rational 20 (r/2,s/20) = (r,s)) ∧
    Module.finrank ℚ (range (rational 10)) = 2 ∧
    Module.finrank ℚ (range (rational 20)) = 2 ∧
    Labels 10 ∧ Labels 20 ∧ Nat.card (Coker (step 10)) = 20 ∧
    Nat.card (Coker (step 20)) = 40 ∧
    ¬ Nonempty (Coker (step 10) ≃+ Coker (step 20)) := rankWitness

example : RankTrap ∧ step 10 (0,1) = (0,10) ∧ (0,10) ∉ range (step 20) ∧
    (∀ v : ℚ, 20*v = 10 ↔ v = 1/2) ∧
    (∀ v : ℚ, (2*v)/2 = v ∧ 2*(v/2) = v) := gear

-- Check the named steps used by the public arguments and exclude admissions.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``transport, [``LinearMap.range_comp_of_range_eq_top, ``LinearMap.range_comp,
        ``Submodule.Quotient.equiv]),
      (``liftLabels, [``ZMod.intCast_surjective]),
      (``zeroLabels, [``ZMod.intCast_zmod_eq_zero_iff_dvd]),
      (``diagonal, [``liftLabels, ``zeroLabels, ``LinearMap.quotKerEquivOfSurjective,
        ``Nat.card_congr, ``Fintype.card_prod, ``ZMod.card]),
      (``counts, [``A, ``S]),
      (``points, [``counts, ``T]),
      (``Arche.Presentation.reduce, [``counts, ``points]),
      (``Arche.Presentation.transpose, [``A]),
      (``colours, [``Arche.Presentation.reduce, ``transport, ``diagonal,
        ``Submodule.Quotient.eq, ``Arche.Presentation.transpose]),
      (``walk, [``Arche.Presentation.reduce, ``diagonal, ``colours]),
      (``fullRank, [``LinearMap.range_eq_top, ``Module.finrank_prod]),
      (``rankWitness, [``fullRank, ``diagonal, ``Nat.card_congr]),
      (``gear, [``rankWitness])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
