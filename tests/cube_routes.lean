import Arche

open Polynomial IntermediateField
open Arche.RootChoices Arche.CubeRoutes

-- The agreement principle covers a singleton as well as a whole root set.
example {L : Type*} [Field L] [Algebra ℚ L] {S : Set ℂ}
    (f g : adjoin ℚ S →ₐ[ℚ] L)
    (h : ∀ x hx, f ⟨x, subset_adjoin ℚ S hx⟩ = g ⟨x, subset_adjoin ℚ S hx⟩) :
    f = g := adjoin_algHom_ext ℚ h

example : IsPrimitiveRoot ζ 3 ∧ a ^ 3 = 2 ∧
    Function.Injective x ∧ cubic.rootSet ℂ = Set.range x := roots
example : E = adjoin ℚ {a, ζ} ∧ ζ ∉ K ∧ K < E ∧
    ¬ Normal ℚ K ∧ Normal ℚ E ∧
    ∀ T : IntermediateField ℚ ℂ, Normal ℚ T → K ≤ T → E ≤ T :=
  firstTrip

example : Module.finrank ℚ ℚ⟮A⟯ = 3 ∧ Module.finrank ℚ ℚ⟮Z⟯ = 2 := degrees

example : Module.finrank ℚ E = 6 ∧ Nat.card G = 6 ∧ Function.Bijective action ∧
    ∀ σ : G, ∀ i : Fin 3, σ (point i) = point (action σ i) := allSix

example (σ τ : G) (i : Fin 3) : (σ * τ) (point i) = point (action σ (action τ i)) :=
  compose σ τ i

example : ∀ σ : K ≃ₐ[ℚ] K, σ = 1 := onlyIdentity

example (σ : G) : σ ∈ H ↔ ∀ i : Fin 3, action σ i = action σ 0 + i :=
  translations σ

example : fixedField H = ℚ⟮Z⟯ ∧ H.index = 2 ∧ Nat.card H = 3 ∧ H.Normal :=
  middle

example : letI : H.Normal := middle.2.2.2;
    Nat.card H = 3 ∧ IsCyclic H ∧ Nat.card (G ⧸ H) = 2 ∧ IsCyclic (G ⧸ H) ∧ Group.IsSolvable G :=
  series

example : r (point 0) = point 1 ∧ s (point 0) = point 0 ∧ r Z = Z ∧ s Z = Z ^ 2 ∧
    (r * s) (point 0) = point 1 ∧ (s * r) (point 0) = point 2 ∧ r * s ≠ s * r :=
  turnAndSwap

example : ∃ σ : G, σ (point 0) = point 1 ∧ σ (point 1) = point 0 ∧ σ (point 2) = point 2 ∧
    σ Z = Z ^ 2 ∧ σ ∉ H ∧ σ * σ = 1 ∧
    ∀ τ : G, τ (point 0) = point 1 → τ (point 1) = point 0 → τ (point 2) = point 2 → τ = σ :=
  practice

example (i : Fin 3) (hi : i ≠ 0) (r : ℝ) : x i ≠ (r : ℂ) := otherRoots i hi r

example : IsPrimitiveRoot ζ 3 ∧ a ^ 3 = 2 ∧ ζ ^ 3 = 1 ∧
    Function.Injective x ∧ cubic.rootSet ℂ = Set.range x ∧
    E = adjoin ℚ {a, ζ} ∧ ζ ∉ K ∧ K < E ∧
    ¬ Normal ℚ K ∧ Normal ℚ E ∧
    ∀ T : IntermediateField ℚ ℂ, Normal ℚ T → K ≤ T → E ≤ T :=
  radicalTrip

example : ζ ∉ K ∧ K < E := missing
example : E = adjoin ℚ {a, ζ} := recover
example : Function.Injective action := faithful

example : (∀ σ : K ≃ₐ[ℚ] K, σ = 1) ∧ Function.Bijective action ∧
    (∀ σ : G, ∀ i : Fin 3, σ (point i) = point (action σ i)) ∧
    ∀ σ τ : G, ∀ i : Fin 3, (σ * τ) (point i) = point (action σ (action τ i)) :=
  bothActions

example : letI : H.Normal := middle.2.2.2;
    IsCyclic H ∧ IsCyclic (G ⧸ H) ∧
    action r = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ action s = Equiv.swap 1 2 ∧
    r Z = Z ∧ s Z = Z ^ 2 ∧
    (r * s) (point 0) = point 1 ∧ (s * r) (point 0) = point 2 ∧ r * s ≠ s * r :=
  nonabelian

example : letI : H.Normal := middle.2.2.2;
    (⊥ : IntermediateField ℚ E).fixingSubgroup = ⊤ ∧
    (⊤ : IntermediateField ℚ E).fixingSubgroup = ⊥ ∧
    (∀ σ : G, σ ∈ H ↔ ∀ i : Fin 3, action σ i = action σ 0 + i) ∧
    fixedField H = ℚ⟮Z⟯ ∧ H.index = 2 ∧ Nat.card H = 3 ∧ H.Normal ∧
    IsCyclic H ∧ Nat.card (G ⧸ H) = 2 ∧ IsCyclic (G ⧸ H) ∧
    Group.IsSolvable G ∧ r * s ≠ s * r :=
  seriesTrip

#print axioms Arche.CubeRoutes.radicalTrip
#print axioms Arche.CubeRoutes.bothActions
#print axioms Arche.CubeRoutes.nonabelian
#print axioms Arche.CubeRoutes.seriesTrip
#print axioms Arche.CubeRoutes.practice

open Lean in
run_cmd do
  for (decl, steps) in [
      (``Arche.CubeRoutes.primitive, [``Complex.isPrimitiveRoot_exp]),
      (``Arche.CubeRoutes.roots, [``primitive, ``realImage, ``IsPrimitiveRoot.eq_pow_of_pow_eq_one, ``IsPrimitiveRoot.pow_inj]),
      (``Arche.CubeRoutes.z_mem, [``x_mem, ``a_mem]),
      (``Arche.CubeRoutes.recover, [``z_mem, ``Arche.CubeRoutes.roots, ``adjoin_le_iff]),
      (``Arche.CubeRoutes.missing, [``realOnly, ``Odd.pow_injective, ``z_mem]),
      (``Arche.CubeRoutes.minimum, [``minpoly.algHom_eq, ``cubeMinimum]),
      (``Arche.CubeRoutes.least, [``minimum, ``Normal.splits, ``splits_iff_mem]),
      (``Arche.CubeRoutes.firstTrip, [``recover, ``missing, ``least]),
      (``Arche.CubeRoutes.radicalTrip, [``firstTrip, ``Arche.CubeRoutes.roots]),
      (``Arche.CubeRoutes.onlyIdentity, [``realOnly, ``oneReal, ``adjoin_algHom_ext]),
      (``Arche.CubeRoutes.atRoot, [``Arche.CubeRoutes.roots, ``rootTest]),
      (``Arche.CubeRoutes.image, [``atRoot]),
      (``Arche.CubeRoutes.compose, [``act, ``Equiv.Perm.mul_apply]),
      (``Arche.CubeRoutes.faithful, [``adjoin_algHom_ext, ``Arche.CubeRoutes.roots, ``act]),
      (``Arche.CubeRoutes.degrees, [``minimum, ``adjoin.finrank, ``Zprimitive, ``cyclotomic.irreducible_rat]),
      (``Arche.CubeRoutes.countMaps, [``degrees, ``Module.finrank_dvd_finrank_right, ``IsGalois.card_aut_eq_finrank, ``faithful, ``Nat.card_perm]),
      (``Arche.CubeRoutes.allSix, [``countMaps, ``faithful, ``Nat.bijective_iff_injective_and_card]),
      (``Arche.CubeRoutes.bothActions, [``allSix, ``compose, ``onlyIdentity]),
      (``Arche.CubeRoutes.step, [``Zprimitive, ``pow_mod_orderOf]),
      (``Arche.CubeRoutes.translations, [``Arche.Fixing.generator, ``Arche.CubeRoutes.step, ``advance, ``act]),
      (``Arche.CubeRoutes.middle, [``IsGalois.fixedField_fixingSubgroup, ``finrank_eq_fixingSubgroup_index, ``degrees, ``Subgroup.index_mul_card, ``Subgroup.normal_of_index_eq_two]),
      (``Arche.CubeRoutes.series, [``middle, ``isCyclic_of_prime_card, ``Group.isSolvable_of_subgroup_quotient]),
      (``Arche.CubeRoutes.turnAndSwap, [``translations, ``lift_spec, ``compose, ``point_inj]),
      (``Arche.CubeRoutes.nonabelian, [``turnAndSwap, ``series]),
      (``Arche.CubeRoutes.seriesTrip, [``translations, ``middle, ``series, ``turnAndSwap]),
      (``Arche.CubeRoutes.practice, [``lift_spec, ``Arche.Fixing.generator, ``faithful, ``advance, ``Arche.CubeRoutes.step])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    -- Lean can factor a large simplification into private proof terms.
    let mut used := info.value.getUsedConstants
    for name in info.value.getUsedConstants do
      if decl.isPrefixOf name then
        if let .thmInfo proof ← getConstInfo name then
          used := used ++ proof.value.getUsedConstants
    for step in steps do
      unless used.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
