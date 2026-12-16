import Arche

noncomputable section

open Arche.Residues Arche.FiniteTowers Arche.Frobenius
open scoped Topology

variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

example : Multiplicative (families reduceAll) ≃* Gal(Ω/F) :=
  (full F Ω).comparison

example : Multiplicative (families (reducePower 2)) ≃* Gal((U F Ω)/F) :=
  (binary F Ω).comparison

example : families reduceAll ≃ₜ Gal(Ω/F) := (full F Ω).homeomorphism
example : families (reducePower 2) ≃ₜ Gal((U F Ω)/F) := (binary F Ω).homeomorphism

example (a : families reduceAll) (x : U F Ω) :
    ((binary F Ω).glue (restrict (by decide : 0 < 2) a) x : Ω) = (full F Ω).glue a x.val :=
  square F Ω a x

example (σ : Gal(Ω/F)) (V : Set Gal(Ω/F)) : V ∈ 𝓝 σ ↔
    ∃ i : Modulus, ∀ τ : Gal(Ω/F), (∀ x ∈ K F Ω i.val, τ x = σ x) → τ ∈ V :=
  (full F Ω).krull σ V

example (σ : Gal((U F Ω)/F)) (V : Set Gal((U F Ω)/F)) : V ∈ 𝓝 σ ↔
    ∃ i : ℕ, ∀ τ : Gal((U F Ω)/F), (∀ x ∈ K F (U F Ω) (2^i), τ x = σ x) → τ ∈ V :=
  (binary F Ω).krull σ V

example (σ : Gal(Ω/F)) (V : Set Gal(Ω/F)) (h : V ∈ 𝓝 σ) :
    ∃ n : ℕ, phi F Ω ^ n ∈ V := (full F Ω).imitate σ V h

example : Dense (Subgroup.zpowers (phi F Ω) : Set Gal(Ω/F)) ∧
    ∃ σ : Gal(Ω/F), σ ∉ Subgroup.zpowers (phi F Ω) :=
  ⟨(full F Ω).dense, fullOutside F Ω⟩

example : Dense (Subgroup.zpowers (phi F (U F Ω)) : Set Gal((U F Ω)/F)) ∧
    ∃ σ : Gal((U F Ω)/F), σ ∉ Subgroup.zpowers (phi F (U F Ω)) :=
  ⟨(binary F Ω).dense, _, outside F Ω⟩

example (x : Ω) :
    ((∀ σ ∈ Subgroup.zpowers (phi F Ω), σ x = x) ↔ x ∈ Set.range (algebraMap F Ω)) ∧
    ((∀ σ : Gal(Ω/F), σ x = x) ↔ x ∈ Set.range (algebraMap F Ω)) :=
  (full F Ω).fixedField ⟨1,by decide⟩ rfl x

example (x : U F Ω) :
    ((∀ σ ∈ Subgroup.zpowers (phi F (U F Ω)), σ x = x) ↔
      x ∈ Set.range (algebraMap F (U F Ω))) ∧
    ((∀ σ : Gal((U F Ω)/F), σ x = x) ↔ x ∈ Set.range (algebraMap F (U F Ω))) :=
  (binary F Ω).fixedField 0 rfl x

example : (∀ σ : Gal(Ω/F), σ ^ 3 ≠ phi F Ω) ∧
    (∃! σ : Gal((U F Ω)/F), σ ^ 3 = phi F (U F Ω)) :=
  ⟨noRoot F Ω, root F Ω⟩

example (a : Binary) : 3 * (third * a) = a := divideFamily a

example (σ : Gal((U F Ω)/F)) :
    ((binary F Ω).glue (third * (binary F Ω).record σ)) ^ 3 = σ :=
  cubeRootOf F Ω σ

example : ¬ Nonempty (Gal(Ω/F) ≃* Gal((U F Ω)/F)) := distinguish F Ω

example (σ τ : Gal(Ω/F)) :
    σ = τ ↔ ∀ n : ℕ, 0 < n → ∀ x ∈ K F Ω n.factorial, σ x = τ x :=
  factorialTest F Ω σ τ

example :
    (∀ x ∈ K F Ω 2, phi F Ω x = (phi F Ω ^ 3) x) ∧
    ¬ (∀ x ∈ K F Ω 4, phi F Ω x = (phi F Ω ^ 3) x) :=
  twoTests F Ω

example : ∃ τ : Gal(Ω/F), (∀ x ∈ U F Ω, (τ ^ 3) x = phi F Ω x) ∧
    ¬ ∀ x ∈ K F Ω 3, (τ ^ 3) x = phi F Ω x := witness F Ω

-- Guard the named routes as well as the public types.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``Tower.powerTest, [``FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ``pow_eq_pow_iff_modEq]),
      (``Tower.readStage, [``stable, ``AlgEquiv.symm_apply_apply, ``AlgEquiv.apply_symm_apply,
        ``FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow]),
      (``Tower.actAt, [``Tower.powerTest, ``Tower.reduceAt]),
      (``Tower.add, [``Tower.actAt, ``stable]),
      (``Tower.record_glue, [``Tower.powerTest, ``Tower.atStage]),
      (``Tower.glue_record, [``Tower.actAt, ``Tower.readAt]),
      (``Tower.krull, [``krullTopology_mem_nhds_one_iff, ``Tower.finiteTest]),
      (``Tower.continuous_record, [``Tower.krull, ``Tower.sameStage]),
      (``Tower.continuous_glue, [``Tower.krull, ``Tower.record_glue, ``Tower.sameStage]),
      (``Tower.imitate, [``Tower.krull, ``Tower.readAt]),
      (``Tower.dense, [``Tower.imitate]),
      (``square, [``inStage, ``Tower.atStage]),
      (``onto, [``IsAlgClosed.surjective_domRestrict_of_isAlgebraic, ``square]),
      (``factorialTest, [``Arche.CofinalStages.fieldReturn]),
      (``root, [``Tower.cube, ``divideThree, ``third_eq]),
      (``divideFamily, [``solves]),
      (``cubeRootOf, [``Tower.triple, ``Tower.record_glue, ``divideFamily]),
      (``distinguish, [``cubeRootOf, ``noRoot]),
      (``fullOutside, [``onto, ``Tower.integer, ``noInteger]),
      (``Arche.Frobenius.practice, [``Tower.powerTest])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
  for decl in [``Tower.comparison, ``Tower.homeomorphism, ``Tower.fixedField, ``full, ``binary,
      ``answer, ``witness, ``lost, ``divideFamily, ``cubeRootOf, ``distinguish, ``factorialTest, ``Arche.Frobenius.practice] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
