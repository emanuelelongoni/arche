import Arche.Lessons.Next.N11Rows.CharacterTable
import Arche.Lessons.Characters.Shared
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
`grp.rows.real-classes.proof`: complex conjugation permutes the rows of the character table, inversion
permutes the columns, and the two permutation matrices have the same trace.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.RealClasses
open Module Representation Matrix
open Arche.Lessons.Induction.Support (Irr Chars Virt pr pr_self irr_sub irr_of_norm irr_one)
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open scoped Classical ComplexConjugate
attribute [local instance 2000] Fintype.ofFinite

variable {G : Type*} [Group G]

/-- The representation by the conjugate matrices. -/
def bar {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) : Representation ℂ G (Fin n → ℂ) :=
  (toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp
      ((LinearMap.toMatrixAlgEquiv' : _ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ).toMonoidHom.comp ρ))

/-- Its character is the conjugate function. -/
lemma character_bar {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) (g : G) :
    (bar ρ).character g = conj (ρ.character g) := by
  change LinearMap.trace ℂ _ ((LinearMap.toMatrix' (ρ g)).map (starRingEnd ℂ)).mulVecLin = _
  rw [trace_mulVecLin_eq, character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), trace,
    trace, map_sum]
  rfl

variable [Finite G]

lemma inverse {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) (g : G) : χ g⁻¹ = conj (χ g) := by
  obtain ⟨n, ρ, _, rfl⟩ := hχ
  exact CharacterValues.inverse ρ g

/-- Step 1: `χ̄` has the norm `1`, so it is irreducible with `χ`. -/
lemma conj_mem {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) : (fun g => conj (χ g)) ∈ Irr ℂ G := by
  have norm : pr (fun g => conj (χ g)) (fun g => conj (χ g)) = 1 := by
    have h := congrArg conj (pr_self hχ)
    rw [map_one] at h
    rw [← h]
    simp [pr]
  obtain ⟨d, _, hd⟩ := irr_one hχ
  refine irr_of_norm (AddSubgroup.subset_closure ?_) norm (n := d) (by simp [hd])
  obtain ⟨n, ρ, _, rfl⟩ := hχ
  exact ⟨n, bar ρ, funext (character_bar ρ)⟩

/-- The permutation of the rows: `χ` goes to `χ̄`. -/
def rowPerm (G : Type*) [Group G] [Finite G] : Equiv.Perm (Irr ℂ G) :=
  Function.Involutive.toPerm (fun χ => ⟨_, conj_mem χ.2⟩) fun χ => Subtype.ext (funext fun g => by simp)

omit [Finite G] in
/-- If two elements are conjugate, their inverses are: `(hxh⁻¹)⁻¹ = hx⁻¹h⁻¹`. -/
lemma mk_inv {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    ConjClasses.mk x⁻¹ = ConjClasses.mk y⁻¹ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at *
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by group⟩

/-- The class of the inverses. -/
def inv (C : ConjClasses G) : ConjClasses G := ConjClasses.mk C.out⁻¹

omit [Finite G] in
lemma out_eq (C : ConjClasses G) : ConjClasses.mk C.out = C := Quotient.out_eq _

omit [Finite G] in
lemma inv_mk (g : G) : inv (ConjClasses.mk g) = ConjClasses.mk g⁻¹ := mk_inv (out_eq _)

/-- The permutation of the columns: a class goes to the class of the inverses. -/
def colPerm (G : Type*) [Group G] : Equiv.Perm (ConjClasses G) :=
  Function.Involutive.toPerm inv fun C => by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    rw [inv_mk, inv_mk, inv_inv]

omit [Finite G] in
lemma value {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    χ x = χ y := by
  obtain ⟨n, ρ, _, rfl⟩ := hχ
  exact Characters.Shared.same ρ x y h

instance : Finite (Irr ℂ G) := by
  have : Finite (ConjClasses G) := .of_surjective _ ConjClasses.mk_surjective
  exact (Nat.card_pos_iff.mp (CharacterTable.card_rows G ▸ Nat.card_pos : 0 < Nat.card (Irr ℂ G))).2

/-- The character table, with the columns numbered by the rows through a bijection `e`. -/
def X (e : Irr ℂ G ≃ ConjClasses G) : Matrix (Irr ℂ G) (Irr ℂ G) ℂ := fun χ ψ => χ.1 (e ψ).out

/-- The table is invertible, since it is square and has independent rows. -/
lemma isUnit_X (e : Irr ℂ G ≃ ConjClasses G) : IsUnit (X e) := by
  rw [← linearIndependent_row_iff_isUnit]
  let L : (Irr ℂ G → ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.funLeft ℂ ℂ fun g => e.symm (ConjClasses.mk g)
  refine .of_comp L ?_
  convert CharacterTable.rows_independent G using 1
  funext χ g
  change χ.1 (e (e.symm (ConjClasses.mk g))).out = _
  rw [e.apply_symm_apply]
  exact value χ.2 (out_eq _)

/-- Certifies `grp.rows.real-classes.proof`. -/
theorem realClasses (G : Type*) [Group G] [Finite G] :
    Nat.card {χ : G → ℂ // χ ∈ Irr ℂ G ∧ ∀ g, ∃ r : ℝ, χ g = r} =
      Nat.card {C : ConjClasses G // ∀ x ∈ C.carrier, x⁻¹ ∈ C.carrier} := by
  have : Finite (ConjClasses G) := .of_surjective _ ConjClasses.mk_surjective
  let e : Irr ℂ G ≃ ConjClasses G := (Finite.card_eq.mp (CharacterTable.card_rows G)).some
  let σ := rowPerm G
  let τ : Equiv.Perm (Irr ℂ G) := e.trans ((colPerm G).trans e.symm)
  let P := σ.permMatrix ℂ
  let Q := Equiv.Perm.permMatrix ℂ τ.symm
  -- Step 1: `X̄ = PX` and `X̄ = XQ`
  have rows : (X e).map conj = P * X e := by
    change _ = σ.toPEquiv.toMatrix * X e
    rw [PEquiv.toMatrix_toPEquiv_mul]; rfl
  have cols : (X e).map conj = X e * Q := by
    change _ = X e * τ.symm.toPEquiv.toMatrix
    rw [PEquiv.mul_toMatrix_toPEquiv]
    ext χ ψ
    change conj (χ.1 (e ψ).out) = χ.1 (e (e.symm (inv (e ψ)))).out
    rw [e.apply_symm_apply, ← inverse χ.2]
    exact value χ.2 (out_eq (inv (e ψ))).symm
  -- Step 2: `P = XQX⁻¹`, so the traces are equal
  obtain ⟨u, hu⟩ := isUnit_X e
  have conjugate : P = X e * Q * (u⁻¹).val := by
    rw [← cols, rows, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have trace : P.trace = Q.trace := by
    rw [conjugate, trace_mul_comm, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [trace_permutation, trace_permutation, Nat.cast_inj] at trace
  -- the fixed points are the real characters and the real classes
  have real : (Function.fixedPoints σ).ncard =
      Nat.card {χ : G → ℂ // χ ∈ Irr ℂ G ∧ ∀ g, ∃ r : ℝ, χ g = r} := by
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun χ => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Irr ℂ G) fun χ => ∀ g, ∃ r : ℝ, χ g = r))
    change σ χ = χ ↔ _
    rw [Subtype.ext_iff, funext_iff]
    exact forall_congr' fun g => Complex.conj_eq_iff_real
  have classes : (Function.fixedPoints τ.symm).ncard =
      Nat.card {C : ConjClasses G // ∀ x ∈ C.carrier, x⁻¹ ∈ C.carrier} := by
    refine Nat.card_congr (e.subtypeEquiv fun ψ => ?_)
    change τ.symm ψ = ψ ↔ _
    rw [Equiv.symm_apply_eq]
    change ψ = e.symm (inv (e ψ)) ↔ _
    rw [Equiv.eq_symm_apply]
    generalize e ψ = C
    simp_rw [ConjClasses.mem_carrier_iff_mk_eq]
    constructor
    · rintro h x rfl
      rw [← inv_mk]; exact h.symm
    · intro h
      exact (h C.out (out_eq C)).symm
  rw [← real, trace, classes]

end Arche.Lessons.Next.N11Rows.RealClasses
