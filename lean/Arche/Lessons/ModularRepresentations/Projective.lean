import Arche.Lessons.ModularRepresentations.ProjectiveBlocks
import Arche.Lessons.ModularRepresentations.ProjectiveMaps

/-! Projective covers, the decomposition of projective modules and the Cartan matrix, for an algebra
of finite dimension over an algebraically closed field. -/

namespace Arche.Lessons.ModularRepresentations.Projective

open Module Shared ProjectiveHead ProjectiveBlocks ProjectiveMaps
noncomputable section
universe u v

/-! ### The theorem -/
section Main
variable (K : Type u) [Field K] [IsAlgClosed K] (A : Type v) [Ring A] [Algebra K A]
  [Module.Finite K A]

/-- `P` is a projective cover of the simple module `S`: it is projective, and `P/JP ≅ S`. -/
structure IsCover (A P S : Type*) [Ring A] [AddCommGroup P] [Module A P] [AddCommGroup S]
    [Module A S] : Prop where
  projective : Module.Projective A P
  head : Nonempty ((P ⧸ rad A P) ≃ₗ[A] S)

/-- For finitely generated modules Mathlib's projective modules are the direct summands of the
`A^n`. -/
theorem projective_iff {A : Type*} [Ring A] (P : Type*) [AddCommGroup P] [Module A P]
    [Module.Finite A P] : Module.Projective A P ↔ ∃ n : ℕ, IsSummand A P (Fin n → A) := by
  constructor
  · intro _
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A P
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    exact ⟨n, isSummand_iff.mpr ⟨s, f, hs⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨i, q, h⟩ := isSummand_iff.mp h
    exact Module.Projective.of_split i q h

include K in
omit [IsAlgClosed K] in
theorem radical_nilpotent : IsNilpotent (Ring.jacobson A) :=
  (NoncommutativeRings.RadicalAlgebra.structureTheorem (A := A) K).1

/-- A complete list of the simple modules exists. -/
theorem exists_list : ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, AddCommGroup (S i))
    (_ : ∀ i, Module A (S i)) (_ : ∀ i, Module K (S i)) (_ : ∀ i, IsScalarTower K A (S i)),
    IsSimpleList A S := by
  obtain ⟨B⟩ := exists_blocks K A
  exact ⟨B.n, B.Col, inferInstance, inferInstance, inferInstance, inferInstance, B.isSimpleList⟩

variable {A}

include K in
/-- Step 1. Every simple module has a projective cover of the form `Ae`. -/
theorem exists_cover (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ e : A, IsIdempotentElem e ∧ IsCover A (Ideal.span {e}) S := by
  obtain ⟨B⟩ := exists_blocks K A
  obtain ⟨i, ⟨f⟩⟩ := B.isSimpleList.complete S
  obtain ⟨e, he, hp, q, hq⟩ := B.exists_projective (radical_nilpotent K A) i
  exact ⟨e, he, hp, (hq.trans f).equiv⟩

include K in
/-- `P/JP` is semisimple. -/
theorem head_semisimple (M : Type*) [AddCommGroup M] [Module A M] :
    IsSemisimpleModule A (M ⧸ rad A M) := by
  obtain ⟨B⟩ := exists_blocks K A
  have ss (i) : IsSemisimpleModule A (B.Col i) := inferInstance
  let c := LinearMap.pi fun i => LinearMap.pi (B.column i)
  have hc : LinearMap.ker c = Ring.jacobson A := by
    rw [B.head_self.ker, rad, smul_eq_mul]; exact Ideal.mul_top _
  have : IsSemisimpleModule A (A ⧸ LinearMap.ker c) :=
    IsSemisimpleModule.congr (c.quotKerEquivOfSurjective B.head_self.surj)
  let g (x : M ⧸ rad A M) : (A ⧸ LinearMap.ker c) →ₗ[A] (M ⧸ rad A M) :=
    (LinearMap.ker c).liftQ (LinearMap.toSpanSingleton A _ x) fun a ha => by
      rw [hc] at ha
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      change a • (rad A M).mkQ y = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun x => LinearMap.range (g x)) (fun x => IsSemisimpleModule.range (g x)) ?_
  exact top_unique fun x _ => Submodule.mem_iSup_of_mem x ⟨Submodule.Quotient.mk 1, one_smul A x⟩

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]
  [∀ i, Module K (S i)] [∀ i, IsScalarTower K A (S i)] (hS : IsSimpleList A S)
  {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
  [∀ i, Module K (P i)] [∀ i, IsScalarTower K A (P i)] [∀ i, FiniteDimensional K (P i)]
  (hP : ∀ i, IsCover A (P i) (S i))

omit [∀ i, Module K (S i)] [∀ i, IsScalarTower K A (S i)] [∀ i, Module K (P i)]
  [∀ i, IsScalarTower K A (P i)] [∀ i, FiniteDimensional K (P i)] [IsAlgClosed K] in
include K hP in
theorem sum_of_head {Q : Type*} [AddCommGroup Q] [Module A Q] [Module.Projective A Q]
    {m : ι → ℕ} {q : Q →ₗ[A] ∀ i, Fin (m i) → S i} (hq : IsHead q) :
    Nonempty (Q ≃ₗ[A] ∀ i, Fin (m i) → P i) := by
  have := fun i => (hP i).projective
  exact same_head (radical_nilpotent K A) hq
    (IsHead.pi fun i => IsHead.pi fun _ : Fin (m i) => isHead_of_equiv (hP i).head.some)

include hS hP in
/-- The multiplicities are dimensions of spaces of maps. -/
theorem multiplicity {Q : Type*} [AddCommGroup Q] [Module A Q] {m : ι → ℕ}
    (e : Q ≃ₗ[A] ∀ i, Fin (m i) → P i) (j : ι) : homDim K A Q (S j) = m j := by
  classical
  have := hS.simple
  have := fun i => finite_of_simple K (A := A) (S := S i)
  rw [homDim_congr K e (LinearEquiv.refl A (S j)), homDim_pi, Finset.sum_eq_single j]
  · rw [homDim_head K (isHead_of_equiv (hP j).head.some), homDim_simple K,
      ite_eq_left ⟨LinearEquiv.refl A _⟩, mul_one]
  · intro i _ hi
    rw [homDim_head K (isHead_of_equiv (hP i).head.some), homDim_simple K,
      ite_eq_right fun h => hi (hS.distinct j i h).symm, mul_zero]
  · simp

/-- The Cartan matrix, with the entries `c_{ij} = dim Hom(P_i, P_j)`. -/
def cartan (A : Type*) [Ring A] [Algebra K A] {ι : Type*} (P : ι → Type*)
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module K (P i)]
    [∀ i, IsScalarTower K A (P i)] : Matrix ι ι ℕ :=
  Matrix.of fun i j => homDim K A (P i) (P j)

include hS hP in
/-- `grp.modular-representations.projective.proof`. -/
theorem projective :
    -- (a)
    (∀ i, (∃ e : A, IsIdempotentElem e ∧ IsCover A (Ideal.span {e}) (S i)) ∧
      (∀ (Q Q' : Type*) [AddCommGroup Q] [Module A Q] [AddCommGroup Q'] [Module A Q'],
        IsCover A Q (S i) → IsCover A Q' (S i) → Nonempty (Q ≃ₗ[A] Q')) ∧
      Indecomposable A (P i)) ∧
    -- (b)
    (∀ (Q : Type*) [AddCommGroup Q] [Module A Q] [Module.Finite A Q], Module.Projective A Q →
      ∃! m : ι → ℕ, Nonempty (Q ≃ₗ[A] ∀ i, Fin (m i) → P i)) ∧
    Nonempty (A ≃ₗ[A] ∀ i, Fin (finrank K (S i)) → P i) ∧
    -- (c)
    (∀ (M : Type*) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
      [FiniteDimensional K M] (l : ℕ) (F : Fin (l + 1) → Submodule A M), IsChain F →
      ∀ i, occurs F (S i) = homDim K A (P i) M) ∧
    -- the Cartan matrix
    (∀ i j (l : ℕ) (F : Fin (l + 1) → Submodule A (P j)), IsChain F →
      cartan K A P i j = occurs F (S i)) ∧
    (IsSemisimpleRing A → ∀ [DecidableEq ι], cartan K A P = 1) := by
  classical
  have hJ := radical_nilpotent K A
  have := hS.simple
  have := fun i => (hP i).projective
  have hq := fun i => isHead_of_equiv (hP i).head.some
  refine ⟨fun i => ⟨exists_cover K (S i), fun Q Q' _ _ _ _ h h' => ?_,
    indecomposable hJ (hq i)⟩, fun Q _ _ _ hQ => ?_, ?_,
    fun M _ _ _ _ _ l F hF i => homDim_chain K (hq i) hF,
    fun i j l F hF => (homDim_chain K (hq i) hF).symm, fun hs _ => ?_⟩
  · have := h.projective
    have := h'.projective
    exact same_head hJ (isHead_of_equiv h.head.some) (isHead_of_equiv h'.head.some)
  · have := head_semisimple K (A := A) Q
    obtain ⟨m, ⟨e⟩⟩ := semisimple_sum hS (Q ⧸ rad A Q)
    refine ⟨m, sum_of_head K hP (isHead_of_equiv e), fun m' ⟨e'⟩ => funext fun j => ?_⟩
    rw [← multiplicity K hS hP e' j,
      multiplicity K hS hP (sum_of_head K hP (isHead_of_equiv e)).some j]
  · obtain ⟨B⟩ := exists_blocks K A
    obtain ⟨σ, hσ⟩ := hS.equiv B.isSimpleList
    have part (i : ι) : Nonempty ((Fin (B.d (σ i)) → B.Col (σ i)) ≃ₗ[A]
        (Fin (finrank K (S i)) → S i)) := by
      obtain ⟨e⟩ := hσ i
      have h : finrank K (S i) = B.d (σ i) := by
        rw [← B.finrank_col (σ i)]
        exact LinearEquiv.finrank_eq (e.restrictScalars K)
      rw [h]
      exact ⟨LinearEquiv.piCongrRight fun _ => e.symm⟩
    let e : (∀ i, Fin (B.d i) → B.Col i) ≃ₗ[A] ∀ i, Fin (finrank K (S i)) → S i :=
      (LinearEquiv.piCongrLeft' A (fun i => Fin (B.d i) → B.Col i) σ.symm).trans
        (LinearEquiv.piCongrRight fun i => (part i).some)
    exact sum_of_head K hP (B.head_self.trans e)
  · have zero : Ring.jacobson A = ⊥ :=
      ((NoncommutativeRings.RadicalAlgebra.structureTheorem (A := A) K).2.2.1).mp hs
    ext i j
    have e : Nonempty (P j ≃ₗ[A] S j) := by
      refine ⟨LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.mp ?_, (hq j).surj⟩⟩
      rw [(hq j).ker, rad, zero, Submodule.bot_smul]
    change homDim K A (P i) (P j) = _
    rw [homDim_congr K (LinearEquiv.refl A (P i)) e.some, homDim_head K (hq i), homDim_simple K,
      Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left ⟨LinearEquiv.refl A _⟩]
    · rw [ite_eq_right h, ite_eq_right fun e => h (hS.distinct j i e).symm]

end Main

end
end Arche.Lessons.ModularRepresentations.Projective
