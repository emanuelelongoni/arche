import Mathlib
namespace Arche.Lessons.NoncommutativeRings.SimpleAlgebra

open Module
universe u
variable (K : Type*) (A : Type u) [Field K] [Ring A] [Algebra K A]
  [Module.Finite K A] [IsSimpleRing A]

include K in
lemma regular : IsSemisimpleRing A := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  obtain ⟨L,hL⟩ := IsAtomic.exists_atom (Ideal A)
  have := isSimpleModule_iff_isAtom.mpr hL
  let f (a : A) := (LinearMap.toSpanSingleton A A a).comp L.subtype
  let P (a : A) := LinearMap.range (f a)
  have images (a : A) : IsSemisimpleModule A (P a) := IsSemisimpleModule.range (f a)
  let J : Ideal A := ⨆ a, P a
  have two : J.IsTwoSided := by
    constructor
    intro x b hx
    refine Submodule.iSup_induction P (motive := fun y => y*b ∈ J) hx ?_ (by simp) ?_
    · rintro a _ ⟨v,rfl⟩
      exact Submodule.mem_iSup_of_mem (p := P) (a*b) ⟨v,(mul_assoc v.val a b).symm⟩
    · intro y z hy hz
      rw [add_mul]
      exact J.add_mem hy hz
  have nz : J ≠ ⊥ := by
    intro e
    apply hL.1
    apply le_bot_iff.mp
    intro x hx
    rw [← e]
    exact Submodule.mem_iSup_of_mem (p := P) 1 ⟨⟨x,hx⟩,mul_one x⟩
  have top := ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing A›).2 J two).resolve_left nz
  have sem : IsSemisimpleModule A J := by
    have e : J = ⨆ i ∈ Set.univ, P i := by simp [J, Set.mem_univ]
    rw [e]
    exact isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
      (s := Set.univ) (p := P) (fun a _ => images a)
  rw [top] at sem
  exact Submodule.topEquiv.isSemisimpleModule_iff.mp sem

include K in
lemma oneType : IsIsotypic A A := by
  have := regular K A
  apply isIsotypic_iff_isFullyInvariant_imp_bot_or_top.mpr
  intro I hI
  exact (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing A›).2 I
    (isFullyInvariant_iff_isTwoSided.mp hI)

/-- ring.noncomm.simple-algebra.proof: the single Wedderburn block. -/
theorem matrixForm : ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D)
    (_ : Algebra K D) (_ : Module.Finite K D), Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D) := by
  classical
  have := regular K A
  obtain ⟨n,hn,S,hS,⟨e⟩⟩ := (oneType K A).linearEquiv_fun
  let g : A ≃ₐ[K] Matrix (Fin n) (Fin n) (End A S)ᵐᵒᵖ :=
    .trans (.opOp K A) <| .trans (.op <| .trans (.moduleEndSelf K) <|
      .trans (e.conjAlgEquiv K) (endVecAlgEquivMatrixEnd ..)) (.symm .mopMatrix)
  have := Module.Finite.equiv g.toLinearEquiv
  refine ⟨n,hn,(End A S)ᵐᵒᵖ,inferInstance,inferInstance,?_,⟨g⟩⟩
  exact Module.Finite.of_surjective (Matrix.entryLinearMap K _ (0 : Fin n) (0 : Fin n))
    fun x => ⟨fun _ _ => x,rfl⟩

variable (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

include K in
/-- ring.noncomm.simple-algebra.proof: all simple modules have the same type. -/
theorem uniqueSimple [IsSimpleModule A M] [IsSimpleModule A N] : Nonempty (M ≃ₗ[A] N) := by
  have := regular K A
  have := Submodule.topEquiv.isSimpleModule_iff.mpr (show IsSimpleModule A M by assumption)
  obtain ⟨e⟩ := (oneType K A).isIsotypicOfType M N ⊤
  exact ⟨Submodule.topEquiv.symm.trans e⟩

/-- ring.noncomm.simple-algebra.proof: dimension determines the multiplicity. -/
theorem sameDimension [Module K M] [Module K N] [IsScalarTower K A M] [IsScalarTower K A N]
    [Module.Finite K M] [Module.Finite K N] (eq : finrank K M = finrank K N) :
    Nonempty (M ≃ₗ[A] N) := by
  have := regular K A
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Ideal A)
  have := isSimpleModule_iff_isAtom.mpr hS
  have := IsSimpleModule.nontrivial A S
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite K A M
  have : Module.Finite A N := Module.Finite.of_restrictScalars_finite K A N
  obtain ⟨m,⟨e⟩⟩ := ((oneType K A).isIsotypicOfType M S).linearEquiv_fun
  obtain ⟨n,⟨f⟩⟩ := ((oneType K A).isIsotypicOfType N S).linearEquiv_fun
  rw [(e.restrictScalars K).finrank_eq, (f.restrictScalars K).finrank_eq] at eq
  have count : m * finrank K S = n * finrank K S := by
    simpa [Module.finrank_pi_fintype] using eq
  have mn := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := S)) count
  subst n
  exact ⟨e.trans f.symm⟩

/-- ring.noncomm.simple-algebra.proof: matrix form and both classification assertions. -/
theorem certificate :
    (∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D)
      (_ : Algebra K D) (_ : Module.Finite K D), Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) D)) ∧
    (∀ (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [IsSimpleModule A M] [IsSimpleModule A N], Nonempty (M ≃ₗ[A] N)) ∧
    (∀ (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [Module K M] [Module K N] [IsScalarTower K A M] [IsScalarTower K A N]
      [Module.Finite K M] [Module.Finite K N],
      finrank K M = finrank K N → Nonempty (M ≃ₗ[A] N)) :=
  ⟨matrixForm K A,fun M N _ _ _ _ _ _ => uniqueSimple K A M N,
    fun M N _ _ _ _ _ _ _ _ _ _ => sameDimension K A M N⟩
end Arche.Lessons.NoncommutativeRings.SimpleAlgebra
