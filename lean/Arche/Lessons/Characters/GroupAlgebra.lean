import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.GroupAlgebra
open Representation Finset Module
open scoped Classical

section Blocks
variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {J : Type*} [Fintype J] (S : J → Submodule A A)
  [∀ i, IsSimpleModule A (S i)] (d : J → ℕ)

local instance fd (T : Submodule A A) : FiniteDimensional ℂ T :=
  Module.Finite.of_injective (T.subtype.restrictScalars ℂ) T.subtype_injective

def schur (T : Submodule A A) [IsSimpleModule A T] : ℂ ≃ₐ[ℂ] End A T :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ _) (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)

variable (e : A ≃ₗ[A] (∀ i, Fin (d i) → S i))
  (sep : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)

omit [Algebra ℂ A] [FiniteDimensional ℂ A] in
include e in
lemma exhaustive (V : Type*) [AddCommGroup V] [Module A V] [IsSimpleModule A V] :
    ∃ i, Nonempty (S i ≃ₗ[A] V) := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let f := (LinearMap.ringLmapEquivSelf A ℕ V).symm v
  let g := (LinearEquiv.congrLeft V ℕ e) f
  let l := LinearMap.lsum A (fun i => Fin (d i) → S i) ℕ (M := V)
  by_contra! h
  have hz : l.symm g = 0 := by
    funext i
    let m := LinearMap.lsum A (fun _ : Fin (d i) => S i) ℕ (M := V)
    apply m.symm.injective
    rw [Pi.zero_apply,map_zero]
    funext k
    exact (LinearMap.bijective_or_eq_zero _).resolve_left fun b =>
      (h i).false (LinearEquiv.ofBijective _ b)
  have hg := l.symm.map_eq_zero_iff.mp hz
  exact hv ((LinearMap.ringLmapEquivSelf A ℕ V).symm.map_eq_zero_iff.mp
    ((LinearEquiv.congrLeft V ℕ e).map_eq_zero_iff.mp hg))

include e sep in
lemma multiplicity (j : J) : finrank ℂ (S j) = d j := by
  let H (i : J) := (S i →ₗ[A] S j)
  have off (i : J) (hi : i ≠ j) : Subsingleton (H i) := by
    have z (f : H i) : f = 0 := (LinearMap.bijective_or_eq_zero f).resolve_left
      fun b => hi (sep i j ⟨LinearEquiv.ofBijective f b⟩)
    exact ⟨fun f g => (z f).trans (z g).symm⟩
  have hf (i : J) : FiniteDimensional ℂ (H i) := by
    by_cases h : i = j
    · subst i; exact (schur (S j)).toLinearEquiv.finiteDimensional
    · have := off i h; infer_instance
  let l : S j ≃ₗ[ℂ] (∀ i, Fin (d i) → H i) :=
    (LinearMap.ringLmapEquivSelf A ℂ (S j)).symm.trans <|
    (LinearEquiv.congrLeft (S j) ℂ e).trans <|
    (LinearMap.lsum A (fun i => Fin (d i) → S i) ℂ).symm.trans <|
    LinearEquiv.piCongrRight fun i => (LinearMap.lsum A (fun _ : Fin (d i) => S i) ℂ).symm
  rw [l.finrank_eq, finrank_pi_fintype, sum_eq_single j]
  · have one : finrank ℂ (H j) = 1 := (schur (S j)).symm.toLinearEquiv.finrank_eq.trans
      (CommSemiring.finrank_self ℂ)
    simp [finrank_pi_fintype,one]
  · intro i _ hi
    have := off i hi
    exact finrank_zero_of_subsingleton
  · simp

variable [IsSemisimpleRing A]

universe u
lemma blocks (A : Type u) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A] :
    ∃ (J : Type u) (_ : Fintype J) (S : J → Submodule A A) (d : J → ℕ),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i, NeZero (d i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      Nonempty (A ≃ₗ[A] (∀ i, Fin (d i) → S i)) ∧
      Nonempty (End A A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  classical
  choose d pos S le simple eq using fun c : isotypicComponents A A =>
    (IsIsotypic.isotypicComponents c.property).submodule_linearEquiv_fun
  let J := ↥(isotypicComponents A A)
  let := Fintype.ofFinite J
  have sep (i j : J) (h : Nonempty (S i ≃ₗ[A] S j)) : i = j := by
    apply Subtype.ext
    rw [eq_isotypicComponent_of_le i.property (le i),eq_isotypicComponent_of_le j.property (le j)]
    exact h.some.isotypicComponent_eq
  let u := ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents A A)).linearEquiv
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents A A))
  have iso := (IsSemisimpleModule.endAlgEquiv ℂ A A).trans (AlgEquiv.piCongrRight fun i =>
    ((eq i).some.conjAlgEquiv ℂ).trans ((endVecAlgEquivMatrixEnd (Fin (d i)) ℂ A (S i)).trans
      (schur (S i)).symm.mapMatrix))
  exact ⟨J,Fintype.ofFinite J,S,d,simple,pos,sep,⟨u.symm.trans (DFinsupp.linearEquivFunOnFintype.trans
    (LinearEquiv.piCongrRight fun i => (eq i).some))⟩,⟨iso⟩⟩
end Blocks

open MonoidAlgebra
variable {G : Type*} [Group G] [Fintype G]

def coords : MonoidAlgebra ℂ G ≃ₗ[ℂ] G → ℂ :=
  (coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)

lemma classes : finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
    Fintype.card (ConjClasses G) := by
  let f : (ConjClasses G → ℂ) →ₗ[ℂ] MonoidAlgebra ℂ G :=
    coords.symm.toLinearMap.comp (LinearMap.funLeft ℂ ℂ ConjClasses.mk)
  have val (u : ConjClasses G → ℂ) (g : G) : (f u).coeff g = u (ConjClasses.mk g) :=
    congrFun (coords.apply_symm_apply (fun x => u (ConjClasses.mk x))) g
  have cen (u : ConjClasses G → ℂ) : f u ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
    refine Subalgebra.mem_center_iff.mpr fun b => ?_
    induction b using MonoidAlgebra.induction_on with
    | of g =>
      apply MonoidAlgebra.ext
      ext h
      change (single g 1 * f u).coeff h = (f u * single g 1).coeff h
      rw [coeff_single_mul_apply,coeff_mul_single_apply,one_mul,mul_one,val,val]
      exact congrArg u (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,by group⟩))
    | add x y hx hy => rw [add_mul,mul_add,hx,hy]
    | smul r x hx => rw [smul_mul_assoc,mul_smul_comm,hx]
  let F := f.codRestrict (Subalgebra.center ℂ _).toSubmodule cen
  have bij : Function.Bijective F := by
    constructor
    · intro u v h
      funext C
      obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
      rw [← val u g, ← val v g, show f u = f v from congrArg Subtype.val h]
    · intro x
      choose r hr using (ConjClasses.mk_surjective (α := G))
      refine ⟨fun C => x.val.coeff (r C), Subtype.ext (MonoidAlgebra.ext ?_)⟩
      ext g
      change (f (fun C => x.val.coeff (r C))).coeff g = _
      rw [val]
      obtain ⟨h,hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)))
      have eq := congrArg (fun y : MonoidAlgebra ℂ G => y.coeff (h * r (ConjClasses.mk g)))
        ((Subalgebra.mem_center_iff (R := ℂ)).mp x.property (single h 1))
      simpa [coeff_single_mul_apply,coeff_mul_single_apply,hh] using eq
  exact (LinearEquiv.ofBijective F bij).symm.finrank_eq.trans (finrank_pi ℂ)

lemma scalarCenter {J : Type*} [Fintype J] (d : J → ℕ) [∀ i, NeZero (d i)] :
    finrank ℂ (Subalgebra.center ℂ (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) =
      Fintype.card J := by
  let M (i : J) := Matrix (Fin (d i)) (Fin (d i)) ℂ
  let f : (J → ℂ) →ₗ[ℂ] (∀ i, M i) :=
    LinearMap.pi fun i => (Algebra.linearMap ℂ (M i)).comp (LinearMap.proj i)
  have cen (u : J → ℂ) : f u ∈ Subalgebra.center ℂ (∀ i, M i) := by
    rw [Subalgebra.center_pi, Subalgebra.mem_pi]
    exact fun i _ => Subalgebra.algebraMap_mem _ _
  let F := f.codRestrict (Subalgebra.center ℂ _).toSubmodule cen
  have bij : Function.Bijective F := by
    constructor
    · intro u v h
      funext i
      exact (algebraMap ℂ (M i)).injective (congrFun (congrArg Subtype.val h) i)
    · intro x
      have ex (i : J) : ∃ t, algebraMap ℂ (M i) t = x.val i := by
        have h : x.val ∈ Subalgebra.center ℂ (∀ i, M i) := x.property
        generalize x.val = y at h ⊢
        rw [Subalgebra.center_pi, Subalgebra.mem_pi] at h
        have hi := h i trivial
        rw [Algebra.IsCentral.center_eq_bot] at hi
        exact hi
      choose u hu using ex
      exact ⟨u,Subtype.ext (funext hu)⟩
  exact (LinearEquiv.ofBijective F bij).symm.finrank_eq.trans (finrank_pi ℂ)

universe v
/-- grp.chars.group-algebra.proof. Simple modules are indexed without repetition. -/
theorem groupAlgebra (G : Type v) [Group G] [Fintype G] :
    let A := MonoidAlgebra ℂ G
    ∃ (J : Type v) (_ : Fintype J) (S : J → Submodule A A) (d : J → ℕ),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      (∀ (V : Type v) [AddCommGroup V] [Module A V] [IsSimpleModule A V],
        ∃ i, Nonempty (S i ≃ₗ[A] V)) ∧
      (∀ i, finrank ℂ (S i) = d i) ∧
      Nonempty (A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) ∧
      Fintype.card G = ∑ i, d i ^ 2 ∧ Fintype.card J = Fintype.card (ConjClasses G) := by
  let A := MonoidAlgebra ℂ G
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let right : Aᵐᵒᵖ ≃ₐ[ℂ] End A A := AlgEquiv.moduleEndSelf ℂ
  obtain ⟨J,ft,S,d,simple,pos,sep,⟨e⟩,⟨iso⟩⟩ := blocks A
  have sizes := multiplicity S d e sep
  let alg := (AlgEquiv.opOp ℂ A).trans (((right.trans iso).op).trans
    ((AlgEquiv.piMulOpposite ℂ (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ)).trans (AlgEquiv.piCongrRight fun i =>
      (Matrix.transposeAlgEquiv (Fin (d i)) ℂ ℂ).symm)))
  refine ⟨J,ft,S,d,simple,sep,fun V _ _ _ => exhaustive S d e V,sizes,⟨alg⟩,?_,?_⟩
  · have eq := (coords.symm.trans alg.toLinearEquiv).finrank_eq
    simpa [finrank_pi,finrank_pi_fintype,finrank_matrix,sq] using eq
  · exact (scalarCenter d).symm.trans
      ((Subalgebra.centerCongr alg).symm.toLinearEquiv.finrank_eq.trans classes)
