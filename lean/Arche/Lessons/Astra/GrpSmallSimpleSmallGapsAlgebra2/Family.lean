import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared
import Arche.Lessons.Characters.GroupAlgebra

/-! A full system of irreducibles obtained from the simple summands of the group algebra. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Family

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


universe u
variable {G : Type u} [Group G]

def back (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℂ G) M] :
    (ofModule (k := ℂ) (G := G) M).asModule ≃ₗ[MonoidAlgebra ℂ G] M where
  toAddEquiv := (ofModule M).asModuleEquiv.toAddEquiv.trans
    (RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) M)
  map_smul' := smul_ofModule_asModule M

theorem reflectIso {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (MonoidAlgebra ℂ G) M] [Module (MonoidAlgebra ℂ G) N]
    (e : Representation.Equiv (ofModule (k := ℂ) (G := G) M) (ofModule N)) :
    Nonempty (M ≃ₗ[MonoidAlgebra ℂ G] N) := by
  let f := IntertwiningMap.equivLinearMapAsModule (ofModule (k := ℂ) (G := G) M) (ofModule N) e.toIntertwiningMap
  have b : Bijective f := e.toLinearEquiv.bijective
  exact ⟨(back M).symm.trans ((LinearEquiv.ofBijective f b).trans (back N))⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option maxHeartbeats 800000 in
theorem system (G : Type u) [Group G] [Fintype G] :
    ∃ (W : ConjClasses G → Type u) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℂ (W i))
      (_ : ∀ i, FiniteDimensional ℂ (W i)) (R : ∀ i, Representation ℂ G (W i)),
      (∀ i, Representation.IsIrreducible (R i)) ∧
      (∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j) := by
  let A := MonoidAlgebra ℂ G
  obtain ⟨J,ft,S,d,simple,sep,_,_,_,_,n⟩ := GroupAlgebra.groupAlgebra G
  let e : ConjClasses G ≃ J := Fintype.equivOfCardEq n.symm
  let W := fun i => RestrictScalars ℂ A (S (e i))
  let add : ∀ i, AddCommGroup (W i) := fun i => inferInstanceAs (AddCommGroup (RestrictScalars ℂ A (S (e i))))
  let m : ∀ i, Module ℂ (W i) := fun i => RestrictScalars.module ℂ A (S (e i))
  let R : ∀ i, Representation ℂ G (W i) := fun i => ofModule (S (e i))
  have irr (i) : Representation.IsIrreducible (R i) :=
    (isSimpleModule_iff_irreducible_ofModule (S (e i))).mp (simple _)
  have fd (i) : FiniteDimensional ℂ (W i) := (R i).asModuleEquiv.finiteDimensional
  refine ⟨W,add,m,fd,R,irr,fun i j ⟨a⟩ => e.injective (sep _ _ ?_)⟩
  exact reflectIso (G := G) (M := S (e i)) (N := S (e j)) a

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Family
