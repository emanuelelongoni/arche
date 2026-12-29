import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Prism

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

abbrev Chain (X : Type*) [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ ℤ

abbrev unitC (φ : C(Δ k,X)) : Chain X k := Finsupp.single φ 1

def sweep (F : C(I × Δ k,X)) : Chain X (k+1) :=
  Singular.Homotopy.P ℤ F k (unitC (ContinuousMap.id _))

def restrict (F : C(I × Δ (k+1),X)) (i : Fin (k+1)) : C(I × Δ k,X) :=
  ⟨fun p => F (p.1,face i p.2),by fun_prop⟩

lemma sweep_face (F : C(I × Δ (k+1),X)) (i : Fin (k+1)) :
    Singular.Homotopy.P ℤ F k (unitC (face i)) = sweep (restrict F i) := by
  unfold unitC sweep
  rw [Singular.Homotopy.P_single,Singular.Homotopy.P_single]
  rfl

lemma sweep_bd {φ ψ : C(Δ (k+1),X)} (F : φ.Homotopy ψ) :
    bd ℤ X (k+1) (sweep F.toContinuousMap) +
      (∑ i : Fin (k+1), (-1:ℤ)^i.val • sweep (restrict F.toContinuousMap i)) =
    unitC ψ - unitC φ := by
  have e := Singular.Homotopy.P_bd (R := ℤ) F (unitC (ContinuousMap.id (Δ (k+1))))
  simp only [unitC,bd_single,map_sum,map_smul,psh_single,ContinuousMap.comp_id,
    ContinuousMap.id_comp] at e
  simp only [← sweep_face]
  exact e

/-- Two homotopies agreeing on the whole boundary have the same side
terms. This is the relative prism calculation for a based simplex. -/
theorem relative {φ ψ : Disk x (k+1)} (H : φ.1.HomotopicRel ψ.1 (rim (k+1))) :
    ∃ b : Chain X (k+2), bd ℤ X (k+1) b = unitC ψ.1 - unitC φ.1 := by
  obtain ⟨F⟩ := H
  let G := ContinuousMap.Homotopy.refl (ContinuousMap.const (Δ (k+1)) x)
  have he (i : Fin (k+1)) : restrict F.toContinuousMap i = restrict G.toContinuousMap i :=
    ContinuousMap.ext fun p => (F.eq_fst p.1 (face_mem i p.2)).trans (φ.2 _ (face_mem i p.2))
  refine ⟨sweep F.toContinuousMap - sweep G.toContinuousMap,?_⟩
  have l := sweep_bd F.toHomotopy
  have r := sweep_bd G
  simp only [he] at l
  rw [map_sub]
  rw [sub_self] at r
  rw [← l]
  exact sub_eq_add_neg _ _ |>.trans (congrArg (_ + ·) (neg_eq_of_add_eq_zero_right r))
