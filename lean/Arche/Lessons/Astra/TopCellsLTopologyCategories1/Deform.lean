import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Prism
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Straighten

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Deform

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Faces Straighten Prism

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable [PathConnectedSpace X]

def rho (h : ConnectedBelow x n) (φ : C(Δ k,X)) := endAt ((stages h k).A φ)

lemma rho_face (h : ConnectedBelow x n) (φ : C(Δ (k+1),X)) (i : Fin (k+1)) :
    (rho h φ).comp (face i) = rho h (φ.comp (face i)) :=
  ContinuousMap.ext fun y => DFunLike.congr_fun (coherent h k φ i y) 1

lemma rho_good (h : ConnectedBelow x n) (φ : C(Δ k,X)) : Good x n (rho h φ) :=
  (stages h k).done _

lemma rho_id (h : ConnectedBelow x n) {φ : C(Δ k,X)} (e : Good x n φ) :
    rho h φ = φ := ContinuousMap.ext fun y => (stages h k).fixed _ e y 1

def R (h : ConnectedBelow x n) (k : ℕ) : Chain X k →ₗ[ℤ] Chain X k :=
  Finsupp.lmapDomain ℤ ℤ (rho h)

lemma R_unit (h : ConnectedBelow x n) (φ : C(Δ k,X)) :
    R h k (unitC φ) = unitC (rho h φ) := by simp [R,unitC]

lemma R_bd (h : ConnectedBelow x n) (z : Chain X (k+1)) :
    bd ℤ X k (R h (k+1) z) = R h k (bd ℤ X k z) := by
  refine hom_ext (f := bd ℤ X k ∘ₗ R h (k+1)) (g := R h k ∘ₗ bd ℤ X k) (fun φ => ?_) z
  simp only [LinearMap.comp_apply,R, Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
    bd_single,map_sum,map_smul,rho_face]

def deform (h : ConnectedBelow x n) (φ : C(Δ k,X)) : φ.Homotopy (rho h φ) :=
  ⟨⟨fun p => (stages h k).A φ p.2 p.1,by fun_prop⟩,(stages h k).start _,fun _ => rfl⟩

lemma deform_face (h : ConnectedBelow x n) (φ : C(Δ (k+1),X)) (i : Fin (k+1)) :
    Prism.restrict (deform h φ).toContinuousMap i =
      (deform h (φ.comp (face i))).toContinuousMap :=
  ContinuousMap.ext fun p => DFunLike.congr_fun (coherent h k φ i p.2) p.1

def D (h : ConnectedBelow x n) (k : ℕ) : Chain X k →ₗ[ℤ] Chain X (k+1) :=
  Finsupp.linearCombination ℤ fun φ => sweep (deform h φ).toContinuousMap

lemma D_unit (h : ConnectedBelow x n) (φ : C(Δ k,X)) :
    D h k (unitC φ) = sweep (deform h φ).toContinuousMap := by simp [D,unitC]

theorem deformation (h : ConnectedBelow x n) (z : Chain X (k+1)) :
    bd ℤ X (k+1) (D h (k+1) z) + D h k (bd ℤ X k z) = R h (k+1) z - z := by
  refine hom_ext (f := bd ℤ X (k+1) ∘ₗ D h (k+1) + D h k ∘ₗ bd ℤ X k)
    (g := R h (k+1) - LinearMap.id) (fun φ => ?_) z
  have l := sweep_bd (deform h φ)
  simp only [deform_face] at l
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,bd_single,map_sum,map_smul,D_unit,R_unit]
  exact l

lemma difference (h : ConnectedBelow x n) {z : Chain X (k+1)} (e : bd ℤ X k z = 0) :
    bd ℤ X (k+1) (D h (k+1) z) = R h (k+1) z - z := by
  simpa only [e,map_zero,add_zero] using deformation h z
