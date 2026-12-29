import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Image
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Signs

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.ReadCycle

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Straighten Prism Deform Point Absolute Image AddPieces Signs

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable [PathConnectedSpace X] (h : ConnectedBelow x (n+1)) (T : Chart (n+1))

def basedEnd (h : ConnectedBelow x (n+1)) (φ : C(Δ (n+2),X)) : Disk x (n+2) :=
  ⟨rho h φ,(good_iff _).mp (rho_good h φ)⟩

lemma unchanged (h : ConnectedBelow x (n+1)) (f : Disk x (n+2)) :
    basedEnd h f.1 = f := Subtype.ext (rho_id h ((good_iff _).mpr f.2))

/-- The linear extension of the simplex class on the straightened chains. -/
def read (h : ConnectedBelow x (n+1)) (T : Chart (n+1)) :
    Chain X (n+2) →ₗ[ℤ] A n X x :=
  Finsupp.linearCombination ℤ fun φ => symb T (basedEnd h φ)

lemma read_unit (φ : C(Δ (n+2),X)) :
    read h T (unitC φ) = symb T (basedEnd h φ) := by simp [read,unitC]

lemma read_norm (f : Disk x (n+2)) :
    read h T (normalized x f.1) = symb T f := by
  change read h T (unitC f.1 - unitC (emptyDisk x (n+2)).1) = _
  rw [map_sub,read_unit,read_unit,unchanged,unchanged,symb_null,sub_zero]

lemma read_boundary (b : Chain X (n+3)) :
    read h T (bd ℤ X (n+2) b) = 0 := by
  refine hom_ext (f := read h T ∘ₗ bd ℤ X (n+2)) (g := 0) (fun τ => ?_) b
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,bd_single,map_sum,map_smul,read_unit]
  exact alternating T (rho h τ) (fun i => basedEnd h (τ.comp (face i))) (rho_face h τ)

def q (h : ConnectedBelow x (n+1)) (T : Chart (n+1)) :
    HAbs ℤ X (n+1) →ₗ[ℤ] A n X x := by
  refine Submodule.liftQ _ (read h T ∘ₗ raw X (n+1)) ?_
  intro y m
  have e : project X _ y = project X _ 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr m |>.trans (map_zero _).symm
  obtain ⟨b,hb⟩ := (project_eq _ _).mp e
  rw [map_zero,sub_zero] at hb
  change read h T (raw X _ y) = 0
  rw [← hb,read_boundary]

lemma q_on (y : AZ X (n+1)) : q h T (project X _ y) = read h T (raw X _ y) := rfl

lemma q_image (f : Disk x (n+2)) : q h T (Image.image f) = symb T f := by
  rw [Image.image,q_on,raw_z,read_norm]

theorem left (a : π_ (n+1) X x) : q h T (hurewicz T a) = ab a := by
  obtain ⟨f,rfl⟩ := represent T a
  rw [on_class,q_image]
  rfl
