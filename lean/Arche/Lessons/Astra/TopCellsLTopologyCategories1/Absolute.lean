import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Prism

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Absolute

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Prism

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

lemma empty_zero {z : Chain X (k+1)} (h : z ∈ (within ℤ (∅ : Set X)).S (k+1)) :
    z = 0 := by
  have e : (z.support : Set _) ⊆ {φ : C(Δ (k+1),X) | ∀ t, φ t ∈ (∅ : Set X)} := (Finsupp.mem_supported ℤ _).mp h
  exact Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr
    fun φ m => e m (corner 0))

abbrev AZ (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  Z (Pairs.all (Sing ℤ X)) (within ℤ ∅) (n+1)

def cycle {z : Chain X (k+1)} (e : bd ℤ X k z = 0) : AZ X k :=
  ⟨z,trivial,by
    change bd ℤ X k z ∈ (within ℤ (∅ : Set X)).S k
    rw [e]
    exact Submodule.zero_mem _⟩

def raw (X : Type*) [TopologicalSpace X] (n : ℕ) :
    AZ X n →ₗ[ℤ] Chain X (n+1) := (AZ X n).subtype

lemma abs_bd (z : AZ X (n+1)) : bd ℤ X (n+1) (raw X _ z) = 0 := empty_zero (z := bd ℤ X (n+1) (raw X _ z)) z.2.2

def project (X : Type*) [TopologicalSpace X] (k : ℕ) :
    AZ X k →ₗ[ℤ] HAbs ℤ X k := Submodule.mkQ _

lemma project_surj : Function.Surjective (project X n) :=
  Submodule.mkQ_surjective _

lemma project_eq (z w : AZ X n) :
    project X n z = project X n w ↔
      ∃ b : Chain X (n+2), bd ℤ X (n+1) b = raw X _ z - raw X _ w := by
  rw [show project X n z = cls z.2 from rfl,show project X n w = cls w.2 from rfl,
    cls_eq,mem_B]
  constructor
  · rintro ⟨b,_,q,h,e⟩
    have m := empty_zero (X := X) (k := n) (z := q) h
    subst q
    exact ⟨b,(add_zero (bd ℤ X (n+1) b)).symm.trans e⟩
  · rintro ⟨b,e⟩
    exact ⟨b,trivial,0,Submodule.zero_mem _,(add_zero _).trans e⟩
