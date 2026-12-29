import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Absolute
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Point

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Image

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Prism Point Absolute

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- The actual singular cycle of a based simplex. -/
def normalized (x : X) (φ : C(Δ k,X)) : Chain X k := unitC φ - pt x _

lemma bd_normal (x : X) (φ : C(Δ (k+1),X)) :
    bd ℤ X k (normalized x φ) =
      ∑ i : Fin (k+1), (-1:ℤ)^i.val • normalized x (φ.comp (face i)) := by
  simp only [normalized,pt,unitC,map_sub,bd_single,smul_sub,Finset.sum_sub_distrib]
  rfl

lemma norm_const (x : X) (k : ℕ) : normalized x (ContinuousMap.const (Δ k) x) = 0 := sub_self _

lemma closed (f : Disk x (n+1)) : bd ℤ X n (normalized x f.1) = 0 := by
  rw [bd_normal]
  exact Finset.sum_eq_zero fun i _ => by rw [(based_iff _).mp f.2 i,norm_const,smul_zero]

def z (f : Disk x (n+1)) : AZ X n := cycle (closed f)
def image (f : Disk x (n+1)) := project X n (z f)

lemma raw_z (f : Disk x (n+1)) : raw X n (z f) = normalized x f.1 := rfl

lemma z_null (x : X) : z (emptyDisk x (n+1)) = 0 := Subtype.ext (norm_const x _)

lemma image_null (x : X) : image (emptyDisk x (n+1)) = 0 := by
  rw [image,z_null,map_zero]

lemma descends (T : Chart n) (f g : Disk x (n+1)) (h : piClass T f = piClass T g) :
    image f = image g := by
  obtain ⟨b,e⟩ := Prism.relative ((class_iff T g f).mp h.symm)
  refine (project_eq _ _).mpr ⟨b,?_⟩
  rw [e,raw_z,raw_z,normalized,normalized,sub_sub_sub_cancel_right]

/-- Every homotopy class has a representative in the chosen simplex chart. -/
def hurewicz (T : Chart n) (a : π_ n X x) := image (represent T a).choose

lemma on_class (T : Chart n) (f : Disk x (n+1)) :
    hurewicz T (piClass T f) = image f := descends T _ _ (represent T _).choose_spec
