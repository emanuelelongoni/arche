import Arche.Lessons.SimplicialCohomology.Torus
import Arche.Lessons.Singular.Simplicial

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Wedge
open Arche.Lessons.Singular Pairs Chains Space Theta
open Arche.Lessons.SimplicialCohomology Shared CupFormula Universal TorusProducts
open Arche.Lessons.Simplicial.Chains (Complex word)
open scoped ContinuousMap
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [LinearOrder V] (K : Complex V)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev SC (X : Type) [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ ℚ
abbrev Co (X : Type) [TopologicalSpace X] (k : ℕ) := SC X k →ₗ[ℚ] ℚ
def Closed {k} (f : Co X k) := ∀ z, f (bd ℚ X k z) = 0

lemma empty_chain {k : ℕ} {x : SC X (k+1)} (hx : x ∈ (within ℚ (∅ : Set X)).S (k+1)) :
    x = 0 := by
  change x ∈ Finsupp.supported ℚ ℚ {σ : C(Δ (k+1),X) | ∀ t, σ t ∈ (∅ : Set X)} at hx
  ext σ
  exact by_contra fun h => (Finsupp.mem_supported.mp hx (Finsupp.mem_support_iff.mpr h)) (corner 0)

def evalH {k : ℕ} (f : Co X (k+1)) (hf : Closed f) : HAbs ℚ X k →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (f.comp (Z (all (Sing ℚ X)) (within ℚ ∅) (k+1)).subtype) (by
    intro z hz
    obtain ⟨x,_,q,hq,e⟩ := mem_B.mp hz
    change f z.val = 0
    rw [← e,empty_chain hq,add_zero]
    exact hf x)

lemma extendH {k : ℕ} (f : HAbs ℚ X k →ₗ[ℚ] ℚ) :
    ∃ a : Co X (k+1), ∃ h : Closed a, evalH a h = f := by
  let P := Z (all (Sing ℚ X)) (within ℚ ∅) (k+1)
  obtain ⟨a,ha⟩ := LinearMap.exists_extend
    (f.comp ((B (all (Sing ℚ X)) (within ℚ ∅) (k+1)).comap P.subtype).mkQ)
  have value (z : SC X (k+1)) (hz : z ∈ P) : a z = f (cls hz) :=
    LinearMap.congr_fun ha ⟨z,hz⟩
  have h : Closed (X := X) (k := k+1) a := by
    intro z
    have hz : bd ℚ X (k+1) z ∈ P := by
      refine ⟨trivial,?_⟩
      change bd ℚ X k (bd ℚ X (k+1) z) ∈ (within ℚ (∅ : Set X)).S k
      rw [bdd]
      exact Submodule.zero_mem _
    rw [value _ hz,(cls_zero hz).mpr (mem_B.mpr ⟨z,trivial,0,Submodule.zero_mem _,add_zero _⟩),map_zero]
  refine ⟨a,h,LinearMap.ext fun y => ?_⟩
  obtain ⟨z,hz,rfl⟩ := rep y
  exact value z hz

def cp (a b : Co X 2) : Co X 3 := Finsupp.linearCombination ℚ fun σ =>
  a (Finsupp.single (σ.comp (face 2)) 1) * b (Finsupp.single (σ.comp (face 0)) 1)

lemma cp_single (a b : Co X 2) (σ : C(Δ 3,X)) : cp a b (Finsupp.single σ 1) =
    a (Finsupp.single (σ.comp (face 2)) 1) * b (Finsupp.single (σ.comp (face 0)) 1) := by
  simp [cp]

lemma faces (σ : C(Δ 4,X)) (i j : Fin 4) (k l : Fin 3)
    (h : i.succAbove ∘ k.succAbove = j.succAbove ∘ l.succAbove) :
    (σ.comp (face i)).comp (face k) = (σ.comp (face j)).comp (face l) := by
  rw [ContinuousMap.comp_assoc,ContinuousMap.comp_assoc]
  congr 1
  unfold face
  rw [aff_face,aff_face]
  congr 1
  exact congrArg (fun g : Fin 2 → Fin 4 => corner ∘ g) h

lemma cocycle {a : Co X 2} (ha : Closed a) (σ : C(Δ 3,X)) :
    a (Finsupp.single (σ.comp (face 0)) 1) - a (Finsupp.single (σ.comp (face 1)) 1) +
    a (Finsupp.single (σ.comp (face 2)) 1) = 0 := by
  simpa [bd_single,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using ha (Finsupp.single σ 1)
