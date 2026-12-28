import Arche.Lessons.Singular.Simplicial

/-! The two triangles at an oriented edge occurrence and their boundaries. Work over the integers in the exterior chain model of top.simplicial. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NetCycle

open Set Metric Filter Topology
open scoped Classical
open Function Arche.Lessons.Simplicial.Chains
open Arche.Lessons.Singular
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


variable {V Ω : Type} [Fintype V] [LinearOrder V] [Fintype Ω]
variable {K : Arche.Lessons.Simplicial.Chains.Complex V}

/-- One occurrence per incidence of an edge with a face. Left and right
here mean the initial and final corner, in the order of the border. -/
structure Flags (K : Arche.Lessons.Simplicial.Chains.Complex V) (Ω : Type) where
  dim : V → ℕ
  F : Ω → V
  E : Ω → V
  L : Ω → V
  R : Ω → V
  sign : Ω → ℤ
  nz : ∀ i, sign i ≠ 0
  face : ∀ i, dim (F i) = 2
  edge : ∀ i, dim (E i) = 1
  left : ∀ i, dim (L i) = 0
  right : ∀ i, dim (R i) = 0
  ne : ∀ i, L i ≠ R i
  unique : ∀ i j, F i = F j → E i = E j → i = j
  fst : ∀ i, ({F i,L i,E i} : Finset V) ∈ K.faces
  snd : ∀ i, ({F i,R i,E i} : Finset V) ∈ K.faces

namespace Flags
variable (A : Flags K Ω)

def wedge (i : Ω) : Arche.Lessons.Simplicial.Chains.E ℤ V :=
  A.sign i • (word ℤ [A.F i,A.L i,A.E i] - word ℤ [A.F i,A.R i,A.E i])

def base (i : Ω) := A.sign i • (word ℤ [A.L i,A.E i] - word ℤ [A.R i,A.E i])
def spoke (i : Ω) := A.sign i • (vtx ℤ (A.F i) * (vtx ℤ (A.L i) - vtx ℤ (A.R i)))
def chain : Arche.Lessons.Simplicial.Chains.E ℤ V := ∑ i, A.wedge i

lemma bd (i : Ω) : d ℤ (A.wedge i) = A.base i + A.spoke i := by
  simp only [wedge,base,spoke,word,map_smul,map_sub,d_join,d_one,mul_zero,sub_zero]
  simp only [mul_one,mul_sub,smul_sub]
  abel

lemma mem : A.chain ∈ C ℤ K 3 := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (gen ℤ (l := [A.F i,A.L i,A.E i]) (by simpa using A.fst i))
    (gen ℤ (l := [A.F i,A.R i,A.E i]) (by simpa using A.snd i)))

def coeff (i : Ω) : Arche.Lessons.Simplicial.Chains.E ℤ V →ₗ[ℤ] ℤ :=
  (basis ℤ).coord {A.F i,A.L i,A.E i}

lemma flag_eq {i j : Ω} {z : V} (hz : A.dim z = 0)
    (e : ({A.F j,z,A.E j} : Finset V) = {A.F i,A.L i,A.E i}) : i = j ∧ A.L i = z := by
  have f : A.F j ∈ ({A.F i,A.L i,A.E i} : Finset V) := e.subset (by simp)
  have k : A.E j ∈ ({A.F i,A.L i,A.E i} : Finset V) := e.subset (by simp)
  have l : z ∈ ({A.F i,A.L i,A.E i} : Finset V) := e.subset (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at f k l
  have := A.face j
  have := A.face i
  have := A.edge j
  have := A.edge i
  have := A.left i
  exact ⟨A.unique i j (by grind) (by grind),by grind⟩

lemma off {i j : Ω} {z : V} (hz : A.dim z = 0) (h : ¬ (i = j ∧ A.L i = z)) :
    A.coeff i (word ℤ [A.F j,z,A.E j]) = 0 := by
  have ne : ({A.F j,z,A.E j} : Finset V) ≠ {A.F i,A.L i,A.E i} := fun e => h (A.flag_eq hz e)
  have same : A.coeff i (basis ℤ ({A.F j,z,A.E j} : Finset V)) = 0 := by
    simp [coeff,Module.Basis.coord_apply,ne]
  have no : [A.F j,z,A.E j].Nodup := by
    have := A.face j
    have := A.edge j
    simp; grind
  rcases oriented ℤ no with e|e <;> simp only [e,map_neg] <;> simpa using same

lemma nonzero [Nonempty Ω] : A.chain ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty Ω›
  have self : A.coeff i (basis ℤ ({A.F i,A.L i,A.E i} : Finset V)) = 1 := by
    simp [coeff,Module.Basis.coord_apply]
  have no : [A.F i,A.L i,A.E i].Nodup := by
    have := A.face i
    have := A.edge i
    have := A.left i
    simp; grind
  have a : A.coeff i (word ℤ [A.F i,A.L i,A.E i]) ≠ 0 := by
    rcases oriented ℤ no with e|e <;> rw [e] <;>
      simp [self]
  intro zero
  have h := congrArg (A.coeff i) zero
  rw [chain,map_sum,Finset.sum_eq_single i,map_zero] at h
  · rw [wedge,map_smul,map_sub,A.off (A.right i) (fun u => A.ne i u.2),sub_zero,smul_eq_mul] at h
    exact mul_ne_zero (A.nz i) a h
  · intro j _ ne
    rw [wedge,map_smul,map_sub,A.off (A.left j) (fun h => ne h.1.symm),
      A.off (A.right j) (fun h => ne h.1.symm),sub_zero,smul_zero]
  · simp

open Arche.Lessons.Simplicial.Boundary Arche.Lessons.Singular.Space

lemma cycle (sw : Ω → Ω) (inv : Involutive sw) (apart : ∀ i, sw i ≠ i)
    (rev : ∀ i, A.base i + A.base (sw i) = 0)
    (loop : ∑ i, A.spoke i = 0) : A.chain ∈ Z ℤ K false 3 := by
  refine ⟨A.mem,LinearMap.mem_ker.mpr ?_⟩
  have b : ∑ i, A.base i = 0 :=
    Finset.sum_involution (fun i _ => sw i) (fun i _ => rev i) (fun i _ _ => apart i)
      (fun _ _ => Finset.mem_univ _) (fun i _ => inv i)
  simp only [chain,diff,show (1:ℕ) < 3 by decide,or_true,ite_true,map_sum,A.bd,
    Finset.sum_add_distrib,b,loop,add_zero]

theorem survives [Nonempty Ω] (cyc : A.chain ∈ Z ℤ K false 3)
    (dim : ∀ s ∈ K.faces, s.card ≤ 3) : Nontrivial (H ℤ K false 3) := by
  have higher : C ℤ K 4 = ⊥ := by
    rw [← span_faces]
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact False.elim (by have := dim s.val s.2.1; have := s.2.2; omega)
  refine ⟨cls ⟨_,cyc⟩,0,fun h => ?_⟩
  have e := (zeroClass _).mp h
  rw [B,higher,Submodule.map_bot,Submodule.mem_bot] at e
  exact A.nonzero e

theorem homology {S : Type} [TopologicalSpace S] [Nonempty Ω]
    (cyc : A.chain ∈ Z ℤ K false 3) (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    (h : sp K ≃ₜ S) : Nontrivial (Chains.HAbs ℤ S 2) := by
  let := A.survives cyc dim
  let e := (Simplicial.partA_abs (R := ℤ) K 2).choose.trans
    (LinearEquiv.ofBijective _ (Homotopy.partB (R := ℤ) h.toHomotopyEquiv 2))
  exact e.injective.nontrivial
end Flags

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NetCycle
