import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Samples

/-! Match the coordinates, including signs and the short coordinate φ−1, with the definitions used in grp.linear.rotation-groups-of-the-solids. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Names

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Golden Tables Samples


open Arche.Lessons.Linear.RotationGroupsOfSolids

def vertices (S : Set (Fin 3 → ℝ)) : Set Space := WithLp.toLp 2 '' S

def xyz (a : Triple) : Fin 3 → ℝ := ![value a.1,value a.2.1,value a.2.2]

theorem match_vectors {n : ℕ} (x : Fin n → Triple) (S : Set (Fin 3 → ℝ))
    (h : range (fun i => xyz (x i)) = S) :
    range (fun i => vec (x i)) = vertices S := by
  rw [← h,vertices,← range_comp]
  rfl

theorem left3 (i : Fin 3) : Fin.castAdd 3 i = (![0,1,2] : Fin 3 → Fin 6) i := by
  fin_cases i <;> rfl
theorem right3 (i : Fin 3) : Fin.natAdd 3 i = (![3,4,5] : Fin 3 → Fin 6) i := by
  fin_cases i <;> rfl

theorem left6 (i : Fin 6) : Fin.castAdd 6 i = (![0,1,2,3,4,5] : Fin 6 → Fin 12) i := by
  fin_cases i <;> rfl
theorem right6 (i : Fin 6) : Fin.natAdd 6 i = (![6,7,8,9,10,11] : Fin 6 → Fin 12) i := by
  fin_cases i <;> rfl

theorem left10 (i : Fin 10) : Fin.castAdd 10 i = (![0,1,2,3,4,5,6,7,8,9] : Fin 10 → Fin 20) i := by
  fin_cases i <;> rfl
theorem right10 (i : Fin 10) : Fin.natAdd 10 i = (![10,11,12,13,14,15,16,17,18,19] : Fin 10 → Fin 20) i := by
  fin_cases i <;> rfl

theorem antipodes {n : ℕ} (x : Fin (n+n) → Triple) (v : Fin n → Fin 3 → ℝ)
    (pos : ∀ i, xyz (x (Fin.castAdd n i)) = v i)
    (neg : ∀ i, xyz (x (Fin.natAdd n i)) = -v i) :
    range (fun i => vec (x i)) = vertices (both v) := by
  apply match_vectors
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i,(pos i).symm⟩
    | right i => exact .inr ⟨i,(neg i).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,pos i⟩
    · exact ⟨_,neg i⟩

theorem tetra_points : range (fun i => vec (ptsT i)) = vertices tetra := by
  apply match_vectors
  ext y
  simp [mem_range,Fin.exists_fin_succ,ptsT,xyz,value,tetra,eq_comm]

set_option maxHeartbeats 800000 in
theorem oct_points : range (fun i => vec (ptsO i)) = vertices oct := by
  have eq : oct = both e := by
    ext y
    simp [oct,both,mem_range,exists_or,eq_comm]
  rw [eq]
  apply antipodes (n := 3) ptsO e
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;>
      norm_num [xyz,value,ptsO,e,Pi.single_apply,left3]
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;>
      norm_num [xyz,value,ptsO,e,Pi.single_apply,right3]

set_option maxHeartbeats 800000 in
theorem cube_points : range (fun i => vec (ptsC i)) = vertices cube := by
  apply match_vectors
  ext y
  constructor
  · rintro ⟨i,rfl⟩ j
    fin_cases i <;> fin_cases j <;> norm_num [xyz,value,ptsC]
  · intro h
    rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c
    · refine ⟨0,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨7,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨6,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨1,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨5,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨2,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨3,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]
    · refine ⟨4,?_⟩; funext j; fin_cases j <;> norm_num [xyz,value,ptsC,a,b,c]


set_option maxHeartbeats 1500000 in
theorem ico_points : range (fun i => vec (ptsI i)) = vertices ico := by
  unfold ico
  apply antipodes (n := 6) ptsI u
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;> norm_num [xyz,value,ptsI,u,left6]
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;> norm_num [xyz,value,ptsI,u,right6]

set_option maxHeartbeats 3000000 in
theorem dod_points : range (fun i => vec (ptsD i)) = vertices dod := by
  unfold dod
  apply antipodes (n := 10) ptsD w
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;>
      norm_num [xyz,value,ptsD,w,left10] <;> ring
  · intro i
    fin_cases i <;> funext j <;> fin_cases j <;>
      norm_num [xyz,value,ptsD,w,right10] <;> ring

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Names
