import Arche.Lessons.VectorFields.PoincareHopf

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Flat
open Arche.Lessons.VectorFields.Surfaces Arche.Lessons.VectorFields.SelfIntersection Complex
open scoped ComplexConjugate

def corner (i : Bool) : Fin 3 → ℂ := if i then ![1+I,I,0] else ![0,1,1+I]
def pair (s : Bool × Fin 3) := (!s.1,s.2)
def glue (flip : Bool) (s : Bool × Fin 3) (z : ℂ) :=
  if s.2 = 0 then z + (if s.1 then -I else I)
  else if s.2 = 1 then (if flip then conj z + I else z) + (if s.1 then 1 else -1)
  else z

lemma affine (flip : Bool) (s : Bool × Fin 3) (x y : ℂ) (a b : ℝ) (e : a+b = 1) :
    a • glue flip s x + b • glue flip s y = glue flip s (a • x + b • y) := by
  rw [show a = 1-b by linarith]
  unfold glue
  split_ifs <;> simp [Complex.real_smul] <;> ring

lemma boundary (flip : Bool) (s : Bool × Fin 3) :
    (glue flip s (corner s.1 s.2) = corner (pair s).1 (pair s).2 ∧
     glue flip s (corner s.1 (s.2+1)) = corner (pair s).1 ((pair s).2+1)) ∨
    (glue flip s (corner s.1 s.2) = corner (pair s).1 ((pair s).2+1) ∧
     glue flip s (corner s.1 (s.2+1)) = corner (pair s).1 (pair s).2) := by
  obtain ⟨i,k⟩ := s
  cases i <;> fin_cases k <;> cases flip <;>
    norm_num [glue,corner,pair,show (2:Fin 3)+1 = 0 by decide,
      show (1:Fin 3)+1 = 2 by decide,add_comm]

def flat (flip : Bool) : Surface Bool where
  corner := corner
  ccw := by intro i; cases i <;> norm_num [corner,cross]
  pair := pair
  pair_pair := by intro s; simp [pair]
  pair_ne := by rintro ⟨i,k⟩; cases i <;> simp [pair]
  glue := glue flip
  glue_mem := by
    rintro s _ ⟨a,b,ha,hb,e,rfl⟩
    rw [← affine flip s _ _ _ _ e]
    rcases boundary flip s with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]; exact ⟨a,b,ha,hb,e,rfl⟩
    · rw [p,q]; exact ⟨b,a,hb,ha,(add_comm _ _).trans e,add_comm _ _⟩
  glue_dist := by
    intro s x _ y _
    unfold glue
    split_ifs <;> simp [dist_eq_norm, ← map_sub]
  glue_glue := by
    rintro ⟨i,k⟩ x _
    cases i <;> fin_cases k <;> cases flip <;> simp [glue,pair] <;> ring

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Flat
