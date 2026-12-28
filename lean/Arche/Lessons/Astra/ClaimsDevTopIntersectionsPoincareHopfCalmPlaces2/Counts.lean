import Arche.Lessons.VectorFields.PoincareHopf
namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Counts
open Set
noncomputable section
open Arche.Lessons.VectorFields.Surfaces Arche.Lessons.VectorFields.PoincareHopf

variable {ι : Type*} [Fintype ι] {M : Surface ι} [Fintype M.Corner]

theorem eight (f : M.Field) (faces : Fintype.card ι = 8)
    (corners : Fintype.card M.Corner = 2) :
    M.edges = 12 ∧ ∀ r, M.Small r → ∑ p, M.ind f r p = -2 := by
  have e := edges_faces (M := M)
  have h : M.edges = 12 := by omega
  refine ⟨h,fun r hr => ?_⟩
  rw [ind_sum f hr, faces, corners, h]
  norm_num

inductive Kind where
  | source | sink | whirl | pass | ordinary
  deriving DecidableEq
open Kind

def index (k : Kind) : ℝ :=
  (if k = source then 1 else 0) + (if k = sink then 1 else 0) +
    (if k = whirl then 1 else 0) - (if k = pass then 1 else 0)

def count {P : Type*} [Fintype P] (k : P → Kind) (t : Kind) :=
  (Finset.univ.filter fun p => k p = t).card

/-- Work on a triangulation with all zeros at vertices. Extra vertices have
index zero. Only the Euler characteristic of the sphere is used. -/
theorem four (f : M.Field) (sphere : (Fintype.card M.Corner : ℝ) - M.edges + Fintype.card ι = 2)
    (k : M.Corner → Kind) (r : ℝ) (hr : M.Small r)
    (types : ∀ p, M.ind f r p = index (k p))
    (passes : count k pass = 4) (sources : count k source = 3) (sinks : count k sink = 1) :
    count k whirl = 2 := by
  have h := (ind_sum f hr).trans sphere
  have card (t : Kind) : (∑ p, if k p = t then (1:ℝ) else 0) = count k t := by
    rw [← Finset.sum_filter]
    simp [count]
  simp only [types, index, Finset.sum_sub_distrib, Finset.sum_add_distrib, card,
    passes, sources, sinks] at h
  norm_num at h
  have e : (count k whirl : ℝ) = 2 := by linarith
  exact_mod_cast e
end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Counts
