import Arche.Lessons.First.G1Affine.FlatAverages
import Arche.Lessons.First.G1Between.Hull
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.between.hull.the-dog-is-home`, the table in "Between
many": the flat, the convex hull and the subgroup of a set, from above and from below.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`. `IsFlat K F` says
that `F = P + W` with a point `P` and a subspace `W`, so a flat is not empty. `average univ l P` is
the average of the points `P_i` with the weights `l_i`, and `hull K S` is the set of the averages of
points of `S` with weights at least 0 (from the certificate of `geo.between.hull`).
-/

namespace Arche.Developments.TheDogIsHome.Claim5

open Finset
open Arche.Lessons.First.G1Affine.Averages
open Arche.Lessons.First.G1Affine.FlatAverages (flat IsFlat)
open Arche.Lessons.First.G1Between.Hull (IsConvex hull isConvex_hull subset_hull hull_subset
  average_single)

/-- The set of all averages of finitely many points of `S`, with weights of any sign and sum 1. -/
def averages (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (S : Set X) : Set X :=
  {R | ∃ (n : ℕ) (l : Fin n → K) (P : Fin n → X),
    ∑ i, l i = 1 ∧ (∀ i, P i ∈ S) ∧ R = average univ l P}

/-- The set of all finite products of elements of `S` and of inverses of elements of `S`. The empty
list has the product 1. -/
def products {G : Type*} [Group G] (S : Set G) : Set G :=
  {g | ∃ l : List G, (∀ x ∈ l, x ∈ S ∨ ∃ s ∈ S, x = s⁻¹) ∧ l.prod = g}

section Flats
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem subset_averages (S : Set X) : S ⊆ averages K S := fun P hP =>
  ⟨1, fun _ => 1, fun _ => P, by simp, fun _ => hP,
    (average_single (0 : Fin 1) (fun _ => (1 : K)) rfl fun _ => P).symm⟩

/-- A flat that contains `S` contains the averages of points of `S`. -/
theorem averages_subset {S F : Set X} (hF : IsFlat K F) (hS : S ⊆ F) : averages K S ⊆ F := by
  rintro _ ⟨n, l, P, hl, hP, rfl⟩
  exact hF.averages n l P hl fun i => hS (hP i)

/-- The averages of points of a non-empty set `S` form a flat: for `O` in `S` it is `O + W`, where
`W` is spanned by the vectors `P - O` with `P` in `S`. The point `O` takes the missing weight. -/
theorem isFlat_averages {S : Set X} (hS : S.Nonempty) : IsFlat K (averages K S) := by
  obtain ⟨O, hO⟩ := hS
  let W : Submodule K V := Submodule.span K ((fun P : X => (P -ᵥ O : V)) '' S)
  have hW : IsFlat K (flat O W) := ⟨O, W, rfl⟩
  have hSW : S ⊆ flat O W := fun P hP =>
    ⟨P -ᵥ O, Submodule.subset_span ⟨P, hP, rfl⟩, (vsub_vadd P O).symm⟩
  refine ⟨O, W, (averages_subset hW hSW).antisymm ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨n, l, g, rfl⟩ := Submodule.mem_span_set'.1 hw
  choose P hP hPg using fun i => (g i).2
  have hs : ∑ i, (Fin.cons (1 - ∑ i, l i) l : Fin (n + 1) → K) i = 1 := by
    simp [Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (1 - ∑ i, l i) l, Fin.cons O P, hs, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact hO
    · exact hP i
  · rw [average_eq hs _ O]
    simp [pointFrom, vectorFrom, Fin.sum_univ_succ, ← hPg]

end Flats

/-- The products of elements of `S` and their inverses are the elements of the subgroup that `S`
generates. -/
theorem products_eq {G : Type*} [Group G] (S : Set G) :
    products S = (Subgroup.closure S : Set G) := by
  ext g
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    rcases hl x hx with h | ⟨s, hs, rfl⟩
    · exact Subgroup.subset_closure h
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure hs)
  · intro hg
    rw [SetLike.mem_coe, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, h⟩ := Submonoid.exists_list_of_mem_closure hg
    exact ⟨l, fun x hx => (hl x hx).imp id fun h => ⟨x⁻¹, h, (inv_inv x).symm⟩, h⟩

/-- The claim `m5`. -/
theorem certificate :
    (∀ (K V X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
      [Module K V] [AddTorsor V X] (S : Set X),
      -- the flat through a non-empty set `S`; the intersection is itself a flat
      (S.Nonempty → ⋂₀ {F : Set X | IsFlat K F ∧ S ⊆ F} = averages K S ∧
        IsFlat K (averages K S)) ∧
      -- the convex hull, for every set `S`; the intersection is itself convex
      ⋂₀ {C : Set X | IsConvex K C ∧ S ⊆ C} = hull K S ∧ IsConvex K (hull K S)) ∧
    -- the subgroup made by a subset `S` of a group; the empty product is 1
    ∀ (G : Type*) [Group G] (S : Set G),
      ⋂₀ {T : Set G | ∃ H : Subgroup G, T = H ∧ S ⊆ H} = products S ∧
        (∃ H : Subgroup G, products S = H) ∧ (1 : G) ∈ products S := by
  refine ⟨fun K V X _ _ _ _ _ _ S => ⟨fun hS => ⟨?_, isFlat_averages hS⟩, ?_, isConvex_hull S⟩,
    fun G _ S => ⟨?_, ⟨_, products_eq S⟩, [], by simp, rfl⟩⟩
  · refine (Set.sInter_subset_of_mem
      (show _ ∧ _ from ⟨isFlat_averages hS, subset_averages S⟩)).antisymm
      (Set.subset_sInter fun F hF => averages_subset hF.1 hF.2)
  · exact (Set.sInter_subset_of_mem (show _ ∧ _ from ⟨isConvex_hull S, subset_hull S⟩)).antisymm
      (Set.subset_sInter fun C hC => hull_subset hC.1 hC.2)
  · rw [products_eq]
    refine (Set.sInter_subset_of_mem (show ∃ _, _ from ⟨_, rfl, Subgroup.subset_closure⟩)).antisymm
      (Set.subset_sInter ?_)
    rintro _ ⟨H, rfl, hH⟩
    exact (Subgroup.closure_le H).2 hH

end Arche.Developments.TheDogIsHome.Claim5
