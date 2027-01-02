import Arche.Lessons.Polytopes.TwoDescriptions

/-! Shadows and cuts of polytopes. -/

open Set
namespace Arche.Lessons.Next.N10Walls.Shadows
open Polytopes.Shared Polytopes.TwoDescriptions

/-- Step 1. An affine map takes a mean of points to the mean of the images with the same weights. -/
lemma mean {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (A : E →ᵃ[ℝ] E') (S : Finset E) (t : E → ℝ) (one : ∑ p ∈ S, t p = 1) :
    A (∑ p ∈ S, t p • p) = ∑ p ∈ S, t p • A p := by
  have split (x : E) : A x = A.linear x + A 0 := by
    simpa using A.map_vadd 0 x
  have each : ∑ p ∈ S, t p • A p = ∑ p ∈ S, (t p • A.linear p + t p • A 0) :=
    Finset.sum_congr rfl fun p _ => by rw [split p, smul_add]
  rw [each, split, Finset.sum_add_distrib, ← Finset.sum_smul, one, one_smul, map_sum]
  simp only [map_smul]

/-- Step 1. The image is the hull of the images of the points. -/
lemma image {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (A : E →ᵃ[ℝ] E') {P : Set E} (h : IsPolytope P) : IsPolytope (A '' P) := by
  classical
  obtain ⟨S, fin, rfl⟩ := h
  obtain ⟨S, rfl⟩ := fin.exists_finset_coe
  refine ⟨A '' S, S.finite_toSet.image A, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, pos, one, rfl⟩ := Finset.mem_convexHull'.mp hx
    rw [mean A S t one]
    exact (convex_convexHull ℝ _).sum_mem pos one
      fun p hp => subset_convexHull ℝ _ (mem_image_of_mem A hp)
  · refine convexHull_min (image_mono (subset_convexHull ℝ _)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht one
    refine ⟨s • x + t • y, convex_convexHull ℝ _ hx hy hs ht one, ?_⟩
    exact Convex.combo_affine_apply one

/-- Step 2. The two lists of inequalities together describe the intersection, and it is bounded. -/
lemma inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q) : IsPolytope (P ∩ Q) := by
  obtain ⟨bd, m, a, b, eP⟩ := (twoDescriptions P).1.mp hP
  obtain ⟨-, k, a', b', eQ⟩ := (twoDescriptions Q).1.mp hQ
  refine (twoDescriptions _).1.mpr ⟨bd.subset inter_subset_left, ?_⟩
  have : P ∩ Q = poly (Sum.elim a a') (Sum.elim b b') := by
    rw [eP, eQ]
    ext x
    exact ⟨fun h i => i.rec h.1 h.2, fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩
  rw [this]
  exact isPolyhedron_poly _ _

/-- geo.walls.shadows.proof. The spaces are any real vector spaces of finite dimension. -/
theorem shadows {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P Q : Set E}
    (hP : IsPolytope P) (hQ : IsPolytope Q) :
    (∀ A : E →ᵃ[ℝ] E', IsPolytope (A '' P)) ∧ IsPolytope (P ∩ Q) :=
  ⟨fun A => image A hP, inter hP hQ⟩

end Arche.Lessons.Next.N10Walls.Shadows
