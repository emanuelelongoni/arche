import Arche.Lessons.First.G1Between.Hull

set_option autoImplicit false

/-!
Certificate for `geo.between.images.proof`: affine maps send segments to segments, convex sets to
convex sets and hulls to hulls. Segments, convex sets and hulls are those of the file `Hull`, and
`IsAffine K f` says that `f (P + v) = f P + L v` for a linear map `L`.
-/

namespace Arche.Lessons.First.G1Between.Images

open Finset
open Arche.Lessons.First.G1Affine.Averages Hull

variable {K V W X Y : Type*} [Field K] [LinearOrder K]
  [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup W] [Module K W] [AddTorsor W Y]

omit [LinearOrder K] in
/-- `f((1 - t) P + t Q) = (1 - t) f(P) + t f(Q)`, because `f` respects averages. -/
theorem map_two {f : X → Y} (hf : IsAffine K f) (P Q : X) (t : K) :
    f (average univ ![1 - t, t] ![P, Q]) = average univ ![1 - t, t] ![f P, f Q] := by
  rw [hf.respects 2 _ _ (by simp [Fin.sum_univ_two])]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Step 1, part (a): `f([P, Q]) = [f(P), f(Q)]`. -/
theorem image_seg {f : X → Y} (hf : IsAffine K f) (P Q : X) :
    f '' seg K P Q = seg K (f P) (f Q) := by
  ext R
  rw [mem_seg]
  constructor
  · rintro ⟨_, hS, rfl⟩
    obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 hS
    exact ⟨t, h0, h1, map_two hf P Q t⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨_, mem_seg.2 ⟨t, h0, h1, rfl⟩, map_two hf P Q t⟩

/-- Step 2, the first half of (b): the image of a convex set is convex. -/
theorem isConvex_image {f : X → Y} (hf : IsAffine K f) {C : Set X} (hC : IsConvex K C) :
    IsConvex K (f '' C) := by
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  rw [← image_seg hf]
  exact Set.image_mono (hC P hP Q hQ)

/-- Step 2, the second half of (b): the inverse image of a convex set is convex. -/
theorem isConvex_preimage {f : X → Y} (hf : IsAffine K f) {D : Set Y} (hD : IsConvex K D) :
    IsConvex K (f ⁻¹' D) := by
  intro P hP Q hQ
  rw [← Set.image_subset_iff, image_seg hf]
  exact hD _ hP _ hQ

/-- Step 3, part (c): both sides consist of the points `f(∑ l_i P_i) = ∑ l_i f(P_i)`. -/
theorem image_hull {f : X → Y} (hf : IsAffine K f) (S : Set X) :
    f '' hull K S = hull K (f '' S) := by
  ext R
  constructor
  · rintro ⟨_, ⟨n, l, P, h0, h1, hP, rfl⟩, rfl⟩
    exact ⟨n, l, fun i => f (P i), h0, h1, fun i => ⟨P i, hP i, rfl⟩, hf.respects n l P h1⟩
  · rintro ⟨n, l, Q, h0, h1, hQ, rfl⟩
    -- each `Q_i` is the image of a point `P_i` of `S`
    choose P hP hPQ using hQ
    refine ⟨average univ l P, ⟨n, l, P, h0, h1, hP, rfl⟩, ?_⟩
    rw [hf.respects n l P h1]
    simp only [hPQ]

/-- Certifies `geo.between.images.proof`, parts (a), (b) and (c). -/
theorem certificate [IsStrictOrderedRing K] (f : X → Y) (hf : IsAffine K f) :
    (∀ P Q : X, f '' seg K P Q = seg K (f P) (f Q)) ∧
    ((∀ C : Set X, IsConvex K C → IsConvex K (f '' C)) ∧
      ∀ D : Set Y, IsConvex K D → IsConvex K (f ⁻¹' D)) ∧
    ∀ S : Set X, f '' hull K S = hull K (f '' S) :=
  ⟨image_seg hf, ⟨fun _ => isConvex_image hf, fun _ => isConvex_preimage hf⟩, image_hull hf⟩

end Arche.Lessons.First.G1Between.Images
