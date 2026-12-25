import Arche.Developments.SevenTrees.Claim5
import Arche.Lessons.First.G1Motions.Quadrilaterals

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.motions.isometry.seven-trees`, stated in the section
"A list with a hole".

The two quadrilaterals lie in the plane of the pairs of numbers, as in the certificate of
`geo.motions.false-sides`. The rest is proved in every Euclidean plane, a Euclidean space `X` with a
direction `V` of dimension 2. The trees 1, ..., 7 have the numbers 0, ..., 6 here.
-/

namespace Arche.Developments.SevenTrees.Claim6

open Module
open Arche.Lessons.First.G1Motions.Bisector
open Arche.Lessons.First.G1Motions.Congruence
open Arche.Lessons.First.G1Motions.Quadrilaterals (pt dist_sq Congruent witness)
open Arche.Lessons.First.G1Affine.Frames (HasDim)
open Arche.Lessons.First.G1Affine.Meet (flat self_mem_flat)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- Two points of the plane with the same distances from three points that are not on a line are
equal: otherwise the three points lie on the mirror between the two, and the reflection in it, which
leaves them alone, is the identity. -/
theorem eq_of_three_dist (hd : HasDim ℝ V 2) {A B C S T : X} (h : ¬ Collinear ℝ {A, B, C})
    (hA : dist S A = dist T A) (hB : dist S B = dist T B) (hC : dist S C = dist T C) : S = T := by
  by_contra hST
  obtain ⟨-, hH, -, hs, -, hfix, hST'⟩ := bisector.1 _ _ hST
  have fix (R : X) (hR : dist S R = dist T R) :
      reflect (T -ᵥ S) (midpoint ℝ S T) R = id R :=
    (hfix R).2 (hH.subset (by rw [Set.mem_ofPred_eq, dist_comm R S, dist_comm R T, hR]))
  have := Claim5.eq_of_three hd h hs isometry_id (fix A hA) (fix B hB) (fix C hC)
  rw [this] at hST'
  exact hST hST'

/-- Isometries send points on a line to points on a line. -/
theorem collinear_image {f : X → X} (hf : Isometry f) {A B C : X} (h : Collinear ℝ {A, B, C}) :
    Collinear ℝ {f A, f B, f C} := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
  refine (collinear_iff_of_mem (p₀ := f A) (by simp)).2
    ⟨hf.affineIsometryOfStrictConvexSpace.linear v, ?_⟩
  have key (R : X) (hR : R ∈ ({A, B, C} : Set X)) :
      ∃ r : ℝ, f R = r • hf.affineIsometryOfStrictConvexSpace.linear v +ᵥ f A := by
    obtain ⟨r, hr⟩ := hv R hR
    refine ⟨r, ?_⟩
    conv_lhs => rw [hr]
    rw [← map_smul]
    exact hf.affineIsometryOfStrictConvexSpace.toAffineMap.map_vadd A (r • v)
  rintro _ (rfl | rfl | rfl)
  exacts [key A (by simp), key B (by simp), key C (by simp)]

/-- Lists of points in the plane, of which three are not on a line: if the distances from these
three agree, an isometry sends one list to the other. -/
theorem exists_isometry (hd : HasDim ℝ V 2) {ι : Type*} {P Q : ι → X} {a b c : ι}
    (hP : ¬ Collinear ℝ {P a, P b, P c})
    (ha : ∀ k, dist (P a) (P k) = dist (Q a) (Q k)) (hb : ∀ k, dist (P b) (P k) = dist (Q b) (Q k))
    (hc : ∀ k, dist (P c) (P k) = dist (Q c) (Q k)) :
    ∃ f : X → X, Isometry f ∧ ∀ k, f (P k) = Q k := by
  have h3 : ∀ i j : Fin 3, dist (P (![a, b, c] i)) (P (![a, b, c] j)) =
      dist (Q (![a, b, c] i)) (Q (![a, b, c] j)) := by
    intro i j
    fin_cases i
    exacts [ha _, hb _, hc _]
  obtain ⟨f, hf, hfP⟩ := exists_product h3
  obtain ⟨g, hg, hgQ⟩ := exists_product fun i j => (h3 i j).symm
  have hQ : ¬ Collinear ℝ {Q a, Q b, Q c} := fun h => hP (by
    have h1 := collinear_image hg.isometry h
    rwa [show g (Q a) = P a from hgQ 0, show g (Q b) = P b from hgQ 1,
      show g (Q c) = P c from hgQ 2] at h1)
  have key (k i : ι) (hi : f (P i) = Q i) (h : dist (P i) (P k) = dist (Q i) (Q k)) :
      dist (f (P k)) (Q i) = dist (Q k) (Q i) := by
    rw [← hi, hf.isometry.dist_eq, dist_comm, h, hi, dist_comm]
  exact ⟨f, hf.isometry, fun k => eq_of_three_dist hd hQ (key k a (hfP 0) (ha k))
    (key k b (hfP 1) (hb k)) (key k c (hfP 2) (hc k))⟩

/-- For two different points `A`, `B` of the plane there is a reflection `s` whose mirror is the
line `AB`, and if `S` has given distances from `A` and `B`, the points with these distances are `S`
and `s(S)`. -/
theorem two_places (hd : HasDim ℝ V 2) {A B : X} (hAB : A ≠ B) :
    ∃ s : X → X, IsReflectionIn s (line[ℝ, A, B] : Set X) ∧
      ∀ S : X, {T | dist T A = dist S A ∧ dist T B = dist S B} = {S, s S} := by
  have := hd.1
  have hv : B -ᵥ A ≠ 0 := vsub_ne_zero.2 hAB.symm
  have hU : finrank ℝ (ℝ ∙ (B -ᵥ A)) + 1 = finrank ℝ V := by
    rw [finrank_span_singleton hv, hd.2]
  have hline : (line[ℝ, A, B] : Set X) = flat A (ℝ ∙ (B -ᵥ A)) := by
    ext R
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq,
      Arche.Lessons.First.G1Affine.Meet.mem_flat, Submodule.mem_span_singleton]
    simp only [AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq, eq_comm (b := R),
      eq_comm (b := R -ᵥ A)]
  obtain ⟨s, hs⟩ := exists_reflection A hU
  refine ⟨s, hline ▸ hs, fun S => Set.ext fun T => ⟨fun ⟨hTA, hTB⟩ => ?_, ?_⟩⟩
  · by_cases hST : S = T
    · exact Or.inl hST.symm
    -- `A` and `B` lie on the mirror between `S` and `T`, so this mirror is the line `AB`
    obtain ⟨-, hH, -, -, -, -, hST'⟩ := bisector.1 _ _ hST
    have hn : T -ᵥ S ≠ 0 := vsub_ne_zero.2 (Ne.symm hST)
    have hA : ⟪T -ᵥ S, A -ᵥ midpoint ℝ S T⟫ = 0 :=
      hH.subset (by rw [Set.mem_ofPred_eq, dist_comm A S, dist_comm A T, hTA])
    have hB : ⟪T -ᵥ S, B -ᵥ midpoint ℝ S T⟫ = 0 :=
      hH.subset (by rw [Set.mem_ofPred_eq, dist_comm B S, dist_comm B T, hTB])
    have hperp : ∀ u ∈ ℝ ∙ (B -ᵥ A), ⟪T -ᵥ S, u⟫ = 0 := by
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [inner_smul_right, ← vsub_sub_vsub_cancel_right B A (midpoint ℝ S T), inner_sub_right,
        hA, hB, sub_zero, mul_zero]
    have h1 : s S = reflect (T -ᵥ S) (midpoint ℝ S T) S := by
      rw [(reflect_eq_of_normal hs hn hperp).2 A (self_mem_flat _ _), reflect, reflect,
        ← vsub_add_vsub_cancel S A (midpoint ℝ S T), inner_add_right, hA, add_zero]
    exact Or.inr (by rw [Set.mem_singleton_iff, h1]; exact hST'.symm)
  · obtain ⟨n, M, hn, hH, rfl⟩ := hs
    have hB : B ∈ flat A (ℝ ∙ (B -ᵥ A)) :=
      Arche.Lessons.First.G1Affine.Meet.mem_flat.2 (Submodule.mem_span_singleton_self _)
    have hfix {R : X} (hR : R ∈ flat A (ℝ ∙ (B -ᵥ A))) :
        dist (reflect n M S) R = dist S R := by
      conv_lhs => rw [← (reflect_eq_iff hn M R).2 (hH ▸ hR)]
      exact (isometry_reflect hn M).dist_eq S R
    rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨hfix (self_mem_flat _ _), hfix hB⟩

/-- The claim `m6`. `X` is a Euclidean plane. -/
theorem certificate (hd : HasDim ℝ V 2) :
    -- the square and the square that was pushed over: all sides are 5, the squares of the diagonals
    -- are 50, 50 and 80, 20, so both diagonals differ, and no isometry sends corner to corner
    ((dist (pt 0 0) (pt 5 0) = 5 ∧ dist (pt 5 0) (pt 5 5) = 5 ∧ dist (pt 5 5) (pt 0 5) = 5 ∧
        dist (pt 0 5) (pt 0 0) = 5) ∧
      (dist (pt 0 0) (pt 5 0) = 5 ∧ dist (pt 5 0) (pt 8 4) = 5 ∧ dist (pt 8 4) (pt 3 4) = 5 ∧
        dist (pt 3 4) (pt 0 0) = 5) ∧
      (dist (pt 0 0) (pt 5 5) ^ 2 = 50 ∧ dist (pt 5 0) (pt 0 5) ^ 2 = 50) ∧
      (dist (pt 0 0) (pt 8 4) ^ 2 = 80 ∧ dist (pt 5 0) (pt 3 4) ^ 2 = 20) ∧
      ¬ Congruent (pt 0 0) (pt 5 0) (pt 5 5) (pt 0 5) (pt 0 0) (pt 5 0) (pt 8 4) (pt 3 4)) ∧
    -- two points with the same distances from three points that are not on a line are equal
    (∀ A B C S T : X, ¬ Collinear ℝ {A, B, C} → dist S A = dist T A → dist S B = dist T B →
      dist S C = dist T C → S = T) ∧
    -- of the 21 pairs of 7 trees, 15 contain one of the first three trees: 3 pairs of these three,
    -- and 3 for each of the other four trees
    ((Finset.univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2).card = 21 ∧
      (Finset.univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ p.1 < 3).card = 15 ∧
      (Finset.univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ p.2 < 3).card = 3 ∧
      ∀ k : Fin 7, 3 ≤ k → (Finset.univ.filter fun i : Fin 7 => i < 3 ∧ i < k).card = 3) ∧
    -- if the first three trees are not on a line and these 15 distances agree, then all agree, and
    -- an isometry sends one list to the other
    (∀ P Q : Fin 7 → X, ¬ Collinear ℝ {P 0, P 1, P 2} →
      (∀ i j, i < j → i < 3 → dist (P i) (P j) = dist (Q i) (Q j)) →
      (∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) ∧
        ∃ f : X → X, Isometry f ∧ ∀ i, f (P i) = Q i) ∧
    -- for `A ≠ B` let `s` be the reflection in the line `AB`: if there is a place `S` with the
    -- distances `a` and `b` from `A` and `B`, all such places are `S` and `s(S)`; so there are at
    -- most two
    ∀ A B : X, A ≠ B →
      (∃ s : X → X, IsReflectionIn s (line[ℝ, A, B] : Set X) ∧
        ∀ (a b : ℝ) (S : X), dist S A = a → dist S B = b →
          {T | dist T A = a ∧ dist T B = b} = {S, s S}) ∧
      ∀ a b : ℝ, {T : X | dist T A = a ∧ dist T B = b}.encard ≤ 2 := by
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := witness
  refine ⟨⟨w1, w2, ⟨w3, ?_⟩, ⟨w4, ?_⟩, w5⟩, fun A B C S T h => eq_of_three_dist hd h,
    by decide, fun P Q hP h => ?_, fun A B hAB => ?_⟩
  · rw [dist_sq]; norm_num
  · rw [dist_sq]; norm_num
  · have h' (i : Fin 7) (hi : i < 3) (k : Fin 7) : dist (P i) (P k) = dist (Q i) (Q k) := by
      rcases lt_trichotomy i k with hik | rfl | hik
      · exact h i k hik hi
      · rw [dist_self, dist_self]
      · rw [dist_comm, h k i hik (hik.trans hi), dist_comm]
    obtain ⟨f, hf, hfP⟩ := exists_isometry hd hP (h' 0 (by decide)) (h' 1 (by decide))
      (h' 2 (by decide))
    exact ⟨fun i j => by rw [← hfP, ← hfP, hf.dist_eq], f, hf, hfP⟩
  · obtain ⟨s, hs, h⟩ := two_places hd hAB
    refine ⟨⟨s, hs, ?_⟩, fun a b => ?_⟩
    · rintro a b S rfl rfl
      exact h S
    · rcases Set.eq_empty_or_nonempty {T : X | dist T A = a ∧ dist T B = b} with h0 | ⟨S, hA, hB⟩
      · rw [h0, Set.encard_empty]; exact bot_le
      · subst hA hB
        rw [h S]; exact (Set.encard_insert_le _ _).trans
          (by rw [Set.encard_singleton, one_add_one_eq_two])

end Arche.Developments.SevenTrees.Claim6
