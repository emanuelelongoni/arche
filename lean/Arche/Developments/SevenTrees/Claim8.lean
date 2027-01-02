import Arche.Lessons.First.G1Affine.Averages
import Mathlib.Analysis.Convex.StrictConvexBetween

set_option autoImplicit false

namespace Arche.Developments.SevenTrees.Claim8

/-!
Certificate for the claim `m8` of `dev.geo.motions.isometry.seven-trees`, the sentence in the table
after "The length of an error": the proof by the points between is good for other lengths, too, if
every other point is a detour.

A space `X` of points with any length on its vectors is given by `[NormedAddCommGroup V]
[NormedSpace ℝ V] [MetricSpace X] [NormedAddTorsor V X]`. There is no inner product, and the dimension
is arbitrary. The proof is the one of the section "No detours".
-/

open Arche.Lessons.First.G1Affine.Averages (IsAffine isAffine_of_origin)

section
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- The point `(1 - t) P + t Q`, that is, `P + t (Q - P)`. -/
def point (t : ℝ) (P Q : X) : X := (t • (Q -ᵥ P : V)) +ᵥ P

variable (V X) in
/-- Every point that is not between `P` and `Q` is a detour: if the way from `P` to `Q` by `S` is as
long as the distance of `P` and `Q`, then `S` is a point `(1 - t) P + t Q` with `0 ≤ t ≤ 1`. -/
def OthersAreDetours : Prop :=
  ∀ P S Q : X, dist P S + dist S Q = dist P Q → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ S = point (V := V) t P Q

theorem point_swap (t : ℝ) (P Q : X) : point (V := V) t P Q = point (V := V) (1 - t) Q P := by
  rw [point, point, eq_vadd_iff_vsub_eq, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev Q P]
  module

/-- The two distances of the point between. -/
theorem dist_point {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (P Q : X) :
    dist P (point (V := V) t P Q) = t * dist P Q ∧
      dist (point (V := V) t P Q) Q = (1 - t) * dist P Q := by
  constructor
  · rw [point, dist_comm, dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg h0,
      dist_comm P Q, dist_eq_norm_vsub V Q P]
  · rw [point_swap, point, dist_eq_norm_vsub V, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 h1), dist_eq_norm_vsub V P Q]

/-- Two distances are enough to find a point between. -/
theorem eq_point (H : OthersAreDetours V X) {t : ℝ} {P Q S : X}
    (hP : dist P S = t * dist P Q) (hQ : dist S Q = (1 - t) * dist P Q) :
    S = point (V := V) t P Q := by
  obtain ⟨s, s0, s1, rfl⟩ := H P S Q (by rw [hP, hQ]; ring)
  rcases eq_or_ne P Q with rfl | hne
  · simp [point]
  · rw [(dist_point s0 s1 P Q).1] at hP
    rw [mul_right_cancel₀ (dist_ne_zero.2 hne) hP]

/-- Every other point is a detour exactly if the length is strictly convex. -/
theorem strictConvex_iff : StrictConvexSpace ℝ V ↔ OthersAreDetours V X := by
  constructor
  · intro _ P S Q h
    obtain ⟨t, ht, e⟩ := dist_add_dist_eq_iff.1 h
    exact ⟨t, ht.1, ht.2, by rw [← e, AffineMap.lineMap_apply, point]⟩
  · intro H
    refine StrictConvexSpace.of_norm_add fun x y hx hy hxy => ?_
    obtain ⟨O⟩ : Nonempty X := inferInstance
    obtain ⟨t, t0, -, e⟩ := H O (x +ᵥ O) ((x + y) +ᵥ O) (by
      rw [dist_eq_norm_vsub' V, dist_eq_norm_vsub' V, dist_eq_norm_vsub' V, vadd_vsub, vadd_vsub,
        vadd_vsub_vadd_cancel_right, add_sub_cancel_left, hx, hy, hxy]
      norm_num)
    rw [point, vadd_vsub] at e
    have e := vadd_right_cancel O e
    have ht := congrArg norm e
    rw [norm_smul, hx, hxy, Real.norm_of_nonneg t0] at ht
    obtain rfl : t = 1 / 2 := by linarith
    have : y = x := by
      calc y = (2 : ℝ) • ((1 / 2 : ℝ) • (x + y)) - x := by module
        _ = x := by rw [← e]; module
    rw [this]

end

section
variable {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X] [NormedAddCommGroup W] [NormedSpace ℝ W] [MetricSpace Y]
  [NormedAddTorsor W Y]

/-- `f` has no choice between two points. -/
theorem map_between (H : OthersAreDetours W Y) {f : X → Y}
    (hf : ∀ P Q, dist (f P) (f Q) = dist P Q) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (P Q : X) :
    f (point (V := V) t P Q) = point (V := W) t (f P) (f Q) := by
  obtain ⟨hP, hQ⟩ := dist_point (V := V) h0 h1 P Q
  exact eq_point H (by rw [hf, hf, hP]) (by rw [hf, hf, hQ])

/-- Beyond `Q` the roles are exchanged. -/
theorem map_beyond (H : OthersAreDetours W Y) {f : X → Y}
    (hf : ∀ P Q, dist (f P) (f Q) = dist P Q) {t : ℝ} (ht : 1 < t) (P Q : X) :
    f (point (V := V) t P Q) = point (V := W) t (f P) (f Q) := by
  have h0 : t ≠ 0 := by linarith
  have h1 := map_between (V := V) H hf (t := t⁻¹) (by positivity) (inv_le_one_of_one_le₀ ht.le) P
    (point (V := V) t P Q)
  have h2 : point (V := V) t⁻¹ P (point (V := V) t P Q) = Q := by
    rw [point, point, vadd_vsub, inv_smul_smul₀ h0, vsub_vadd]
  rw [h2] at h1
  rw [h1]
  simp only [point, vadd_vsub, smul_inv_smul₀ h0, vsub_vadd]

theorem map_point (H : OthersAreDetours W Y) {f : X → Y}
    (hf : ∀ P Q, dist (f P) (f Q) = dist P Q) (t : ℝ) (P Q : X) :
    f (point (V := V) t P Q) = point (V := W) t (f P) (f Q) := by
  rcases lt_or_ge 1 t with h | h1
  · exact map_beyond H hf h P Q
  rcases lt_or_ge t 0 with h | h0
  · rw [point_swap, map_beyond H hf (by linarith) Q P, ← point_swap]
  · exact map_between H hf h0 h1 P Q

/-- A map that respects the averages of two points is affine. -/
theorem affine (H : OthersAreDetours W Y) {f : X → Y}
    (hf : ∀ P Q, dist (f P) (f Q) = dist P Q) : IsAffine (V := V) (W := W) ℝ f := by
  obtain ⟨O⟩ : Nonempty X := inferInstance
  have smul : ∀ (a : ℝ) (v : V), f ((a • v) +ᵥ O) -ᵥ f O = a • (f (v +ᵥ O) -ᵥ f O) := by
    intro a v
    have h := map_point (V := V) H hf a O (v +ᵥ O)
    rw [point, point, vadd_vsub] at h
    rw [h, vadd_vsub]
  refine isAffine_of_origin O (fun v w => ?_) smul
  -- `O + v + w` is halfway between `O + 2 v` and `O + 2 w`
  have h := map_point (V := V) H hf (1 / 2) (((2 : ℝ) • v) +ᵥ O) (((2 : ℝ) • w) +ᵥ O)
  have e : point (V := V) (1 / 2) (((2 : ℝ) • v) +ᵥ O) (((2 : ℝ) • w) +ᵥ O) = (v + w) +ᵥ O := by
    rw [point, vadd_vsub_vadd_cancel_right, vadd_vadd]
    congr 1; module
  rw [e, point] at h
  rw [h, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right _ _ (f O), smul, smul]
  module

end

/-- The claim `m8`. -/
theorem certificate {V W X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MetricSpace Y] [NormedAddTorsor W Y] :
    -- in `Y` every other point is a detour exactly if the length is strictly convex
    (StrictConvexSpace ℝ W ↔ OthersAreDetours W Y) ∧
    (OthersAreDetours W Y →
      -- then for `0 ≤ t ≤ 1` the point `(1 - t) P + t Q` is the only one with its two distances
      (∀ (t : ℝ) (P Q S : Y), 0 ≤ t → t ≤ 1 →
        ((dist P S = t * dist P Q ∧ dist S Q = (1 - t) * dist P Q) ↔
          S = (t • (Q -ᵥ P : W)) +ᵥ P)) ∧
      -- and every map from `X` to `Y` that keeps all distances
      ∀ f : X → Y, (∀ P Q : X, dist (f P) (f Q) = dist P Q) →
        -- respects the averages of two points,
        (∀ (t : ℝ) (P Q : X),
          f ((t • (Q -ᵥ P : V)) +ᵥ P) = (t • (f Q -ᵥ f P : W)) +ᵥ f P) ∧
        -- and is affine, with a linear part that keeps lengths
        ∃ L : V →ₗ[ℝ] W, (∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) ∧ ∀ v, ‖L v‖ = ‖v‖) := by
  refine ⟨strictConvex_iff, fun H => ⟨fun t P Q S h0 h1 => ⟨fun h => eq_point H h.1 h.2, ?_⟩,
    fun f hf => ⟨map_point H hf, ?_⟩⟩⟩
  · rintro rfl
    exact dist_point h0 h1 P Q
  · obtain ⟨L, hL⟩ := affine (V := V) H hf
    obtain ⟨O⟩ : Nonempty X := inferInstance
    refine ⟨L, hL, fun v => ?_⟩
    have h := hf (v +ᵥ O) O
    rwa [hL, dist_eq_norm_vsub W, dist_eq_norm_vsub V, vadd_vsub, vadd_vsub] at h

end Arche.Developments.SevenTrees.Claim8
