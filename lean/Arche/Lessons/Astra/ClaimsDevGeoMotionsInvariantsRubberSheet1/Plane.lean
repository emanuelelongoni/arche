import Arche.Developments.ThreePoints.Claim6
import Mathlib.Analysis.Complex.Basic

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Plane

/-- Translate to the origin, scale and rotate by the complex quotient, then translate back. -/
private theorem matchPair {P Q S T : ℂ} (h : P ≠ Q) (k : S ≠ T) :
    ∃ f : ℂ → ℂ, Function.Bijective f ∧ f P = S ∧ f Q = T ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (f x) (f y) = r * dist x y := by
  let c := (T - S) / (Q - P)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr k.symm) (sub_ne_zero.mpr h.symm)
  refine ⟨fun z => S + c * (z - P), ?_, by simp, ?_, ‖c‖, norm_pos_iff.mpr hc, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun w => (w - S) / c + P, ?_, ?_⟩
    · intro z
      simp [hc]
    · intro w
      simp only [add_sub_cancel_right]
      rw [mul_div_cancel₀ _ hc]
      ring
  · change S + c * (Q - P) = T
    rw [show c * (Q - P) = T - S from div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
    ring
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
    congr 1
    ring

/-- m4 in the Euclidean plane ℂ, including coincident points in the isometry case. -/
theorem distances (P Q S T : ℂ) :
    (dist P Q = dist S T → ∃ f : ℂ → ℂ, Function.Bijective f ∧ Isometry f ∧
      f P = S ∧ f Q = T) ∧
    (P ≠ Q → S ≠ T → ∃ f : ℂ → ℂ, Function.Bijective f ∧ f P = S ∧ f Q = T ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (f x) (f y) = r * dist x y) := by
  refine ⟨?_, matchPair⟩
  intro e
  by_cases h : P = Q
  · subst Q
    have k : S = T := dist_eq_zero.mp (by simpa using e.symm)
    subst T
    refine ⟨fun z => z + (S - P), (Equiv.addRight (S - P)).bijective,
      Isometry.of_dist_eq (fun x y => dist_add_right x y _), ?_, ?_⟩ <;> ring
  have k : S ≠ T := dist_pos.mp (e ▸ dist_pos.mpr h)
  obtain ⟨f, hb, hp, hq, r, -, hr⟩ := matchPair h k
  have he := hr P Q
  rw [hp, hq, ← e] at he
  have hr1 : r = 1 := mul_right_cancel₀ (dist_pos.mpr h).ne' (he.symm.trans (one_mul _).symm)
  exact ⟨f, hb, Isometry.of_dist_eq (fun x y => by rw [hr, hr1, one_mul]), hp, hq⟩

open Arche.Developments.PointsWithoutOrigin.Claim4 (OnOneLine)
open Arche.Developments.ThreePoints.Claim6
open Arche.Lessons.First.G1Affine.Frames (IsAffine)

noncomputable def centre (A B C : ℝ × ℝ) := (1 / 3 : ℝ) • (A + B + C)

private theorem mapCentre {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAffine ℝ f) (A B C : ℝ × ℝ) :
    f (centre A B C) = centre (f A) (f B) (f C) := by
  obtain ⟨L, hL⟩ := hf
  have e : ∀ x, f x = L x + f 0 := fun x => by simpa using hL 0 x
  rw [e, centre, map_smul, map_add, map_add, centre, e A, e B, e C]
  module

/-- In the reference equilateral triangle the reflection interchanges two
corners. It therefore fixes the mean, putting it on the mirror median.
Transport this incidence by the invertible map of ordered triangles. -/
private theorem firstMedian {A B C : ℝ × ℝ} (h : ¬ OnOneLine ℝ A B C) :
    centre A B C ∈ median A B C := by
  have h0 : centre A₀ B₀ C₀ ∈ median A₀ B₀ C₀ := by
    rw [← fixed_iff, mapCentre flip_affine, flip_corners.1, flip_corners.2.1, flip_corners.2.2]
    simp only [centre, add_right_comm A₀ C₀ B₀]
  obtain ⟨f, ⟨⟨hf, -⟩, rfl, rfl, rfl⟩, -⟩ := unique_map (by simp) triangle₀ h
  rw [← image_median hf, ← mapCentre hf]
  exact Set.mem_image_of_mem f h0

private theorem cycle {A B C : ℝ × ℝ} (h : ¬ OnOneLine ℝ A B C) :
    ¬ OnOneLine ℝ B C A := by
  rintro ⟨P, v, b, c, a⟩
  exact h ⟨P, v, a, b, c⟩

/-- m5. Apply the same reflection and transport argument in each ordering. -/
theorem mediansAtMean {A B C : ℝ × ℝ} (h : ¬ OnOneLine ℝ A B C) :
    centre A B C ∈ median A B C ∧ centre A B C ∈ median B C A ∧
      centre A B C ∈ median C A B := by
  refine ⟨firstMedian h, ?_, ?_⟩
  · rw [show centre A B C = centre B C A by unfold centre; module]
    exact firstMedian (cycle h)
  · rw [show centre A B C = centre C A B by unfold centre; module]
    exact firstMedian (cycle (cycle h))

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Plane
