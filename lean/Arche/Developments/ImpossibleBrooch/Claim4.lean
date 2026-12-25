import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.motions.centre.impossible-brooch`, the section
"The middle" with its exercise.

A group of affine maps of the affine space `X` is a subgroup of `X ≃ᵃ[ℝ] X`, and a group of maps that
keep distances is a subgroup of `E ≃ᵢ E`. The product `h * g` is `h` after `g`. The Euclidean plane
is modelled by the complex numbers `ℂ`, with `|z - w|` as the distance.
-/

open Complex

/-- The average of the points `g(X)`, for `g` in a finite list of maps, computed from the origin `O`:
`O + (1/N) ((g_1(X) - O) + ... + (g_N(X) - O))`. -/
noncomputable def average {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {ι : Type*} [Fintype ι] (p : ι → P) (O : P) : P :=
  ((Fintype.card ι : ℝ)⁻¹ • ∑ i, (p i -ᵥ O : V)) +ᵥ O

section
variable {V P ι : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] [Fintype ι] [Nonempty ι]

/-- The average does not depend on the origin: it is the centroid of Mathlib. -/
theorem average_eq_centroid (p : ι → P) (O : P) :
    average (V := V) p O = Finset.univ.centroid ℝ p := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty) O,
    Finset.weightedVSubOfPoint_apply, average, Finset.smul_sum]
  simp [Finset.centroidWeights_apply]

/-- An affine map sends an average to the average of the images. -/
theorem map_average (h : P ≃ᵃ[ℝ] P) (p : ι → P) (O : P) :
    h (average (V := V) p O) = average (V := V) (fun i => h (p i)) O := by
  rw [average_eq_centroid, average_eq_centroid, Finset.centroid_def, Finset.centroid_def]
  exact Finset.map_affineCombination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty) h.toAffineMap

omit [Nonempty ι] in
/-- The average does not depend on the order. -/
theorem average_comp (e : ι ≃ ι) (p : ι → P) (O : P) :
    average (V := V) (fun i => p (e i)) O = average (V := V) p O := by
  unfold average
  rw [Equiv.sum_comp e fun i => (p i -ᵥ O : V)]

end

/-- The solution of the exercise: `h` sends the average of all `g(X)` to the average of all
`h(g(X))`, and these are the same points in another order. -/
theorem fixed_affine {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (H : Subgroup (P ≃ᵃ[ℝ] P)) [Fintype H] (X O : P) (h : P ≃ᵃ[ℝ] P) (hh : h ∈ H) :
    h (average (V := V) (fun g : H => g.val X) O) = average (V := V) (fun g : H => g.val X) O := by
  rw [map_average]
  exact average_comp (Equiv.mulLeft (⟨h, hh⟩ : H)) (fun g : H => g.val X) O

/-- The same for maps that keep distances, because these are affine. -/
theorem fixed_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Subgroup (E ≃ᵢ E)) [Fintype H] (X O : E) (h : E ≃ᵢ E) (hh : h ∈ H) :
    h (average (V := E) (fun g : H => g.val X) O) = average (V := E) (fun g : H => g.val X) O := by
  have h1 := map_average (V := E) h.toRealAffineIsometryEquiv.toAffineEquiv
    (fun g : H => g.val X) O
  simp only [AffineIsometryEquiv.coe_toAffineEquiv,
    IsometryEquiv.coeFn_toRealAffineIsometryEquiv] at h1
  rw [h1]
  exact average_comp (Equiv.mulLeft (⟨h, hh⟩ : H)) (fun g : H => g.val X) O

/-- The turn of the plane about the point `c` by the angle `θ`: `z ↦ c + e^(iθ) (z - c)`. -/
noncomputable def turn (c : ℂ) (θ : ℝ) : ℂ ≃ᵢ ℂ :=
  ((IsometryEquiv.subRight c).trans (rotation (Circle.exp θ)).toIsometryEquiv).trans
    (IsometryEquiv.addLeft c)

theorem turn_apply (c : ℂ) (θ : ℝ) (z : ℂ) : turn c θ z = c + exp (θ * I) * (z - c) := by
  simp [turn, rotation_apply]

/-- A turn that is not the identity leaves only its centre alone. -/
theorem turn_eq_self {c : ℂ} {θ : ℝ} (h : turn c θ ≠ 1) (z : ℂ) : turn c θ z = z ↔ z = c := by
  constructor
  · intro hz
    rw [turn_apply] at hz
    have h1 : (exp (θ * I) - 1) * (z - c) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h1 with h2 | h2
    · refine absurd (IsometryEquiv.ext fun w => ?_) h
      rw [turn_apply, sub_eq_zero.1 h2]
      change c + 1 * (w - c) = w
      ring
    · exact sub_eq_zero.1 h2
  · rintro rfl
    simp [turn_apply]

/-- The claim `m4`. -/
theorem certificate :
    -- the average of the points `g(X)`, `g` in `H`, is the same for each origin `O`, and every map of
    -- the finite group `H` of affine maps leaves it alone
    (∀ (V P : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (H : Subgroup (P ≃ᵃ[ℝ] P))
      [Fintype H] (X : P),
      (∀ O O' : P, average (V := V) (fun g : H => g.val X) O =
        average (V := V) (fun g : H => g.val X) O') ∧
      ∀ O : P, ∀ h ∈ H, h (average (V := V) (fun g : H => g.val X) O) =
        average (V := V) (fun g : H => g.val X) O) ∧
    -- in a vector space it is `(1/N) (g_1(X) + ... + g_N(X))`
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (H : Subgroup (V ≃ᵃ[ℝ] V)) [Fintype H] (X : V),
      ∀ h ∈ H, h ((Fintype.card H : ℝ)⁻¹ • ∑ g : H, g.val X) =
        (Fintype.card H : ℝ)⁻¹ • ∑ g : H, g.val X) ∧
    -- in particular for finite groups of isometries of `ℝⁿ`
    (∀ (n : ℕ) (H : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))) [Fintype H]
      (X : EuclideanSpace ℝ (Fin n)),
      ∀ h ∈ H, h ((Fintype.card H : ℝ)⁻¹ • ∑ g : H, g.val X) =
        (Fintype.card H : ℝ)⁻¹ • ∑ g : H, g.val X) ∧
    -- a turn that is not the identity leaves exactly its centre alone
    (∀ (c : ℂ) (θ : ℝ), turn c θ ≠ 1 → ∀ z, turn c θ z = z ↔ z = c) ∧
    -- two such turns about different centres lie in no finite group of isometries
    (∀ (P Q : ℂ) (θ η : ℝ), P ≠ Q → turn P θ ≠ 1 → turn Q η ≠ 1 →
      ∀ H : Subgroup (ℂ ≃ᵢ ℂ), turn P θ ∈ H → turn Q η ∈ H → ¬ Finite H) := by
  refine ⟨fun V P _ _ _ H _ X => ⟨fun O O' => ?_, fun O h hh => fixed_affine H X O h hh⟩,
    fun V _ _ H _ X h hh => ?_, fun n H _ X h hh => ?_, fun c θ h z => turn_eq_self h z,
    fun P Q θ η hPQ hP hQ H h1 h2 hH => ?_⟩
  · rw [average_eq_centroid, average_eq_centroid]
  · simpa [average] using fixed_affine H X 0 h hh
  · simpa [average] using fixed_isometry H X 0 h hh
  · have := Fintype.ofFinite H
    have e1 := (turn_eq_self hP _).1 (fixed_isometry H 0 0 _ h1)
    have e2 := (turn_eq_self hQ _).1 (fixed_isometry H 0 0 _ h2)
    exact hPQ (e1.symm.trans e2)

end Arche.Developments.ImpossibleBrooch.Claim4
