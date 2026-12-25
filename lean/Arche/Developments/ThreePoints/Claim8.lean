import Arche.Developments.ThreePoints.Shared
import Arche.Lessons.First.G1Affine.Fixed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Euclidean.Projection

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim8

/-!
Certificate for the claim `m8` of `dev.geo.affine.determined.three-points`, section "Does any point
stay?". The fixed point is found, as in the reading, from the equation `v - L(v) = f(O) - O`; this
is the certificate of `geo.affine.fixed`. The steps are then followed with the distances.
-/

open Filter Topology
open Lessons.First.G1Affine.Frames

/-- The claim `m8`. -/
theorem certificate :
    -- let `f` be an affine map of a finite dimensional real normed space to itself, with a linear
    -- part `L` such that `|L(v)| = r|v|` for all `v`, where `0 ≤ r < 1`
    (∀ (V X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [MetricSpace X] [NormedAddTorsor V X] (f : X → X) (L : V →ₗ[ℝ] V) (r : ℝ),
      HasLinearPart f L → 0 ≤ r → r < 1 → (∀ v, ‖L v‖ = r * ‖v‖) →
        -- then `f` has exactly one fixed point
        (∃! P, f P = P) ∧
        ∀ P, f P = P →
          -- for every `Q` the points `f(f(...f(Q)))` converge to it
          (∀ Q, Tendsto (fun n => f^[n] Q) atTop (𝓝 P)) ∧
          -- and it lies in every non-empty closed set `H` with `f(H)` contained in `H`
          ∀ H : Set X, H.Nonempty → IsClosed H → f '' H ⊆ H → P ∈ H) ∧
    -- in a vector space of finite dimension a linear map with kernel 0 is bijective
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (L : V →ₗ[K] V), LinearMap.ker L = ⊥ → Function.Bijective L) ∧
    -- a shift by a vector other than 0 has no fixed point
    (∀ (V X : Type*) [AddCommGroup V] [AddTorsor V X] (c : V), c ≠ 0 →
      ∀ P : X, c +ᵥ P ≠ P) ∧
    -- the reflection of a real plane in the line through `A` and `B` keeps all points of this line,
    -- and no others
    (∀ (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
      [NormedAddTorsor V X], Module.finrank ℝ V = 2 → ∀ A B : X, A ≠ B →
        ∀ P : X, EuclideanGeometry.reflection line[ℝ, A, B] P = P ↔ P ∈ line[ℝ, A, B]) := by
  refine ⟨?_, fun K V _ _ _ _ L h => ?_, fun V X _ _ c hc P h => hc ?_,
    fun V X _ _ _ _ _ A B _ P => EuclideanGeometry.reflection_eq_self_iff P⟩
  · intro V X _ _ _ _ _ f L r hL h0 h1 hr
    refine ⟨?_, fun P hP => ?_⟩
    · -- `L` makes every shift shorter, except 0
      have hN : Lessons.First.G1Affine.Fixed.fixedVectors L = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
        have h2 : L v = v := hv
        have h3 := hr v
        rw [h2] at h3
        exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
      exact Lessons.First.G1Affine.Fixed.part_a
        { toFun := f, linear := L, map_vadd' := hL } hN
    · have step : ∀ Q, dist (f Q) P = r * dist Q P := by
        intro Q
        have h2 := hL P (Q -ᵥ P)
        rw [vsub_vadd, hP] at h2
        rw [h2, dist_vadd_left, hr, ← dist_eq_norm_vsub]
      have iter : ∀ Q n, dist (f^[n] Q) P = r ^ n * dist Q P := by
        intro Q n
        induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', step, ih, pow_succ]; ring
      have conv : ∀ Q, Tendsto (fun n => f^[n] Q) atTop (𝓝 P) := by
        intro Q
        rw [tendsto_iff_dist_tendsto_zero]
        simp only [iter]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (dist Q P)
      refine ⟨conv, ?_⟩
      rintro H ⟨Q, hQ⟩ hH hf
      have hm : Set.MapsTo f H H := Set.mapsTo_iff_image_subset.2 hf
      exact hH.mem_of_tendsto (conv Q) (Eventually.of_forall fun n => hm.iterate n hQ)
  · have hi := LinearMap.ker_eq_bot.1 h
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  · rwa [← vsub_eq_zero_iff_eq, vadd_vsub] at h

end Arche.Developments.ThreePoints.Claim8
