import Arche.Lessons.First.G1Affine.Frames
import Arche.Lessons.First.G1Between.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.between.hull.the-dog-is-home`, stated in the section
"Between two points", in the prose after the box.

Segments and convex sets are those of `Arche.Lessons.First.G1Between.Hull`, and `flat Q U` is the
flat through `Q` with the direction `U`. An affine space with the direction `V` is Mathlib's
`AddTorsor V X`.
-/

namespace Arche.Developments.TheDogIsHome.Claim1

open Arche.Lessons.First.G1Affine.Frames (flat)
open Arche.Lessons.First.G1Between.Hull

/-- The two laws of the box. A field with a total order in which they hold is an ordered field: one
may add a number on both sides of `a < b`, and the product of two positive numbers is positive. -/
def OrderLaws (K : Type*) [Field K] [LinearOrder K] : Prop :=
  (∀ a b c : K, a < b → a + c < b + c) ∧ ∀ a b : K, 0 < a → 0 < b → 0 < a * b

/-- In an ordered field every square is at least 0: `a * a = (-a) * (-a)`, and one of `a` and `-a`
is positive if `a` is not 0. -/
theorem square_nonneg {K : Type*} [Field K] [LinearOrder K] (h : OrderLaws K) (a : K) :
    0 ≤ a * a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h1 : 0 < -a := by simpa using h.1 a 0 (-a) ha
    simpa using (h.2 _ _ h1 h1).le
  · simp
  · exact (h.2 _ _ ha ha).le

/-- `1 = 1 * 1` is a square and not 0. -/
theorem zero_lt_one' {K : Type*} [Field K] [LinearOrder K] (h : OrderLaws K) : (0 : K) < 1 :=
  lt_of_le_of_ne (by simpa using square_nonneg h 1) zero_ne_one

theorem neg_one_lt_zero {K : Type*} [Field K] [LinearOrder K] (h : OrderLaws K) : (-1 : K) < 0 := by
  simpa using h.1 0 1 (-1) (zero_lt_one' h)

/-- The two laws say the same as Mathlib's `IsStrictOrderedRing`, used in the other certificates. -/
theorem orderLaws_iff (K : Type*) [Field K] [LinearOrder K] :
    OrderLaws K ↔ IsStrictOrderedRing K := by
  constructor
  · intro h
    have : IsOrderedAddMonoid K :=
      { add_le_add_left := fun a b hab c => by
          rcases hab.eq_or_lt with rfl | hab
          · exact le_rfl
          · exact (h.1 a b c hab).le }
    have : ZeroLEOneClass K := ⟨(zero_lt_one' h).le⟩
    exact IsStrictOrderedRing.of_mul_pos h.2
  · intro h
    exact ⟨fun a b c hab => by linarith, fun a b => mul_pos⟩

/-- In the complex numbers `-1` is a square. -/
theorem complex_no_order : ¬ ∃ _ : LinearOrder ℂ, OrderLaws ℂ := by
  rintro ⟨_, h⟩
  have h1 := square_nonneg h Complex.I
  rw [Complex.I_mul_I] at h1
  exact absurd (neg_one_lt_zero h) h1.not_gt

/-- `P + t (Q - P)` is in every flat that contains `P` and `Q`. -/
theorem isConvex_flat {K V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] (O : X) (U : Submodule K V) : IsConvex K (flat O U) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ _ ⟨t, -, rfl⟩
  refine ⟨t • (w - u) + u, U.add_mem (U.smul_mem t (U.sub_mem hw hu)) hu, ?_⟩
  simp [AffineMap.lineMap_apply, vadd_vadd]

/-- Two points of the intersection lie in each of the sets, and so does the segment. -/
theorem isConvex_sInter {K V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] {F : Set (Set X)} (h : ∀ C ∈ F, IsConvex K C) : IsConvex K (⋂₀ F) :=
  fun P hP Q hQ _ hR C hC => h C hC P (hP C hC) Q (hQ C hC) hR

/-- The point 0 lies between a point with the distance 1 from 0 and the opposite point. -/
theorem ring_not_convex :
    ¬ IsConvex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  intro h
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP : ‖P‖ = 1 := by simp [P]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ seg ℝ P (-P) := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have h1 := (h P (by simp [hP]) (-P) (by simp [hP]) h0).1
  rw [norm_zero] at h1
  exact absurd h1 (by norm_num)

/-- The claim `m1`. -/
theorem certificate :
    -- in an ordered field every square is at least 0, `1 > 0` and `-1 < 0`
    (∀ (K : Type*) [Field K] [LinearOrder K], OrderLaws K →
      (∀ a : K, 0 ≤ a ^ 2) ∧ (0 : K) < 1 ∧ (-1 : K) < 0) ∧
    -- no order makes the complex numbers an ordered field
    (¬ ∃ _ : LinearOrder ℂ, OrderLaws ℂ) ∧
    -- in an affine space over an ordered field
    (∀ (K V X : Type*) [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [AddTorsor V X],
      OrderLaws K →
      -- every flat is convex, and so is the empty set
      (∀ (O : X) (U : Submodule K V), IsConvex K (flat O U)) ∧ IsConvex K (∅ : Set X) ∧
      -- every intersection of convex sets is convex
      ∀ F : Set (Set X), (∀ C ∈ F, IsConvex K C) → IsConvex K (⋂₀ F)) ∧
    -- the ring in the real plane is not convex
    ¬ IsConvex ℝ {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} :=
  ⟨fun _ _ _ h => ⟨fun a => by simpa [sq] using square_nonneg h a, zero_lt_one' h,
      neg_one_lt_zero h⟩, complex_no_order,
    fun _ _ _ _ _ _ _ _ _ => ⟨isConvex_flat, fun _ hP => hP.elim, fun _ => isConvex_sInter⟩,
    ring_not_convex⟩

end Arche.Developments.TheDogIsHome.Claim1
