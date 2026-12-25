import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Where a segment is seen at a right angle

`X` is a Euclidean space of any dimension with the direction `V`. The vector `A - P` is `A -ᵥ P`,
the midpoint `M` of `A` and `B` is `midpoint ℝ A B`, and two vectors are perpendicular if their inner
product is 0. The point `A + t (B - A)` of the line `AB` is `(t • (B -ᵥ A)) +ᵥ A`.
-/

namespace Arche.Lessons.First.G1Motions.RightAngle

open scoped RealInnerProductSpace

section
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- `F` is a point of the line `AB`: `F = A + t (B - A)` for a real number `t`. -/
def OnLine (A B F : X) : Prop := ∃ t : ℝ, F = (t • (B -ᵥ A : V)) +ᵥ A

/-- `F` lies between `A` and `B`: `F = A + t (B - A)` with `0 ≤ t ≤ 1`. -/
def Between (A B F : X) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ F = (t • (B -ᵥ A : V)) +ᵥ A

/-- Step 1. With `p = P - M` and `a = A - M` one has `B - M = -a` and
`(A - P) · (B - P) = (a - p) · (-a - p) = |p|² - |a|²`. -/
theorem product (A B P : X) :
    ⟪(A -ᵥ P : V), B -ᵥ P⟫ = dist P (midpoint ℝ A B) ^ 2 - dist A (midpoint ℝ A B) ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p : V, p = P -ᵥ midpoint ℝ A B := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : V, a = A -ᵥ midpoint ℝ A B := ⟨_, rfl⟩
  have hb : (B -ᵥ midpoint ℝ A B : V) = -a := by
    rw [ha, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
  have h1 : (A -ᵥ P : V) = a - p := by rw [ha, hp, vsub_sub_vsub_cancel_right]
  have h2 : (B -ᵥ P : V) = -a - p := by rw [← hb, hp, vsub_sub_vsub_cancel_right]
  rw [h1, h2, dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← hp, ← ha,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_comm p a]
  ring

/-- Part (a): `A - P` and `B - P` are perpendicular exactly if `|PM| = |AM|`. -/
theorem part_a (A B P : X) :
    ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0 ↔ dist P (midpoint ℝ A B) = dist A (midpoint ℝ A B) := by
  rw [product, sub_eq_zero, pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]

/-- The problem speaks of "the point" `F` of the line `AB` for which `P - F` is perpendicular to
`B - A`. For `A ≠ B` there is exactly one. -/
theorem foot_exists_unique {A B : X} (hAB : A ≠ B) (P : X) :
    ∃! F : X, OnLine (V := V) A B F ∧ ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0 := by
  have hu : (B -ᵥ A : V) ≠ 0 := fun h => hAB (vsub_eq_zero_iff_eq.1 h).symm
  have hq : ⟪(B -ᵥ A : V), B -ᵥ A⟫ ≠ 0 := fun h => hu (inner_self_eq_zero.1 h)
  have key : ∀ t : ℝ, ⟪(P -ᵥ ((t • (B -ᵥ A : V)) +ᵥ A) : V), B -ᵥ A⟫ =
      ⟪(P -ᵥ A : V), B -ᵥ A⟫ - t * ⟪(B -ᵥ A : V), B -ᵥ A⟫ := fun t => by
    rw [vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left]
  refine ⟨((⟪(P -ᵥ A : V), B -ᵥ A⟫ / ⟪(B -ᵥ A : V), B -ᵥ A⟫) • (B -ᵥ A : V)) +ᵥ A,
    ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [key, div_mul_cancel₀ _ hq, sub_self]
  · rintro F ⟨⟨t, rfl⟩, h⟩
    rw [key, sub_eq_zero] at h
    rw [h, mul_div_cancel_right₀ _ hq]

/-- Part (b), Step 2 of the prose. The first conclusion is the product `(A - F) · (B - F) = -|PF|²`
of the answer. -/
theorem part_b {A B P F : X} (hAB : A ≠ B) (hP : ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0)
    (hF : OnLine (V := V) A B F) (hperp : ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0) :
    ⟪(A -ᵥ F : V), B -ᵥ F⟫ = -dist P F ^ 2 ∧ Between (V := V) A B F ∧
      dist P F ^ 2 = dist A F * dist F B := by
  obtain ⟨t, ht⟩ := hF
  -- `A - F = -t (B - A)` and `B - F = (1 - t) (B - A)`
  have hA : (A -ᵥ F : V) = (-t) • (B -ᵥ A : V) := by
    rw [ht, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
  have hB : (B -ᵥ F : V) = (1 - t) • (B -ᵥ A : V) := by
    rw [ht, vsub_vadd_eq_vsub_sub, sub_smul, one_smul]
  -- `F - P` is perpendicular to both
  have hFP : ⟪(F -ᵥ P : V), B -ᵥ A⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, hperp, neg_zero]
  have oA : ⟪(A -ᵥ F : V), F -ᵥ P⟫ = 0 := by
    rw [hA, real_inner_smul_left, real_inner_comm, hFP, mul_zero]
  have oB : ⟪(F -ᵥ P : V), B -ᵥ F⟫ = 0 := by rw [hB, real_inner_smul_right, hFP, mul_zero]
  have nPF : ⟪(F -ᵥ P : V), F -ᵥ P⟫ = dist P F ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm_vsub V]
  -- `0 = (A - P) · (B - P) = (A - F) · (B - F) + |PF|²`
  have h0 : ⟪(A -ᵥ F : V), B -ᵥ F⟫ + dist P F ^ 2 = 0 := by
    rw [← vsub_add_vsub_cancel A F P, ← vsub_add_vsub_cancel B F P, inner_add_left,
      inner_add_right, inner_add_right, oA, oB, nPF] at hP
    linarith
  -- `t (1 - t) |AB|² = |PF|²`
  have nAB : ⟪(B -ᵥ A : V), B -ᵥ A⟫ = dist A B ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm_vsub V]
  have h1 : t * (1 - t) * dist A B ^ 2 = dist P F ^ 2 := by
    rw [hA, hB, real_inner_smul_left, real_inner_smul_right, nAB] at h0
    linarith
  have hd : 0 < dist A B ^ 2 := pow_pos (dist_pos.2 hAB) 2
  have h2 : 0 ≤ t * (1 - t) := nonneg_of_mul_nonneg_left (h1 ▸ sq_nonneg (dist P F)) hd
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg t]
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (1 - t)]
  refine ⟨by linarith, ⟨t, ht0, ht1, ht⟩, ?_⟩
  have dA : dist A F = t * dist A B := by
    rw [dist_eq_norm_vsub V, hA, norm_smul, norm_neg, Real.norm_of_nonneg ht0, dist_comm A B,
      dist_eq_norm_vsub V B A]
  have dB : dist F B = (1 - t) * dist A B := by
    rw [dist_comm, dist_eq_norm_vsub V, hB, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1),
      dist_comm A B, dist_eq_norm_vsub V B A]
  rw [dA, dB, ← h1]; ring

/-- Certifies `x.geo.motions.right-angle.solution`. For two different points `A`, `B` with the
midpoint `M`: (a) the points sought form the sphere with the centre `M` and the radius `|AM|`, and
`A` and `B` are on it; (b) for such a point `P` there is exactly one foot `F` on the line `AB`, it
satisfies `(A - F) · (B - F) = -|PF|²`, it lies between `A` and `B`, and `|PF|² = |AF| · |FB|`. -/
theorem right_angle {A B : X} (hAB : A ≠ B) :
    ({P : X | ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0} =
        Metric.sphere (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      A ∈ Metric.sphere (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      B ∈ Metric.sphere (midpoint ℝ A B) (dist A (midpoint ℝ A B))) ∧
    ∀ P : X, ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0 →
      (∃! F : X, OnLine (V := V) A B F ∧ ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0) ∧
      ∀ F : X, OnLine (V := V) A B F → ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0 →
        ⟪(A -ᵥ F : V), B -ᵥ F⟫ = -dist P F ^ 2 ∧ Between (V := V) A B F ∧
          dist P F ^ 2 = dist A F * dist F B := by
  refine ⟨⟨Set.ext fun P => part_a A B P, (part_a (V := V) A B A).1 ?_,
    (part_a (V := V) A B B).1 ?_⟩, fun P hP => ⟨foot_exists_unique hAB P, fun F hF h =>
    part_b hAB hP hF h⟩⟩
  · rw [vsub_self, inner_zero_left]
  · rw [vsub_self, inner_zero_right]

/-- The remark: if `|AF| = 1` and `|FB| = c`, then `|PF| = √c`. -/
theorem remark {A B P F : X} (hAB : A ≠ B) (hP : ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0)
    (hF : OnLine (V := V) A B F) (hperp : ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0) {c : ℝ}
    (h1 : dist A F = 1) (hc : dist F B = c) : dist P F = √c := by
  have h := (part_b hAB hP hF hperp).2.2
  rw [h1, hc, one_mul] at h
  rw [← h, Real.sqrt_sq dist_nonneg]

end

end Arche.Lessons.First.G1Motions.RightAngle
