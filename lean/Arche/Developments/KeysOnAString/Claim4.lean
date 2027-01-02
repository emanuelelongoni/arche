import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim4

open EuclideanGeometry RealInnerProductSpace

/-!
Certificate for the claim `m4` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in the
problem "A famous theorem from units". The points lie in any Euclidean space, in particular in the
Euclidean plane.
-/

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- `H` is the foot of the height from `C`: it lies on the line `AB`, and `HC` is orthogonal to
`AB`. -/
def IsFoot (A B C H : P) : Prop := H ∈ line[ℝ, A, B] ∧ ⟪C -ᵥ H, B -ᵥ A⟫ = 0

/-- The foot of the height lies strictly between `A` and `B`. -/
lemma sbtw_foot {A B C H : P} (hA : A ≠ C) (hB : B ≠ C) (hC : ∠ A C B = Real.pi / 2)
    (hH : IsFoot A B C H) : Sbtw ℝ A H B := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH.1
  have h2 := hH.2
  have h0 : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hC
  have hu : 0 < ⟪A -ᵥ C, A -ᵥ C⟫ := real_inner_self_pos.2 (vsub_ne_zero.2 hA)
  have hAB : A ≠ B := by
    rintro rfl
    exact hu.ne' h0
  have hv : 0 < ⟪B -ᵥ C, B -ᵥ C⟫ := real_inner_self_pos.2 (vsub_ne_zero.2 hB)
  have e1 : B -ᵥ A = (B -ᵥ C) - (A -ᵥ C) := (vsub_sub_vsub_cancel_right B A C).symm
  have e2 : C -ᵥ AffineMap.lineMap A B t = -((A -ᵥ C) + t • ((B -ᵥ C) - (A -ᵥ C))) := by
    rw [← e1, ← neg_vsub_eq_vsub_rev, AffineMap.lineMap_apply, vadd_vsub_assoc, add_comm]
  rw [e2, e1] at h2
  simp only [inner_neg_left, inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left,
    h0, real_inner_comm (A -ᵥ C) (B -ᵥ C)] at h2
  generalize ⟪A -ᵥ C, A -ᵥ C⟫ = p at *
  generalize ⟪B -ᵥ C, B -ᵥ C⟫ = q at *
  have ht : t * (p + q) = p := by linarith
  refine sbtw_lineMap_iff.2 ⟨hAB, ?_, ?_⟩
  · by_contra hn
    nlinarith
  · by_contra hn
    nlinarith

/-- A point on the line `AB` for which the height is orthogonal exists. -/
lemma exists_foot {A B C : P} (hAB : A ≠ B) : ∃ H, IsFoot A B C H := by
  have hw : ⟪B -ᵥ A, B -ᵥ A⟫ ≠ 0 := (real_inner_self_pos.2 (vsub_ne_zero.2 hAB.symm)).ne'
  refine ⟨AffineMap.lineMap A B (⟪C -ᵥ A, B -ᵥ A⟫ / ⟪B -ᵥ A, B -ᵥ A⟫),
    AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left,
    div_mul_cancel₀ _ hw, sub_self]

/-- The two small triangles: right angles at `H`, and at `A` and at `B` the angles of the large one. -/
lemma small_angles {A B C H : P} (hs : Sbtw ℝ A H B) (hH : IsFoot A B C H) :
    ∠ A H C = Real.pi / 2 ∧ ∠ B H C = Real.pi / 2 ∧ ∠ H A C = ∠ B A C ∧ ∠ H B C = ∠ A B C := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH.1
  have ht' : 0 < t ∧ t < 1 := (sbtw_lineMap_iff.1 (ht ▸ hs)).2
  have eA : H -ᵥ A = t • (B -ᵥ A) := by rw [← ht, AffineMap.lineMap_vsub_left]
  have eB : H -ᵥ B = (1 - t) • (A -ᵥ B) := by rw [← ht, AffineMap.lineMap_vsub_right]
  have h0 : ⟪C -ᵥ H, B -ᵥ A⟫ = 0 := hH.2
  have r1 : ⟪A -ᵥ H, C -ᵥ H⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev H A, eA, inner_neg_left, real_inner_smul_left, real_inner_comm, h0,
      mul_zero, neg_zero]
  have r2 : ⟪B -ᵥ H, C -ᵥ H⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev H B, eB, ← neg_vsub_eq_vsub_rev B A, smul_neg, neg_neg,
      real_inner_smul_left, real_inner_comm, h0, mul_zero]
  refine ⟨(InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 r1,
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 r2, ?_, ?_⟩
  · rw [angle, eA, InnerProductGeometry.angle_smul_left_of_pos _ _ ht'.1, angle]
  · rw [angle, eB, InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith), angle]

/-- Claim `m4`. Let `ABC` have a right angle at `C`, and let `α` be the angle at `A`. (1) `α` is acute.
There is exactly one foot `H` of the height from `C`; it lies strictly between `A` and `B`; `AHC` and
`CHB` have right angles at `H`, so their hypotenuses are `AC` and `CB`; the angle at `A` in the first
and the angle at `C` in the second is `α`. (2) If `F` gives to each `c > 0` and each acute angle a
positive number with `F(λc, α) = λ² F(c, α)`, and `F(b, α) + F(a, α) = F(c, α)` for the sides `a = CB`,
`b = AC`, `c = AB`, then `a² + b² = c²`. -/
theorem certificate (A B C : P) (hA : A ≠ C) (hB : B ≠ C) (hC : ∠ A C B = Real.pi / 2) :
    ((0 < ∠ B A C ∧ ∠ B A C < Real.pi / 2) ∧ (∃! H, IsFoot A B C H) ∧
      ∀ H, IsFoot A B C H → Sbtw ℝ A H B ∧ ∠ A H C = Real.pi / 2 ∧ ∠ C H B = Real.pi / 2 ∧
        ∠ H A C = ∠ B A C ∧ ∠ H C B = ∠ B A C) ∧
    ∀ F : ℝ → ℝ → ℝ,
      (∀ c α : ℝ, 0 < c → 0 < α → α < Real.pi / 2 → 0 < F c α) →
      (∀ lam c α : ℝ, 0 < lam → 0 < c → 0 < α → α < Real.pi / 2 →
        F (lam * c) α = lam ^ 2 * F c α) →
      F (dist A C) (∠ B A C) + F (dist C B) (∠ B A C) = F (dist A B) (∠ B A C) →
      dist C B ^ 2 + dist A C ^ 2 = dist A B ^ 2 := by
  have h0 : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hC
  have hAB : A ≠ B := by
    rintro rfl
    exact (real_inner_self_pos.2 (vsub_ne_zero.2 hA)).ne' h0
  have hC' : ∠ B C A = Real.pi / 2 := by rw [angle_comm]; exact hC
  have pos : 0 < ∠ B A C := by
    rw [angle_comm]
    exact angle_pos_of_angle_eq_pi_div_two (p₁ := B) (p₂ := C) (p₃ := A) hC' (Or.inl hB)
  have acute : ∠ B A C < Real.pi / 2 := by
    rw [angle_comm]
    exact angle_lt_pi_div_two_of_angle_eq_pi_div_two (p₁ := B) (p₂ := C) (p₃ := A) hC' hA
  have sum : ∠ A C B + ∠ C B A + ∠ B A C = Real.pi := angle_add_angle_add_angle_eq_pi _ hA.symm
  have facts (H : P) (hH : IsFoot A B C H) : Sbtw ℝ A H B ∧ ∠ A H C = Real.pi / 2 ∧
      ∠ C H B = Real.pi / 2 ∧ ∠ H A C = ∠ B A C ∧ ∠ H C B = ∠ B A C := by
    have hs := sbtw_foot hA hB hC hH
    obtain ⟨r1, r2, a1, a2⟩ := small_angles hs hH
    have s2 : ∠ B H C + ∠ H C B + ∠ C B H = Real.pi :=
      angle_add_angle_add_angle_eq_pi _ hs.ne_right
    refine ⟨hs, r1, by rw [angle_comm]; exact r2, a1, ?_⟩
    rw [angle_comm C B H, a2, r2] at s2
    rw [angle_comm C B A, hC] at sum
    linarith
  refine ⟨⟨⟨pos, acute⟩, ?_, facts⟩, fun F hF hs hadd => ?_⟩
  · obtain ⟨H, hH⟩ := exists_foot (C := C) hAB
    refine ⟨H, hH, fun H' hH' => ?_⟩
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH.1
    obtain ⟨t', rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH'.1
    have h1 := hH.2
    have h2 := hH'.2
    have hw : 0 < ⟪B -ᵥ A, B -ᵥ A⟫ := real_inner_self_pos.2 (vsub_ne_zero.2 hAB.symm)
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left]
      at h1 h2
    have : t' = t := mul_right_cancel₀ hw.ne' (by linarith)
    rw [this]
  · have e (x : ℝ) (hx : 0 < x) : F x (∠ B A C) = x ^ 2 * F 1 (∠ B A C) := by
      simpa using hs x 1 _ hx one_pos pos acute
    rw [e _ (dist_pos.2 hA), e _ (dist_pos.2 hB.symm), e _ (dist_pos.2 hAB)] at hadd
    exact mul_right_cancel₀ (hF 1 _ one_pos pos acute).ne' (by linarith)

end Arche.Developments.KeysOnAString.Claim4
