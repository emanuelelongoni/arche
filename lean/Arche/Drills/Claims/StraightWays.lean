import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projectivization.Basic

set_option autoImplicit false

/-! Certificates for what the assignment `straight-ways` in `library/inquiries/projective.yaml`
asserts. The globe is the sphere with the radius `1` around `0` in space. The distance of two places on
the globe is the angle between them, seen from the middle. -/

namespace Arche.Drills.Claims.StraightWays

open InnerProductGeometry Real
open scoped RealInnerProductSpace NNReal

/-- Space, with lengths and angles. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The places that lie on a shortest way from `x` to `z`: to go through `y` is no detour. -/
def Way (x z : V) : Set V := {y | ‖y‖ = 1 ∧ angle x z = angle x y + angle y z}

/-- The half of the globe around the place `n`, without its edge. -/
def Half (n : V) : Set V := {x | ‖x‖ = 1 ∧ 0 < ⟪n, x⟫}

/-- The sheet that touches the globe in `n`. -/
def Sheet (n : V) : Set V := {y | ⟪n, y⟫ = 1}

/-- The shadow of `x` on the sheet that touches the globe in `n`, with a lamp in `0`. -/
noncomputable def shadow (n x : V) : V := (⟪n, x⟫)⁻¹ • x

theorem way_eq {x z : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h : z ≠ -x) :
    Way x z = {y | ‖y‖ = 1 ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • x + b • z} := by
  ext y
  refine and_congr_right fun hy => ?_
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hpi : angle x z ≠ π := by
    intro h1
    have h2 : ⟪x, z⟫ = -1 := by
      have := cos_angle_mul_norm_mul_norm x z
      rw [h1, hx, hz, cos_pi] at this
      linarith
    rw [inner_eq_neg_one_iff_of_norm_eq_one hx hz] at h2
    exact h (by rw [h2, neg_neg])
  rw [angle_eq_angle_add_angle_iff hy0, or_iff_right hpi, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, a.2, b.2, h.symm⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩

/-- Assignment `straight-ways`, the sentence that may be used. No way over a third place is shorter than
the direct distance. If `x` and `z` are not opposite, the places on the shortest ways from `x` to `z`
are the places of the globe that are combinations of `x` and `z` with numbers that are not negative. So they
lie on one plane through the middle of the globe. If `z` is opposite to `x`, every place of the globe
lies on a shortest way from `x` to `z`. -/
theorem shortest_ways {x z : V} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    (∀ y, angle x z ≤ angle x y + angle y z) ∧
    (z ≠ -x → Way x z = {y | ‖y‖ = 1 ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • x + b • z}) ∧
    Way x (-x) = {y | ‖y‖ = 1} := by
  refine ⟨fun y => angle_le_angle_add_angle x y z, way_eq hx hz, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  ext y
  refine ⟨fun h => h.1, fun hy => ⟨hy, ?_⟩⟩
  rw [angle_self_neg_of_ne_zero hx0, angle_neg_right, angle_comm y x]
  ring

section Lamp

variable {n x z : V}

theorem half_not_opposite (hx : x ∈ Half n) (hz : z ∈ Half n) : z ≠ -x := by
  rintro rfl
  have := hz.2
  rw [inner_neg_right] at this
  linarith [hx.2]

theorem inner_shadow (hx : 0 < ⟪n, x⟫) : ⟪n, shadow n x⟫ = 1 := by
  rw [shadow, inner_smul_right, inv_mul_cancel₀ hx.ne']

theorem way_sub_half (hx : x ∈ Half n) (hz : z ∈ Half n) : Way x z ⊆ Half n := by
  rw [way_eq hx.1 hz.1 (half_not_opposite hx hz)]
  rintro y ⟨hy, a, b, ha, hb, rfl⟩
  refine ⟨hy, ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_nonneg ha hx.2.le
  have h2 := mul_nonneg hb hz.2.le
  refine lt_of_le_of_ne (by linarith) fun h => ?_
  have h3 : a = 0 := (mul_eq_zero.1 (by linarith : a * ⟪n, x⟫ = 0)).resolve_right hx.2.ne'
  have h4 : b = 0 := (mul_eq_zero.1 (by linarith : b * ⟪n, z⟫ = 0)).resolve_right hz.2.ne'
  simp [h3, h4] at hy

theorem normalize_shadow (hx : x ∈ Half n) : (‖shadow n x‖)⁻¹ • shadow n x = x := by
  rw [shadow, norm_smul, hx.1, mul_one, norm_inv, norm_of_nonneg hx.2.le, inv_inv, smul_smul,
    mul_inv_cancel₀ hx.2.ne', one_smul]

theorem sheet_to_half {y : V} (hy : y ∈ Sheet n) :
    (‖y‖)⁻¹ • y ∈ Half n ∧ shadow n ((‖y‖)⁻¹ • y) = y := by
  have hy : ⟪n, y⟫ = 1 := hy
  have h0 : y ≠ 0 := by rintro rfl; simp at hy
  have h1 : 0 < ‖y‖ := norm_pos_iff.2 h0
  refine ⟨⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'], ?_⟩, ?_⟩
  · rw [inner_smul_right, hy]; positivity
  · rw [shadow, inner_smul_right, hy, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

theorem shadow_way (hx : x ∈ Half n) (hz : z ∈ Half n) :
    shadow n '' Way x z = segment ℝ (shadow n x) (shadow n z) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := (way_sub_half hx hz hy).2
    rw [way_eq hx.1 hz.1 (half_not_opposite hx hz)] at hy
    obtain ⟨-, a, b, ha, hb, h⟩ := hy
    have hx2 := hx.2
    have hz2 := hz.2
    refine ⟨a * ⟪n, x⟫ / ⟪n, y⟫, b * ⟪n, z⟫ / ⟪n, y⟫, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hy'.ne', h, inner_add_right, inner_smul_right,
        inner_smul_right]
    · rw [shadow, shadow, shadow, smul_smul, smul_smul]
      nth_rw 4 [h]
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hp : a • shadow n x + b • shadow n z ∈ Sheet n := by
      rw [Sheet, Set.mem_ofPred_eq, inner_add_right, inner_smul_right, inner_smul_right,
        inner_shadow hx.2, inner_shadow hz.2, mul_one, mul_one, hab]
    obtain ⟨h1, h2⟩ := sheet_to_half hp
    refine ⟨_, ?_, h2⟩
    rw [way_eq hx.1 hz.1 (half_not_opposite hx hz)]
    have hx2 := hx.2
    have hz2 := hz.2
    refine ⟨h1.1, ‖a • shadow n x + b • shadow n z‖⁻¹ * (a * (⟪n, x⟫)⁻¹),
      ‖a • shadow n x + b • shadow n z‖⁻¹ * (b * (⟪n, z⟫)⁻¹), by positivity, by positivity, ?_⟩
    rw [smul_add, shadow, shadow]
    simp only [smul_smul]

end Lamp

/-- Assignment `straight-ways`, first part. The sheet has only the point `n` in common with the globe
and its interior. The ray from the lamp through a place `x` of the half around `n` meets the sheet in
exactly one point, the shadow of `x`. The shadows map the open half onto the whole sheet, and each
point of the sheet is the shadow of exactly one place. Two places of the half are never opposite, all
their shortest ways stay in the half, and the shadow of the places on them is the whole segment between the two
shadows and nothing else. -/
theorem lamp_map {n : V} (hn : ‖n‖ = 1) :
    (∀ y ∈ Sheet n, 1 ≤ ‖y‖ ∧ (‖y‖ = 1 → y = n)) ∧ n ∈ Sheet n ∧
    (∀ x ∈ Half n, ∀ y, (y ∈ Sheet n ∧ ∃ t : ℝ, 0 ≤ t ∧ y = t • x) ↔ y = shadow n x) ∧
    Set.BijOn (shadow n) (Half n) (Sheet n) ∧
    ∀ x ∈ Half n, ∀ z ∈ Half n, z ≠ -x ∧ Way x z ⊆ Half n ∧
      shadow n '' Way x z = segment ℝ (shadow n x) (shadow n z) := by
  refine ⟨fun y hy => ⟨?_, fun h => ?_⟩, ?_, fun x hx y => ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun x hx z hz => ⟨half_not_opposite hx hz, way_sub_half hx hz, shadow_way hx hz⟩⟩
  · have hy : ⟪n, y⟫ = 1 := hy
    have := real_inner_le_norm n y
    rwa [hy, hn, one_mul] at this
  · exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hn h).1 hy).symm
  · exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hn hn).2 rfl
  · rintro ⟨h1, t, -, rfl⟩
    have h1 : ⟪n, t • x⟫ = 1 := h1
    rw [inner_smul_right] at h1
    rw [shadow, eq_inv_of_mul_eq_one_left h1]
  · rintro rfl
    exact ⟨inner_shadow hx.2, _, (inv_pos.2 hx.2).le, rfl⟩
  · exact fun x hx => inner_shadow hx.2
  · intro x hx y hy h
    rw [← normalize_shadow hx, ← normalize_shadow hy]
    rw [show shadow n x = shadow n y from h]
  · exact fun y hy => ⟨_, (sheet_to_half hy).1, (sheet_to_half hy).2⟩

/-- Assignment `straight-ways`, second part. A place `x` of the half that is the angle `θ` away from the
point of contact `n` has its shadow at the distance `tan θ` from `n`. Now start in `x` in a direction
`v` that is tangent to the globe, with the speed `|v|`. The shadow starts with the velocity
`D v = v / c - (⟨n, v⟩ / c²) x`, where `c = ⟨n, x⟩ = cos θ`. The scalar product of two such velocities
is `⟨v, w⟩ / c² + ⟨n, v⟩ ⟨n, w⟩ / c⁴`. So in the point of contact, and only there, all lengths and angles
are right on a small scale. In a place with `c < 1` each short length is stretched, at least by `1 / c` and at
most by `1 / c²`, and a right angle of `v` and `w` stays right only if one of the two directions is that of
the parallel circle, `⟨n, v⟩ = 0` or `⟨n, w⟩ = 0`. -/
theorem distortion {n x : V} (hn : ‖n‖ = 1) (hx : x ∈ Half n) :
    dist n (shadow n x) = tan (angle n x) ∧
    ∃ D : V → V, (∀ v, D v = (⟪n, x⟫)⁻¹ • v - (⟪n, v⟫ / ⟪n, x⟫ ^ 2) • x) ∧
      (∀ v, HasDerivAt (fun t : ℝ => shadow n (cos t • x + sin t • v)) (D v) 0) ∧
      (∀ v w, ⟪x, v⟫ = 0 → ⟪x, w⟫ = 0 →
        ⟪D v, D w⟫ = ⟪v, w⟫ / ⟪n, x⟫ ^ 2 + ⟪n, v⟫ * ⟪n, w⟫ / ⟪n, x⟫ ^ 4 ∧
        (⟪v, w⟫ = 0 → (⟪D v, D w⟫ = 0 ↔ ⟪n, v⟫ = 0 ∨ ⟪n, w⟫ = 0))) ∧
      (∀ v, ⟪x, v⟫ = 0 → ‖v‖ / ⟪n, x⟫ ≤ ‖D v‖ ∧ ‖D v‖ ≤ ‖v‖ / ⟪n, x⟫ ^ 2) ∧
      (x = n → ∀ v, ⟪x, v⟫ = 0 → D v = v) ∧ (x ≠ n → ⟪n, x⟫ < 1) := by
  obtain ⟨hx1, hc⟩ := hx
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hle : ⟪n, x⟫ ≤ 1 := by simpa [hn, hx1] using real_inner_le_norm n x
  have hin : ∀ v w, ⟪x, v⟫ = 0 → ⟪x, w⟫ = 0 →
      ⟪(⟪n, x⟫)⁻¹ • v - (⟪n, v⟫ / ⟪n, x⟫ ^ 2) • x, (⟪n, x⟫)⁻¹ • w - (⟪n, w⟫ / ⟪n, x⟫ ^ 2) • x⟫ =
        ⟪v, w⟫ / ⟪n, x⟫ ^ 2 + ⟪n, v⟫ * ⟪n, w⟫ / ⟪n, x⟫ ^ 4 := by
    intro v w hv hw
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hw,
      real_inner_comm x v, hv, RCLike.conj_to_real]
    field_simp
    ring
  refine ⟨?_, _, fun v => rfl, fun v => ?_, fun v w hv hw => ⟨hin v w hv hw, fun h => ?_⟩,
    fun v hv => ?_, ?_, fun h => lt_of_le_of_ne hle fun h1 =>
      h ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hn hx1).1 h1).symm⟩
  · have hcos : cos (angle n x) = ⟪n, x⟫ := by rw [cos_angle, hn, hx1, mul_one, div_one]
    have hs := sin_angle_nonneg n x
    rw [tan_eq_sin_div_cos, hcos, dist_eq_norm, eq_div_iff hc.ne',
      ← sq_eq_sq₀ (by positivity) hs, mul_pow, sin_sq, hcos, ← real_inner_self_eq_norm_sq, shadow]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hnn,
      real_inner_comm n x, RCLike.conj_to_real]
    field_simp
    ring
  · have h1 : HasDerivAt (fun t : ℝ => cos t • x + sin t • v) v 0 := by
      have := ((hasDerivAt_cos 0).smul_const x).add ((hasDerivAt_sin 0).smul_const v)
      rw [cos_zero, sin_zero, neg_zero, zero_smul, zero_add, one_smul] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => ⟪n, cos t • x + sin t • v⟫) ⟪n, v⟫ 0 := by
      have := (hasDerivAt_const (0 : ℝ) n).inner ℝ h1
      simpa using this
    have h3 := (h2.inv (by simpa using hc.ne')).smul h1
    simp only [Pi.inv_apply, cos_zero, sin_zero, one_smul, zero_smul, add_zero] at h3
    rw [sub_eq_add_neg, ← neg_smul, ← neg_div]
    exact h3
  · rw [hin v w hv hw, h, zero_div, zero_add, div_eq_zero_iff, mul_eq_zero]
    simp [hc.ne']
  · have hv2 := hin v v hv hv
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hv2
    -- `⟨n, v⟩² ≤ (1 - c²) |v|²`
    have hb : ⟪n, v⟫ ^ 2 ≤ (1 - ⟪n, x⟫ ^ 2) * ‖v‖ ^ 2 := by
      have h1 := real_inner_mul_inner_self_le (n - ⟪n, x⟫ • x) v
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hnn, hv,
        real_inner_comm n x, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
      nlinarith
    constructor
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hv2, div_pow]
      have : 0 ≤ ⟪n, v⟫ * ⟪n, v⟫ / ⟪n, x⟫ ^ 4 := by
        have := mul_self_nonneg ⟪n, v⟫
        positivity
      linarith
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [hv2, div_pow, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 0 ≤ ⟪n, x⟫ ^ 6 * ((1 - ⟪n, x⟫ ^ 2) * ‖v‖ ^ 2 - ⟪n, v⟫ ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
  · rintro rfl v hv
    simp only [hxx, hv, inv_one, one_smul, zero_div, zero_smul, sub_zero]

/-! ### Can the proportions of all distances be kept? -/

/-- In the half around `n` there are three places that are pairwise a quarter of the way around the
globe apart, and with them the middles between the first and each of the other two. These middles are
half a quarter away from the ends, and a sixth of the way around the globe apart. -/
theorem three_quarters {n : V} (hn : ‖n‖ = 1) : ∃ p q r a b : V,
    (p ∈ Half n ∧ q ∈ Half n ∧ r ∈ Half n ∧ a ∈ Half n ∧ b ∈ Half n) ∧
    (angle p q = π / 2 ∧ angle p r = π / 2 ∧ angle q r = π / 2) ∧
    (angle p a = π / 4 ∧ angle a q = π / 4 ∧ angle p b = π / 4 ∧ angle b r = π / 4) ∧
    angle a b = π / 3 := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (E := V) (by simp) (v := fun _ => n) (s := {0})
    ⟨fun _ => hn, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hb0 : b 0 = n := hb 0 rfl
  have hbb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  let e : Fin 3 → V := ![(1 / 3 : ℝ) • b 0 + (2 / 3 : ℝ) • b 1 + (2 / 3 : ℝ) • b 2,
    (2 / 3 : ℝ) • b 0 + (1 / 3 : ℝ) • b 1 - (2 / 3 : ℝ) • b 2,
    (2 / 3 : ℝ) • b 0 - (2 / 3 : ℝ) • b 1 + (1 / 3 : ℝ) • b 2]
  have he : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [-inner_self_eq_norm_sq_to_K, e, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hbb] <;>
      norm_num
  have hen : ∀ i, 0 < ⟪n, e i⟫ := by
    intro i
    rw [← hb0]
    fin_cases i <;> simp [e, inner_add_right, inner_sub_right, inner_smul_right, hbb]
  have h1 : ∀ i, ‖e i‖ = 1 := fun i => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, he]; simp
  have hs : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < (√2)⁻¹ := by positivity
  let m : Fin 3 → V := fun i => (√2)⁻¹ • (e 0 + e i)
  have hm : ∀ i, i ≠ 0 → ‖m i‖ = 1 := fun i hi => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [m, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, he,
      RCLike.conj_to_real]
    simp only [hi, hi.symm, ite_true, ite_false]
    linear_combination 2 * hs
  have hang : ∀ {x y : V} {t : ℝ}, ‖x‖ = 1 → ‖y‖ = 1 → 0 ≤ t → t ≤ π → ⟪x, y⟫ = cos t →
      angle x y = t := by
    intro x y t hx hy h0 hpi h
    rw [angle, hx, hy, h, mul_one, div_one, arccos_cos h0 hpi]
  have hpi := pi_pos
  have hc4 : cos (π / 4) = (√2)⁻¹ := by
    rw [cos_pi_div_four, div_eq_iff two_ne_zero, eq_inv_mul_iff_mul_eq₀ (by positivity)]
    exact mul_self_sqrt (by norm_num)
  have hq : ∀ i j, i ≠ j → angle (e i) (e j) = π / 2 := fun i j hij =>
    hang (h1 i) (h1 j) (by linarith) (by linarith) (by rw [he, cos_pi_div_two]; simp [hij])
  have hm1 : ∀ i, i ≠ 0 → angle (e 0) (m i) = π / 4 := fun i hi =>
    hang (h1 0) (hm i hi) (by linarith) (by linarith) (by
      rw [hc4]; simp [-inner_self_eq_norm_sq_to_K, m, inner_smul_right, inner_add_right, he, hi.symm])
  have hm2 : ∀ i, i ≠ 0 → angle (m i) (e i) = π / 4 := fun i hi =>
    hang (hm i hi) (h1 i) (by linarith) (by linarith) (by
      rw [hc4]; simp [-inner_self_eq_norm_sq_to_K, m, inner_smul_left, inner_add_left, he, hi.symm])
  have hmh : ∀ i, i ≠ 0 → m i ∈ Half n := fun i hi => ⟨hm i hi, by
    simp only [m, inner_smul_right, inner_add_right]
    exact mul_pos hs0 (add_pos (hen 0) (hen i))⟩
  refine ⟨e 0, e 1, e 2, m 1, m 2, ⟨⟨h1 0, hen 0⟩, ⟨h1 1, hen 1⟩, ⟨h1 2, hen 2⟩,
    hmh 1 (by decide), hmh 2 (by decide)⟩, ⟨hq 0 1 (by decide), hq 0 2 (by decide),
    hq 1 2 (by decide)⟩, ⟨hm1 1 (by decide), hm2 1 (by decide), hm1 2 (by decide),
    hm2 2 (by decide)⟩, hang (hm 1 (by decide)) (hm 2 (by decide)) (by linarith) (by linarith) ?_⟩
  rw [cos_pi_div_three]
  simp only [m, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, he,
    RCLike.conj_to_real]
  norm_num
  linear_combination hs

/-- Assignment `straight-ways`, third part. No map of an open half of the globe keeps the proportions of
all distances, not even a map into a Euclidean space `W` of any dimension. That the map keeps the
proportions means: `d(x, y)` is to `d(z, w)` on the globe as on the map. A map that shows all places as one
point is no map, so it is excluded. In particular there is no map with one scale `s` for all distances. The proof
uses only the five places of `three_quarters`. -/
theorem no_fair_map {n : V} (hn : ‖n‖ = 1) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] :
    (¬ ∃ f : V → W, (∃ x ∈ Half n, ∃ y ∈ Half n, f x ≠ f y) ∧
      ∀ x ∈ Half n, ∀ y ∈ Half n, ∀ z ∈ Half n, ∀ w ∈ Half n,
        angle x y * dist (f z) (f w) = angle z w * dist (f x) (f y)) ∧
    ¬ ∃ (f : V → W) (s : ℝ), 0 < s ∧ ∀ x ∈ Half n, ∀ y ∈ Half n,
      dist (f x) (f y) = s * angle x y := by
  obtain ⟨p, q, r, a, b, ⟨hp, hq, hr, ha, hb⟩, ⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, h8⟩ :=
    three_quarters hn
  have hpi := pi_pos
  have key : ¬ ∃ (f : V → W) (s : ℝ), 0 < s ∧ ∀ x ∈ Half n, ∀ y ∈ Half n,
      dist (f x) (f y) = s * angle x y := by
    rintro ⟨f, s, hs, h⟩
    have e1 : f a = midpoint ℝ (f p) (f q) := by
      apply eq_midpoint_of_dist_eq_half <;> rw [h _ hp _ hq, h1]
      · rw [h _ hp _ ha, h4]; ring
      · rw [h _ ha _ hq, h5]; ring
    have e2 : f b = midpoint ℝ (f p) (f r) := by
      apply eq_midpoint_of_dist_eq_half <;> rw [h _ hp _ hr, h2]
      · rw [h _ hp _ hb, h6]; ring
      · rw [h _ hb _ hr, h7]; ring
    have e3 : dist (f a) (f b) = 1 / 2 * dist (f q) (f r) := by
      have : f a - f b = (1 / 2 : ℝ) • (f q - f r) := by
        rw [e1, e2, midpoint_eq_smul_add, midpoint_eq_smul_add]
        simp only [invOf_eq_inv]
        module
      rw [dist_eq_norm, dist_eq_norm, this, norm_smul]
      norm_num
    rw [h _ ha _ hb, h _ hq _ hr, h3, h8] at e3
    have : s * π = 0 := by linarith
    exact (mul_pos hs hpi).ne' this
  refine ⟨?_, key⟩
  rintro ⟨f, ⟨x, hx, y, hy, hxy⟩, h⟩
  refine key ⟨f, dist (f p) (f q) / (π / 2), ?_, fun z hz w hw => ?_⟩
  · have h9 := h p hp q hq x hx y hy
    rw [h1] at h9
    have : 0 < dist (f x) (f y) := dist_pos.2 hxy
    have h10 : 0 < angle x y * dist (f p) (f q) := by rw [← h9]; positivity
    exact div_pos (pos_of_mul_pos_right h10 (angle_nonneg _ _)) (by positivity)
  · have h9 := h p hp q hq z hz w hw
    rw [h1] at h9
    field_simp
    linarith

/-! ### Two sheets -/

/-- Four places are in general position if no three of them are on one circle around the middle of the
globe, that is, on one plane through the middle: any three of the vectors are linearly independent. -/
def General (p : Fin 4 → V) : Prop := ∀ i : Fin 4, LinearIndependent ℝ (p ∘ i.succAbove)

/-- A linear map without a kernel gives a projective map. If four places in general position are moved in
the same way by `L` and `L'`, up to factors, then `L'` is a multiple of `L`. -/
theorem four_determine {p : Fin 4 → V} (hp : General p) (L L' : V ≃ₗ[ℝ] V)
    (h : ∀ i, ∃ c : ℝ, L' (p i) = c • L (p i)) : ∃ c : ℝ, c ≠ 0 ∧ ∀ x, L' x = c • L x := by
  choose c hc using h
  have h3 := hp 3
  let b := basisOfLinearIndependentOfCardEqFinrank h3 (by simp)
  have hb : ∀ i, b i = p ((3 : Fin 4).succAbove i) := fun i => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hs : p 3 = b.repr (p 3) 0 • p 0 + b.repr (p 3) 1 • p 1 + b.repr (p 3) 2 • p 2 := by
    have := (b.sum_repr (p 3)).symm
    rw [Fin.sum_univ_three, hb, hb, hb] at this
    exact this
  generalize b.repr (p 3) 0 = a₀ at hs
  generalize b.repr (p 3) 1 = a₁ at hs
  generalize b.repr (p 3) 2 = a₂ at hs
  have n0 : a₀ ≠ 0 := by
    rintro rfl
    have := Fintype.linearIndependent_iff.1 (hp 0) ![a₁, a₂, -1] (by
      simp only [Fin.sum_univ_three]
      change a₁ • p 1 + a₂ • p 2 + (-1 : ℝ) • p 3 = 0
      rw [hs]; module) 2
    simp at this
  have n1 : a₁ ≠ 0 := by
    rintro rfl
    have := Fintype.linearIndependent_iff.1 (hp 1) ![a₀, a₂, -1] (by
      simp only [Fin.sum_univ_three]
      change a₀ • p 0 + a₂ • p 2 + (-1 : ℝ) • p 3 = 0
      rw [hs]; module) 2
    simp at this
  have n2 : a₂ ≠ 0 := by
    rintro rfl
    have := Fintype.linearIndependent_iff.1 (hp 2) ![a₀, a₁, -1] (by
      simp only [Fin.sum_univ_three]
      change a₀ • p 0 + a₁ • p 1 + (-1 : ℝ) • p 3 = 0
      rw [hs]; module) 2
    simp at this
  have hz : (a₀ * (c 0 - c 3)) • p 0 + (a₁ * (c 1 - c 3)) • p 1 + (a₂ * (c 2 - c 3)) • p 2 = 0 := by
    apply L.injective
    have h1 := hc 3
    rw [hs] at h1
    simp only [map_add, map_smul, hc] at h1
    simp only [map_add, map_smul, map_zero]
    refine Eq.trans ?_ (sub_eq_zero.2 h1)
    module
  have hz' := Fintype.linearIndependent_iff.1 h3
    ![a₀ * (c 0 - c 3), a₁ * (c 1 - c 3), a₂ * (c 2 - c 3)] (by
      simp only [Fin.sum_univ_three]
      exact hz)
  have c0 : c 0 = c 3 := sub_eq_zero.1 ((mul_eq_zero.1 (hz' 0)).resolve_left n0)
  have c1 : c 1 = c 3 := sub_eq_zero.1 ((mul_eq_zero.1 (hz' 1)).resolve_left n1)
  have c2 : c 2 = c 3 := sub_eq_zero.1 ((mul_eq_zero.1 (hz' 2)).resolve_left n2)
  have hall : (L' : V →ₗ[ℝ] V) = c 3 • (L : V →ₗ[ℝ] V) := by
    apply b.ext
    intro i
    rw [hb]
    fin_cases i
    · exact (hc 0).trans (by rw [c0]; rfl)
    · exact (hc 1).trans (by rw [c1]; rfl)
    · exact (hc 2).trans (by rw [c2]; rfl)
  have hall' : ∀ x, L' x = c 3 • L x := fun x => LinearMap.congr_fun hall x
  refine ⟨c 3, fun h0 => ?_, hall'⟩
  have h1 := hall' (p 0)
  rw [h0, zero_smul] at h1
  have h2 : p 0 = 0 := L'.injective (by rw [h1, map_zero])
  exact h3.ne_zero 0 h2

/-- Three places are not enough for this. -/
theorem three_do_not {p : Fin 3 → V} (hp : LinearIndependent ℝ p) :
    ∃ L : V ≃ₗ[ℝ] V, (∀ i, ∃ c : ℝ, 0 < c ∧ L (p i) = c • p i) ∧
      ¬ ∃ c : ℝ, ∀ x, L x = c • x := by
  let b := basisOfLinearIndependentOfCardEqFinrank hp (by simp)
  have hb : ∀ i, b i = p i := fun i => by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let w : Fin 3 → ℝˣ := ![1, 1, Units.mk0 2 two_ne_zero]
  have hL : ∀ i, b.equiv (b.unitsSMul w) (Equiv.refl _) (p i) = (w i : ℝ) • p i := by
    intro i
    rw [← hb, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
    rfl
  refine ⟨b.equiv (b.unitsSMul w) (Equiv.refl _), fun i => ⟨w i, ?_, hL i⟩, ?_⟩
  · fin_cases i <;> simp [w]
  · rintro ⟨c, hc⟩
    have h0 := (hc (p 0)).symm.trans (hL 0)
    have h2 := (hc (p 2)).symm.trans (hL 2)
    have e0 : c = 1 := smul_left_injective ℝ (hp.ne_zero 0) (by simpa [w] using h0)
    have e2 : c = 2 := smul_left_injective ℝ (hp.ne_zero 2) (by simpa [w] using h2)
    norm_num [e0] at e2

/-- If the two half globes are not opposite, their common part contains four places in general
position. -/
theorem exists_general {n m : V} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : m ≠ -n) :
    ∃ p : Fin 4 → V, General p ∧ ∀ i, p i ∈ Half n ∩ Half m := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hk : 0 < 1 + ⟪n, m⟫ := by
    have h1 := neg_le_of_abs_le (abs_real_inner_le_norm n m)
    rw [hn, hm, one_mul] at h1
    refine lt_of_le_of_ne (by linarith) fun h2 => h ?_
    have h3 : ⟪n, m⟫ = -1 := by linarith
    have := (inner_eq_neg_one_iff_of_norm_eq_one hn hm).1 h3
    rw [this, neg_neg]
  have hc0 : n + m ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_right h0)
  have hg : 0 < ‖n + m‖ := norm_pos_iff.2 hc0
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (E := V) (by simp) (v := fun _ => ‖n + m‖⁻¹ • (n + m)) (s := {0})
    ⟨fun _ => by simp only [Set.domRestrict_apply]; rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hg.ne'], fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hb0 : n + m = ‖n + m‖ • b 0 := by
    rw [hb 0 rfl, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hbb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 b.orthonormal
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε < 1 + ⟪n, m⟫ := ⟨(1 + ⟪n, m⟫) / 3, by linarith,
    by linarith⟩
  let s : Fin 4 → ℝ := ![0, ε, 0, ε]
  let t : Fin 4 → ℝ := ![0, 0, ε, ε]
  let q : Fin 4 → V := fun i => (n + m) + s i • b 1 + t i • b 2
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ ε := by intro i; fin_cases i <;> simp [s, hε.le]
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ ε := by intro i; fin_cases i <;> simp [t, hε.le]
  have hpos : ∀ u : V, ‖u‖ = 1 → ⟪u, n + m⟫ = 1 + ⟪n, m⟫ → ∀ i, 0 < ⟪u, q i⟫ := by
    intro u hu h1 i
    have h2 : ∀ j, -1 ≤ ⟪u, b j⟫ := fun j => by
      have := neg_le_of_abs_le (abs_real_inner_le_norm u (b j))
      rwa [hu, b.orthonormal.1 j, one_mul] at this
    simp only [q, inner_add_right u _ (t i • b 2), inner_add_right u _ (s i • b 1),
      inner_smul_right]
    have := mul_nonneg (hs i).1 (neg_le_iff_add_nonneg.1 (h2 1))
    have := mul_nonneg (ht i).1 (neg_le_iff_add_nonneg.1 (h2 2))
    nlinarith [(hs i).2, (ht i).2]
  have hqn : ∀ i, 0 < ⟪n, q i⟫ := hpos n hn (by rw [inner_add_right, hnn])
  have hqm : ∀ i, 0 < ⟪m, q i⟫ := hpos m hm (by
    rw [inner_add_right, hmm, real_inner_comm n m]; ring)
  have hq0 : ∀ i, 0 < ‖q i‖ := fun i => norm_pos_iff.2 fun h0 => by
    have := hqn i; rw [h0, inner_zero_right] at this; exact this.false
  refine ⟨fun i => ‖q i‖⁻¹ • q i, fun i => ?_, fun i => ?_⟩
  · have key : LinearIndependent ℝ (q ∘ i.succAbove) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg0
      have hin : ∀ j, ∑ k, g k * ⟪b j, q (i.succAbove k)⟫ = 0 := by
        intro j
        have := congrArg (fun v => ⟪b j, v⟫) hg0
        simpa [inner_sum, inner_smul_right] using this
      have e0 : ∀ k, ⟪b 0, q k⟫ = ‖n + m‖ := fun k => by
        simp only [q]
        rw [hb0]
        simp only [inner_add_right, inner_smul_right, hbb]
        simp [← hb0]
      have e1 : ∀ k, ⟪b 1, q k⟫ = s k := fun k => by
        simp only [q]
        rw [hb0]
        simp only [inner_add_right, inner_smul_right, hbb]
        simp
      have e2 : ∀ k, ⟪b 2, q k⟫ = t k := fun k => by
        simp only [q]
        rw [hb0]
        simp only [inner_add_right, inner_smul_right, hbb]
        simp
      have h0 := hin 0
      have h1 := hin 1
      have h2 := hin 2
      simp only [e0, e1, e2, Fin.sum_univ_three] at h0 h1 h2
      have h0 : g 0 + g 1 + g 2 = 0 := by
        apply mul_right_cancel₀ hg.ne'
        linear_combination h0
      fin_cases i <;>
        simp [s, t, Fin.succAbove, Fin.lt_def, hε.ne'] at h1 h2 <;>
        intro k <;> fin_cases k <;> simp <;>
        first
          | linarith
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h1)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h2)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination ε * h0 - h1)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination ε * h0 - h2)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h1 - ε * h0)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h1 + h2 - ε * h0)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h2 - ε * h1)
          | (apply mul_right_cancel₀ hε.ne'; linear_combination h1 - ε * h2)
    have := key.units_smul fun k => Units.mk0 (‖q (i.succAbove k)‖⁻¹) (inv_pos.2 (hq0 _)).ne'
    exact this
  · have h1 : ‖‖q i‖⁻¹ • q i‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hq0 i).ne']
    exact ⟨⟨h1, by rw [inner_smul_right]; exact mul_pos (inv_pos.2 (hq0 i)) (hqn i)⟩,
      ⟨h1, by rw [inner_smul_right]; exact mul_pos (inv_pos.2 (hq0 i)) (hqm i)⟩⟩

/-- Assignment `straight-ways`, fourth part. Two sheets touch the globe in `n` and `m`. If `m` is
opposite to `n`, the two maps have no place in common. Otherwise the common part contains four places in
general position. For a place `x` in the common part, the point `y` on the first sheet is moved to the
point `y / ⟨m, y⟩` on the second. If each pilot has coordinates on the sheet, that is, if `T` and `T'` are
linear coordinates of space, then one linear map `L` takes the coordinates of `x` in one system to
those in the other, for all `x`: the change of maps is a projective map. If two projective maps, given by
`L` and `L'`, agree in four places in general position, then `L'` is a multiple of `L`, so that they
agree everywhere. In three such places two different projective maps can agree. -/
theorem two_sheets {n m : V} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    Half n ∩ Half (-n) = ∅ ∧
    (m ≠ -n → ∃ p : Fin 4 → V, General p ∧ ∀ i, p i ∈ Half n ∩ Half m) ∧
    (∀ x ∈ Half n ∩ Half m, 0 < ⟪m, shadow n x⟫ ∧
      shadow m x = (⟪m, shadow n x⟫)⁻¹ • shadow n x) ∧
    (∀ T T' : V ≃ₗ[ℝ] (Fin 3 → ℝ), ∃ L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      ∀ x ∈ Half n ∩ Half m,
        T' (shadow m x) = (⟪m, shadow n x⟫)⁻¹ • L (T (shadow n x))) ∧
    (∀ p : Fin 4 → V, General p → ∀ L L' : V ≃ₗ[ℝ] V,
      (∀ i, ∃ c : ℝ, L' (p i) = c • L (p i)) → ∃ c : ℝ, c ≠ 0 ∧ ∀ x, L' x = c • L x) ∧
    ∀ p : Fin 3 → V, LinearIndependent ℝ p → ∃ L : V ≃ₗ[ℝ] V,
      (∀ i, ∃ c : ℝ, 0 < c ∧ L (p i) = c • p i) ∧ ¬ ∃ c : ℝ, ∀ x, L x = c • x := by
  have hch : ∀ x ∈ Half n ∩ Half m, 0 < ⟪m, shadow n x⟫ ∧
      shadow m x = (⟪m, shadow n x⟫)⁻¹ • shadow n x := by
    rintro x ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    have h3 : ⟪m, shadow n x⟫ = (⟪n, x⟫)⁻¹ * ⟪m, x⟫ := by rw [shadow, inner_smul_right]
    refine ⟨by rw [h3]; positivity, ?_⟩
    rw [h3, shadow, shadow, smul_smul]
    congr 1
    field_simp
  refine ⟨?_, exists_general hn hm, hch, fun T T' => ⟨T.symm.trans T', fun x hx => ?_⟩,
    fun p hp L L' => four_determine hp L L', fun p hp => three_do_not hp⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have := h2.2
    rw [inner_neg_left] at this
    linarith [h1.2]
  · rw [(hch x hx).2]
    simp

/-- A warning for the fourth part. If both pilots know the scale and the point of contact of their
sheet, and see it from the same side, then the change from one map to the other comes from a rotation of space,
and two places are enough: two rotations that agree in two places that are neither the same nor
opposite are the same. -/
theorem two_places_for_a_rotation (R R' : V ≃ₗᵢ[ℝ] V)
    (hR : LinearMap.det (R.toLinearEquiv : V →ₗ[ℝ] V) = 1)
    (hR' : LinearMap.det (R'.toLinearEquiv : V →ₗ[ℝ] V) = 1) {x y : V}
    (hxy : LinearIndependent ℝ ![x, y]) (hx : R x = R' x) (hy : R y = R' y) : R = R' := by
  -- a direction `w` that is orthogonal to `x` and `y`
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (Submodule.span ℝ (Set.range ![x, y]))ᗮ, w ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    have h1 := (Submodule.span ℝ (Set.range ![x, y])).finrank_add_finrank_orthogonal
    rw [h, finrank_bot, finrank_span_eq_card hxy] at h1
    simp at h1
  have hxw : ⟪x, w⟫ = 0 := hw x (Submodule.subset_span ⟨0, rfl⟩)
  have hyw : ⟪y, w⟫ = 0 := hw y (Submodule.subset_span ⟨1, rfl⟩)
  have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.2 hw0
  have hli : LinearIndependent ℝ ![x, y, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three] at hg
    change g 0 • x + g 1 • y + g 2 • w = 0 at hg
    have h2 : g 2 = 0 := by
      have := congrArg (fun v => ⟪v, w⟫) hg
      simp only [inner_add_left, real_inner_smul_left, hxw, hyw, inner_zero_left] at this
      exact (mul_eq_zero.1 (by linarith : g 2 * ⟪w, w⟫ = 0)).resolve_right hww
    rw [h2, zero_smul, add_zero] at hg
    have h3 := Fintype.linearIndependent_iff.1 hxy ![g 0, g 1] (by
      simp only [Fin.sum_univ_two]; exact hg)
    intro i
    fin_cases i
    exacts [h3 0, h3 1, h2]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ⇑b = ![x, y, w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let g : V ≃ₗᵢ[ℝ] V := R.trans R'.symm
  have hgx : g x = x := by simp [g, hx]
  have hgy : g y = y := by simp [g, hy]
  have hgdet : LinearMap.det (g.toLinearEquiv : V →ₗ[ℝ] V) = 1 := by
    have h1 : (R.toLinearEquiv : V →ₗ[ℝ] V) =
        (R'.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ (g.toLinearEquiv : V →ₗ[ℝ] V) := by
      ext v : 1
      simp [g]
    rw [h1, LinearMap.det_comp, hR', one_mul] at hR
    exact hR
  -- `g w` is a multiple of `w`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, g w = c • w := by
    have hs := (b.sum_repr (g w)).symm
    rw [Fin.sum_univ_three, hb] at hs
    change g w = b.repr (g w) 0 • x + b.repr (g w) 1 • y + b.repr (g w) 2 • w at hs
    generalize b.repr (g w) 0 = a₀ at hs
    generalize b.repr (g w) 1 = a₁ at hs
    generalize b.repr (g w) 2 = a₂ at hs
    refine ⟨a₂, ?_⟩
    have h1 : ⟪x, g w⟫ = 0 := by
      have := g.inner_map_map x w
      rwa [hgx, hxw] at this
    have h2 : ⟪y, g w⟫ = 0 := by
      have := g.inner_map_map y w
      rwa [hgy, hyw] at this
    have h3 : a₀ • x + a₁ • y = 0 := by
      have h4 : a₀ • x + a₁ • y = g w - a₂ • w := by rw [hs]; module
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 2 [h4]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1,
        h2, hxw, hyw]
      ring
    rw [hs, h3, zero_add]
  have hdet : c = 1 := by
    have h1 := b.det_comp (g.toLinearEquiv : V →ₗ[ℝ] V) b
    have h2 : (g.toLinearEquiv : V →ₗ[ℝ] V) ∘ b = Function.update b 2 (c • b 2) := by
      funext i
      rw [hb]
      fin_cases i
      · exact hgx
      · exact hgy
      · exact hc
    rw [h2, hgdet, b.det.map_update_smul, Function.update_eq_self, b.det_self] at h1
    simpa using h1
  have hall : (g.toLinearEquiv : V →ₗ[ℝ] V) = LinearMap.id := by
    apply b.ext
    intro i
    rw [hb]
    fin_cases i
    · exact hgx
    · exact hgy
    · exact hc.trans (by rw [hdet, one_smul]; rfl)
  ext1 v
  have h1 : g v = v := LinearMap.congr_fun hall v
  have h2 : R'.symm (R v) = v := h1
  rw [← h2, R'.apply_symm_apply, h2]

/-- Assignment `straight-ways`, fifth part, the easy direction. If one draws the shadows on a sheet and
then applies an affine map without loss, the shortest ways are still whole segments, and different
places have different points. (That there are no other such maps is not certified here.) -/
theorem other_maps {n : V} {W : Type*} [AddCommGroup W] [Module ℝ W] (g : V →ᵃ[ℝ] W)
    (hg : Function.Injective g) :
    Set.InjOn (g ∘ shadow n) (Half n) ∧ ∀ x ∈ Half n, ∀ z ∈ Half n,
      (g ∘ shadow n) '' Way x z = segment ℝ (g (shadow n x)) (g (shadow n z)) := by
  refine ⟨fun x hx y hy h => ?_, fun x hx z hz => ?_⟩
  · rw [← normalize_shadow hx, ← normalize_shadow hy, show shadow n x = shadow n y from hg h]
  · rw [Set.image_comp, shadow_way hx hz, image_segment]

/-! ### The points at infinity -/

/-- Assignment `straight-ways`, the remark in the margin. A line through the middle of the globe, given by
a vector `v` that is not `0`, meets the globe in exactly two places, which are opposite. Every point of
the projective plane, that is, every line through the middle, comes from a place on the globe, and two places
give the same point exactly if they are the same or opposite. -/
theorem two_opposite_places :
    (∀ v : V, v ≠ 0 → ∃ u : V, ‖u‖ = 1 ∧ u ≠ -u ∧
      {x : V | ‖x‖ = 1 ∧ x ∈ Submodule.span ℝ {v}} = {u, -u}) ∧
    (∀ P : Projectivization ℝ V, ∃ (x : V) (h : x ≠ 0), ‖x‖ = 1 ∧ Projectivization.mk ℝ x h = P) ∧
    ∀ (x y : V) (hx : x ≠ 0) (hy : y ≠ 0), ‖x‖ = 1 → ‖y‖ = 1 →
      (Projectivization.mk ℝ x hx = Projectivization.mk ℝ y hy ↔ x = y ∨ x = -y) := by
  have hsign : ∀ (c : ℝ) (x y : V), ‖x‖ = 1 → ‖y‖ = 1 → c • y = x → x = y ∨ x = -y := by
    rintro c x y hx hy rfl
    rw [norm_smul, hy, mul_one, norm_eq_abs] at hx
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (by rw [neg_smul, one_smul])
  have hunit : ∀ v : V, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨fun v hv => ⟨‖v‖⁻¹ • v, hunit v hv, fun h => ?_, ?_⟩, fun P => ?_,
    fun x y hx hy hx1 hy1 => ?_⟩
  · have h2 : (2 : ℝ) • (‖v‖⁻¹ • v) = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel _
    have h0 : ‖v‖⁻¹ • v = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have := hunit v hv
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · ext x
    simp only [Set.mem_ofPred_eq, Submodule.mem_span_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, a, h2⟩
      refine hsign (a * ‖v‖) x _ h1 (hunit v hv) ?_
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), mul_one, h2]
    · rintro (rfl | rfl)
      · exact ⟨hunit v hv, _, rfl⟩
      · exact ⟨by rw [norm_neg, hunit v hv], -‖v‖⁻¹, neg_smul _ _⟩
  · induction P using Projectivization.ind with
    | h v hv =>
      have h1 := hunit v hv
      refine ⟨‖v‖⁻¹ • v, fun h0 => by rw [h0, norm_zero] at h1; exact zero_ne_one h1, h1, ?_⟩
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨_, rfl⟩
  · rw [Projectivization.mk_eq_mk_iff']
    constructor
    · rintro ⟨a, h⟩
      exact hsign a x y hx1 hy1 h
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, by rw [neg_smul, one_smul]⟩

end Arche.Drills.Claims.StraightWays
