import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Triangles between two circles

The plane is `ℂ`. A line is tangent to a circle when its distance from the centre is the radius.
-/

namespace Arche.Lessons.Conics.EulerTriangle
open Complex ComplexConjugate Metric
open scoped Pointwise

/-- The line through `X` and `Y` is tangent to the circle with the centre `c` and the radius `r`. -/
def Tangent (c : ℂ) (r : ℝ) (X Y : ℂ) : Prop := infDist c (line[ℝ, X, Y] : Set ℂ) = r

lemma conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]; simp

lemma mem_line {X Y V : ℂ} :
    V ∈ (line[ℝ, X, Y] : Set ℂ) ↔ ∃ t : ℝ, V = X + t * (Y - X) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun t => ?_
  rw [eq_comm, AffineMap.lineMap_apply]
  simp [add_comm]

/-! ### The unit circle and a real centre -/

/-- Step 1. The distance of `u` from the chord is half the absolute value of the real number
`g u = conj ζ * u + ζ * conj u - conj ζ * (z + w)`, where `ζ² = z w`. -/
lemma distance {z w ζ : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ne : z ≠ w) (hζ : ζ ^ 2 = z * w) (u : ℂ) :
    ∃ g : ℝ, (g : ℂ) = conj ζ * (u + z * w * conj u - z - w) ∧
      infDist u (line[ℝ, z, w] : Set ℂ) = |g| / 2 := by
  have nζ : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ 2 = 1 := by rw [← norm_pow, hζ, norm_mul, hz, hw, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have cz := conj_mul_self hz
  have cw := conj_mul_self hw
  have cζ := conj_mul_self nζ
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have ζ0 : ζ ≠ 0 := by rintro rfl; simp at nζ
  -- `conj ζ * w` is the conjugate of `conj ζ * z`
  have pair : ζ * conj z = conj ζ * w := by
    linear_combination (conj z * conj ζ) * hζ - ζ * conj z * cζ + conj ζ * w * cz
  let g : ℂ → ℝ := fun u => 2 * (conj ζ * u).re - 2 * (conj ζ * z).re
  have hg (u : ℂ) : (g u : ℂ) = conj ζ * (u + z * w * conj u - z - w) := by
    have h1 : ((2 * (conj ζ * u).re : ℝ) : ℂ) = conj ζ * u + ζ * conj u := by
      rw [← Complex.add_conj]; simp
    have h2 : ((2 * (conj ζ * z).re : ℝ) : ℂ) = conj ζ * z + conj ζ * w := by
      rw [← Complex.add_conj, ← pair]; simp
    simp only [g]
    rw [ofReal_sub, h1, h2]
    linear_combination (conj ζ * conj u) * hζ - ζ * conj u * cζ
  refine ⟨g u, hg u, ?_⟩
  -- the line is the set of zeros of `g`
  have line_iff (v : ℂ) : v ∈ (line[ℝ, z, w] : Set ℂ) ↔ g v = 0 := by
    have hv : g v = 0 ↔ v + z * w * conj v - z - w = 0 := by
      rw [← ofReal_eq_zero, hg, mul_eq_zero, or_iff_right (by simpa using ζ0)]
    rw [mem_line, hv]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [map_add, map_mul, map_sub, conj_ofReal]
      linear_combination (w - t * w) * cz + t * z * cw
    · intro h
      have hne : w - z ≠ 0 := sub_ne_zero.2 ne.symm
      have hne' : conj w - conj z ≠ 0 := by
        rw [← map_sub]; exact (map_ne_zero _).2 hne
      have real : conj ((v - z) / (w - z)) = (v - z) / (w - z) := by
        rw [map_div₀, map_sub, map_sub, div_eq_div_iff hne' hne]
        have w0 : w ≠ 0 := by rintro rfl; simp at hw
        refine mul_left_cancel₀ (mul_ne_zero z0 w0) ?_
        linear_combination (w - z) * h - w * (w - z) * cz - (v - z) * z * cw + (v - z) * w * cz
      obtain ⟨t, ht⟩ := conj_eq_iff_real.1 real
      exact ⟨t, by rw [← ht]; field_simp; ring⟩
  have foot : u - (g u / 2 : ℝ) * ζ ∈ (line[ℝ, z, w] : Set ℂ) := by
    rw [line_iff]
    have : conj ζ * (u - (g u / 2 : ℝ) * ζ) = conj ζ * u - ((g u / 2 : ℝ) : ℂ) := by
      linear_combination (-((g u / 2 : ℝ) : ℂ)) * cζ
    simp only [g] at this ⊢
    rw [this, sub_re, ofReal_re]; ring
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem foot).trans_eq ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_mul, nζ, mul_one, norm_real, Real.norm_eq_abs, abs_div,
      abs_two]
  · refine (le_infDist ⟨_, foot⟩).2 fun v hv => ?_
    have h0 := (line_iff v).1 hv
    have h1 : g u = 2 * (conj ζ * (u - v)).re := by
      rw [← sub_zero (g u), ← h0]; simp only [g, mul_sub, sub_re]; ring
    have h2 : |(conj ζ * (u - v)).re| ≤ dist u v := by
      refine (abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_conj, nζ, one_mul, dist_eq_norm]
    rw [h1, abs_mul, abs_two]; linarith

/-- Step 1. The condition for a tangent chord. -/
lemma step_one {z w : ℂ} {d r : ℝ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (ne : z ≠ w) (hr : 0 < r) :
    Tangent d r z w ↔ (d + d * (z * w) - z - w) ^ 2 = 4 * r ^ 2 * (z * w) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (z * w) two_pos
  obtain ⟨g, hg, hdist⟩ := distance hz hw ne hζ d
  have nζ : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ 2 = 1 := by rw [← norm_pow, hζ, norm_mul, hz, hw, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have cζ := conj_mul_self nζ
  have ζ0 : ζ ≠ 0 := by rintro rfl; simp at nζ
  rw [conj_ofReal] at hg
  have h1 : ζ * g = d + d * (z * w) - z - w := by
    rw [hg]; linear_combination (d + z * w * d - z - w) * cζ
  have h2 : |g| / 2 = r ↔ g ^ 2 = 4 * r ^ 2 := by
    rw [show 4 * r ^ 2 = (2 * r) ^ 2 by ring, sq_eq_sq_iff_abs_eq_abs, abs_of_pos (by positivity : 0 < 2 * r)]
    constructor <;> intro h <;> linarith
  rw [Tangent, hdist, h2, ← h1, mul_pow, hζ, mul_comm (4 * (r : ℂ) ^ 2),
    mul_right_inj' (by rw [← hζ]; exact pow_ne_zero 2 ζ0)]
  norm_cast

section
variable {z : ℂ} {d r : ℝ} (hz : ‖z‖ = 1) (hd : 0 ≤ d) (hr : 0 < r) (hdr : d + r < 1)
include hz hd hr hdr

lemma coeff_ne : (d * z - 1 : ℂ) ≠ 0 := by
  intro h
  have : ‖(d * z : ℂ)‖ = 1 := by rw [sub_eq_zero.1 h, norm_one]
  rw [norm_mul, hz, norm_real, Real.norm_eq_abs, abs_of_nonneg hd] at this
  linarith

omit hd hr hdr in
/-- `d z² + d = z x` with `x = 2 d Re z`. -/
lemma x_eq : (d * z ^ 2 + d : ℂ) = z * ((2 * d * z.re : ℝ) : ℂ) := by
  have h : ((2 * d * z.re : ℝ) : ℂ) = d * (z + conj z) := by rw [Complex.add_conj]; push_cast; ring
  rw [h]; linear_combination (-(d : ℂ)) * conj_mul_self hz

omit hr hdr in
lemma abs_x_le : |2 * d * z.re| ≤ 2 * d := by
  have := abs_re_le_norm z
  rw [hz] at this
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * d)]
  nlinarith

/-- Step 2. The tangent of the unit circle at `z` does not meet `D`, so `z` is not a root. -/
lemma self_not_root : (d + d * (z * z) - z - z : ℂ) ^ 2 ≠ 4 * r ^ 2 * (z * z) := by
  intro h
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have hx := x_eq (d := d) hz
  have h1 : z ^ 2 * (((2 * d * z.re : ℝ) : ℂ) - 2) ^ 2 = z ^ 2 * (4 * r ^ 2) := by
    have : (d + d * (z * z) - z - z : ℂ) = z * (((2 * d * z.re : ℝ) : ℂ) - 2) := by
      linear_combination hx
    rw [this] at h; linear_combination h
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 z0) h1
  have h3 : (2 * d * z.re - 2) ^ 2 = 4 * r ^ 2 := by exact_mod_cast h2
  have := abs_le.1 (abs_x_le hz hd)
  nlinarith

/-- Step 2. The two tangents from `z` exist. If `v` is a unit vector on one of them, then the
second end is `-v² conj z`. -/
lemma exists_two : ∃ B B' : ℂ, ‖B‖ = 1 ∧ ‖B'‖ = 1 ∧ B ≠ z ∧ B' ≠ z ∧ B ≠ B' ∧
    Tangent d r z B ∧ Tangent d r z B' := by
  have cz := conj_mul_self hz
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  set m := ‖(d : ℂ) - z‖ with hm
  have hmr : r < m := by
    have := norm_sub_norm_le z (d : ℂ)
    rw [hz, norm_real, Real.norm_eq_abs, abs_of_nonneg hd, norm_sub_rev] at this
    linarith
  have m0 : 0 < m := hr.trans hmr
  have mC : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  set v : ℂ := (d - z) / m with hv
  have nv : ‖v‖ = 1 := by
    rw [hv, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos m0, ← hm, div_self m0.ne']
  have cv := conj_mul_self nv
  have hmv : (d : ℂ) - z = m * v := by rw [hv]; field_simp
  have hmv' : (d : ℂ) - conj z = m * conj v := by
    have := congrArg conj hmv; simpa using this
  set s := r / m with hs
  have s0 : 0 < s := div_pos hr m0
  have s1 : s < 1 := (div_lt_one m0).2 hmr
  have hms : (m : ℂ) * s = r := by rw [hs]; push_cast; field_simp
  set c := √(1 - s ^ 2) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have c2 : (c : ℂ) ^ 2 + s ^ 2 = 1 := by
    have : c ^ 2 + s ^ 2 = 1 := by rw [hc, Real.sq_sqrt (by nlinarith)]; ring
    exact_mod_cast this
  -- the end of the tangent for the sign `σ`
  let B : ℝ → ℂ := fun σ => -(v * (c + σ * s * I)) ^ 2 * conj z
  have key (σ : ℝ) (hσ : (σ : ℂ) ^ 2 = 1) : ‖B σ‖ = 1 ∧ B σ ≠ z ∧ Tangent d r z (B σ) := by
    have nu : ‖(c + σ * s * I : ℂ)‖ = 1 := by
      have h : conj (c + σ * s * I : ℂ) * (c + σ * s * I) = 1 := by
        simp only [map_add, map_mul, conj_ofReal, conj_I]
        linear_combination c2 - (σ : ℂ) ^ 2 * s ^ 2 * I_sq + s ^ 2 * hσ
      rw [mul_comm, mul_conj, normSq_eq_norm_sq] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
    have nB : ‖B σ‖ = 1 := by simp only [B]; rw [norm_mul, norm_neg, norm_pow, norm_mul, nv, nu, norm_conj, hz]; norm_num
    have zB : z * B σ = -(v * (c + σ * s * I)) ^ 2 := by
      simp only [B]; linear_combination (-(v * (c + σ * s * I)) ^ 2) * cz
    have root : (d + d * (z * B σ) - z - B σ : ℂ) ^ 2 = 4 * r ^ 2 * (z * B σ) := by
      have h1 : (d + d * (z * B σ) - z - B σ : ℂ) = -(2 * σ * I) * r * (v * (c + σ * s * I)) := by
        have : (d + d * (z * B σ) - z - B σ : ℂ)
            = (d - z) - (v * (c + σ * s * I)) ^ 2 * (d - conj z) := by
          rw [zB]; simp only [B]; ring
        rw [this, hmv, hmv', ← hms]
        linear_combination (-(m : ℂ) * v * (c + σ * s * I) ^ 2) * cv - (m : ℂ) * v * c2
          + (m : ℂ) * v * s ^ 2 * σ ^ 2 * I_sq - (m : ℂ) * v * s ^ 2 * hσ
      rw [h1, zB]
      linear_combination 4 * (r : ℂ) ^ 2 * (v * (c + σ * s * I)) ^ 2 * (σ ^ 2 * I_sq - hσ)
    have ne : B σ ≠ z := by
      intro h; rw [h] at root; exact self_not_root hz hd hr hdr root
    exact ⟨nB, ne, (step_one hz nB ne.symm hr).2 root⟩
  obtain ⟨a1, a2, a3⟩ := key 1 (by simp)
  obtain ⟨b1, b2, b3⟩ := key (-1) (by simp)
  refine ⟨B 1, B (-1), a1, b1, a2, b2, fun h => ?_, a3, b3⟩
  have h1 : v ^ 2 * conj z * (4 * c * s * I) = 0 := by
    simp only [B] at h; push_cast at h; linear_combination -h
  have v0 : v ≠ 0 := by intro h; rw [h] at nv; simp at nv
  have cC : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have sC : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  exact absurd h1 (by simp [v0, z0, cC, sC])

variable {B B' : ℂ} (nB : ‖B‖ = 1) (nB' : ‖B'‖ = 1) (zB : B ≠ z) (zB' : B' ≠ z) (ne : B ≠ B')
  (tB : Tangent d r z B) (tB' : Tangent d r z B')
include nB nB' zB zB' ne tB tB'

omit hd hdr in
/-- Step 2. The sum and the product of the two roots of the quadratic equation. -/
lemma step_two : (d * z - 1) ^ 2 * (B + B') = 4 * r ^ 2 * z - 2 * (d - z) * (d * z - 1) ∧
    (d * z - 1) ^ 2 * (B * B') = (d - z) ^ 2 := by
  have h1 := (step_one hz nB zB.symm hr).1 tB
  have h2 := (step_one hz nB' zB'.symm hr).1 tB'
  have sum : (d * z - 1) ^ 2 * (B + B') = 4 * r ^ 2 * z - 2 * (d - z) * (d * z - 1) :=
    mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination h1 - h2)
  exact ⟨sum, by linear_combination B * sum - h1⟩

/-- There are no other tangents from `z`. -/
lemma only_two {X : ℂ} (nX : ‖X‖ = 1) (zX : X ≠ z) (tX : Tangent d r z X) : X = B ∨ X = B' := by
  obtain ⟨sum, prod⟩ := step_two hz hr nB nB' zB zB' ne tB tB'
  have h := (step_one hz nX zX.symm hr).1 tX
  have : (d * z - 1) ^ 2 * ((X - B) * (X - B')) = 0 := by linear_combination h - X * sum + prod
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero 2 (coeff_ne hz hd hr hdr))) with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- Step 3. The condition for the third side in terms of `x = 2 d Re z`. -/
lemma step_three : Tangent d r B B' ↔ ((1 - d ^ 2) * (2 - 2 * d * z.re) - 4 * r ^ 2) ^ 2
    = (2 * r * (1 + d ^ 2 - 2 * d * z.re)) ^ 2 := by
  obtain ⟨sum, prod⟩ := step_two hz hr nB nB' zB zB' ne tB tB'
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have hx := x_eq (d := d) hz
  have hc := coeff_ne hz hd hr hdr
  rw [step_one nB nB' ne hr, ← ofReal_inj]
  set x : ℂ := ((2 * d * z.re : ℝ) : ℂ) with hxdef
  have left : (d * z - 1) ^ 2 * (d + d * (B * B') - B - B')
      = z * ((1 - d ^ 2) * (2 - x) - 4 * r ^ 2) := by
    linear_combination d * prod - sum - (1 - (d : ℂ) ^ 2) * hx
  have right : (d - z) * (d * z - 1) = z * (1 + d ^ 2 - x) := by linear_combination -hx
  have cast : (((((1 - d ^ 2) * (2 - 2 * d * z.re) - 4 * r ^ 2) ^ 2 : ℝ) : ℂ)
      = (((2 * r * (1 + d ^ 2 - 2 * d * z.re)) ^ 2 : ℝ) : ℂ)) ↔
      ((1 - d ^ 2) * (2 - x) - 4 * r ^ 2) ^ 2 = (2 * r * (1 + d ^ 2 - x)) ^ 2 := by
    rw [hxdef]; push_cast; rfl
  have e1 : (d * z - 1 : ℂ) ^ 4 * (d + d * (B * B') - B - B') ^ 2
      = z ^ 2 * ((1 - d ^ 2) * (2 - x) - 4 * r ^ 2) ^ 2 := by
    rw [← mul_pow, ← left]; ring
  have e2 : (d * z - 1 : ℂ) ^ 4 * (4 * r ^ 2 * (B * B'))
      = z ^ 2 * (2 * r * (1 + d ^ 2 - x)) ^ 2 := by
    rw [← mul_pow, show z * (2 * r * (1 + d ^ 2 - x)) = 2 * r * ((d - z) * (d * z - 1)) by
      rw [right]; ring]
    linear_combination 4 * (r : ℂ) ^ 2 * (d * z - 1) ^ 2 * prod
  rw [cast, ← mul_right_inj' (pow_ne_zero 4 hc), e1, e2, mul_right_inj' (pow_ne_zero 2 z0)]

omit nB nB' zB zB' ne tB tB' in
/-- Step 4. The condition does not depend on `z`. -/
lemma step_four : ((1 - d ^ 2) * (2 - 2 * d * z.re) - 4 * r ^ 2) ^ 2
    = (2 * r * (1 + d ^ 2 - 2 * d * z.re)) ^ 2 ↔ 1 - d ^ 2 = 2 * r := by
  have hx := abs_le.1 (abs_x_le hz hd)
  set x := 2 * d * z.re
  have f1 : (1 - d ^ 2) * (2 - x) - 4 * r ^ 2 - 2 * r * (1 + d ^ 2 - x)
      = (1 - d ^ 2 - 2 * r) * (2 - x + 2 * r) := by ring
  have f2 : (1 - d ^ 2) * (2 - x) - 4 * r ^ 2 + 2 * r * (1 + d ^ 2 - x)
      = (1 - d ^ 2 + 2 * r) * (2 - x - 2 * r) := by ring
  have p1 : 2 - x + 2 * r ≠ 0 := by linarith
  have p2 : 2 - x - 2 * r ≠ 0 := by linarith
  have p3 : 1 - d ^ 2 + 2 * r ≠ 0 := by nlinarith
  rw [sq_eq_sq_iff_eq_or_eq_neg, ← sub_eq_zero, f1, eq_neg_iff_add_eq_zero, f2]
  simp only [mul_eq_zero, p1, p2, p3, or_false, sub_eq_zero]

end

/-! ### The reduction and the theorem -/

/-- Moving and scaling: `u ↦ κ (u - c₀)`. -/
lemma tangent_map {κ : ℂ} (hκ : κ ≠ 0) (c₀ c X Y : ℂ) (r : ℝ) :
    Tangent (κ * (c - c₀)) (‖κ‖ * r) (κ * (X - c₀)) (κ * (Y - c₀)) ↔ Tangent c r X Y := by
  have himg : (line[ℝ, κ * (X - c₀), κ * (Y - c₀)] : Set ℂ)
      = κ • ((fun u => u - c₀) '' (line[ℝ, X, Y] : Set ℂ)) := by
    ext V
    simp only [mem_line, Set.mem_smul_set, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, by ring⟩
  have hiso : Isometry (fun u : ℂ => u - c₀) := Isometry.of_dist_eq fun x y => by simp
  unfold Tangent
  have h1 := infDist_smul₀ κ ((fun u => u - c₀) '' (line[ℝ, X, Y] : Set ℂ)) (c - c₀)
  have h2 := infDist_image hiso (x := c) (t := (line[ℝ, X, Y] : Set ℂ))
  rw [smul_eq_mul, h2] at h1
  rw [himg, h1,
    mul_right_inj' (norm_ne_zero_iff.2 hκ)]

/-- The factor that makes the outer radius `1` and the inner centre real and not negative. -/
lemma exists_factor (δ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ κ : ℂ, ‖κ‖ = R⁻¹ ∧ κ * δ = ((‖δ‖ / R : ℝ) : ℂ) := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  by_cases h : δ = 0
  · exact ⟨(R : ℂ)⁻¹, by simp [abs_of_pos hR], by simp [h]⟩
  · have hn : (‖δ‖ : ℂ) ≠ 0 := by simpa using h
    refine ⟨conj δ / (‖δ‖ * R), ?_, ?_⟩
    · rw [norm_div, norm_conj, norm_mul, norm_real, norm_real, norm_norm, Real.norm_eq_abs,
        abs_of_pos hR]
      have : ‖δ‖ ≠ 0 := by simpa using h
      field_simp
    · have : conj δ * δ = (‖δ‖ : ℂ) ^ 2 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
      push_cast
      field_simp
      linear_combination this

section
variable {O C : ℂ} {R r : ℝ} (hr : 0 < r) (hin : dist O C + r < R)
include hr hin

/-- The two tangents from `P` exist, and there are no others. -/
theorem two_tangents {P : ℂ} (hP : dist P O = R) : ∃ B B' : ℂ, B ≠ B' ∧
    ∀ X, (dist X O = R ∧ X ≠ P ∧ Tangent C r P X) ↔ (X = B ∨ X = B') := by
  have hR : 0 < R := by linarith [dist_nonneg (x := O) (y := C)]
  obtain ⟨κ, nκ, hκ⟩ := exists_factor (C - O) hR
  have κ0 : κ ≠ 0 := by rw [← norm_ne_zero_iff, nκ]; positivity
  have circ (X : ℂ) : dist X O = R ↔ ‖κ * (X - O)‖ = 1 := by
    rw [norm_mul, nκ, ← dist_eq_norm]
    constructor
    · intro h; rw [h]; field_simp
    · intro h; field_simp at h; exact h
  have hdr : ‖C - O‖ / R + ‖κ‖ * r < 1 := by
    rw [nκ, ← dist_eq_norm, dist_comm]; field_simp; linarith
  have inj (X Y : ℂ) : κ * (X - O) = κ * (Y - O) ↔ X = Y := by
    rw [mul_right_inj' κ0, sub_left_inj]
  have back (b : ℂ) : κ * (κ⁻¹ * b + O - O) = b := by field_simp; ring
  have hr' : 0 < ‖κ‖ * r := by rw [nκ]; positivity
  have hd' : 0 ≤ ‖C - O‖ / R := by positivity
  have hz := (circ P).1 hP
  have tan (X : ℂ) := tangent_map κ0 O C P X r
  rw [hκ] at tan
  obtain ⟨b, b', nb, nb', zb, zb', ne, tb, tb'⟩ := exists_two hz hd' hr' hdr
  refine ⟨κ⁻¹ * b + O, κ⁻¹ * b' + O, ?_, fun X => ?_⟩
  · intro h; apply ne; rw [← back b, h, back]
  rw [← inj X, ← inj X (_ + O), back, back, circ, ← tan, Ne, ← inj X P]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact only_two hz hd' hr' hdr nb nb' zb zb' ne tb tb' h1 h2 h3
  · rintro (h | h) <;> rw [h]
    exacts [⟨nb, zb, tb⟩, ⟨nb', zb', tb'⟩]

/-- geo.conics.euler-triangle.proof: the outer circle has the centre `O` and the radius `R`, the
inner circle has the centre `C` and the radius `r`. The line through the second points `B`, `B'` of
the two tangents from `P` is a tangent if and only if `d² = R² - 2Rr`. -/
theorem eulerTriangle {P B B' : ℂ} (hP : dist P O = R) (hB : dist B O = R) (hB' : dist B' O = R)
    (PB : B ≠ P) (PB' : B' ≠ P) (ne : B ≠ B') (tB : Tangent C r P B) (tB' : Tangent C r P B') :
    Tangent C r B B' ↔ dist O C ^ 2 = R ^ 2 - 2 * R * r := by
  have hR : 0 < R := by linarith [dist_nonneg (x := O) (y := C)]
  obtain ⟨κ, nκ, hκ⟩ := exists_factor (C - O) hR
  have κ0 : κ ≠ 0 := by rw [← norm_ne_zero_iff, nκ]; positivity
  have circ {X : ℂ} (h : dist X O = R) : ‖κ * (X - O)‖ = 1 := by
    rw [norm_mul, nκ, ← dist_eq_norm, h]; field_simp
  have hdr : ‖C - O‖ / R + ‖κ‖ * r < 1 := by
    rw [nκ, ← dist_eq_norm, dist_comm]; field_simp; linarith
  have inj {X Y : ℂ} (h : X ≠ Y) : κ * (X - O) ≠ κ * (Y - O) := by
    rwa [Ne, mul_right_inj' κ0, sub_left_inj]
  have hr' : 0 < ‖κ‖ * r := by rw [nκ]; positivity
  have hd' : 0 ≤ ‖C - O‖ / R := by positivity
  have tan (X Y : ℂ) := tangent_map κ0 O C X Y r
  rw [hκ] at tan
  rw [← tan, step_three (circ hP) hd' hr' hdr (circ hB) (circ hB') (inj PB) (inj PB') (inj ne)
    ((tan _ _).2 tB) ((tan _ _).2 tB'), step_four (circ hP) hd' hr' hdr, nκ, ← dist_eq_norm,
    dist_comm C O]
  field_simp
  constructor <;> intro h <;> linarith

/-- The consequence in the statement: if there is one triangle with its corners on the outer circle
whose sides are tangent to the inner circle, then each point of the outer circle is a corner of
such a triangle. -/
theorem every_point {P B B' : ℂ} (hP : dist P O = R) (hB : dist B O = R) (hB' : dist B' O = R)
    (PB : B ≠ P) (PB' : B' ≠ P) (ne : B ≠ B') (tB : Tangent C r P B) (tB' : Tangent C r P B')
    (tBB' : Tangent C r B B') {Q : ℂ} (hQ : dist Q O = R) :
    ∃ A A' : ℂ, dist A O = R ∧ dist A' O = R ∧ A ≠ Q ∧ A' ≠ Q ∧ A ≠ A' ∧
      Tangent C r Q A ∧ Tangent C r Q A' ∧ Tangent C r A A' := by
  obtain ⟨A, A', hA, h⟩ := two_tangents hr hin hQ
  obtain ⟨a1, a2, a3⟩ := (h A).2 (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := (h A').2 (Or.inr rfl)
  exact ⟨A, A', a1, b1, a2, b2, hA, a3, b3, (eulerTriangle hr hin hQ a1 b1 a2 b2 hA a3 b3).2
    ((eulerTriangle hr hin hP hB hB' PB PB' ne tB tB').1 tBB')⟩

end

end Arche.Lessons.Conics.EulerTriangle
