import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# A sphere that touches a cone and a plane

Certificate for `geo.conics.dandelin.proof`. The space is `EuclideanSpace ℝ (Fin 3)`. The
last section holds lemmas that the certificates of the three sections of the cone share.
-/

namespace Arche.Lessons.Conics.Dandelin

open Real Metric
open scoped RealInnerProductSpace

/-- Euclidean space of dimension three. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The cone with the axis `ℝn` and the half angle `α`. -/
def cone (n : Space) (α : ℝ) : Set Space := {X | ⟪X, n⟫ ^ 2 = cos α ^ 2 * ‖X‖ ^ 2}

/-- The plane `⟨X, m⟩ = δ`. -/
def plane (m : Space) (δ : ℝ) : Set Space := {X | ⟪X, m⟫ = δ}

/-- The sphere with the centre `sn` and the radius `|s| sin α`. -/
noncomputable def tangentSphere (n : Space) (α s : ℝ) : Set Space := sphere (s • n) (|s| * sin α)

/-- The point `F = sn + (δ - sκ)m`, where `κ = ⟨m, n⟩`. -/
noncomputable def foot (n m : Space) (δ s : ℝ) : Space := s • n + (δ - s * ⟪m, n⟫) • m

/-- A circle in space: the points of a plane that have a given positive distance from a
point of this plane. -/
def IsCircle (S : Set Space) : Prop :=
  ∃ (c ν : Space) (r : ℝ), ‖ν‖ = 1 ∧ 0 < r ∧ S = {X | ⟪X - c, ν⟫ = 0 ∧ dist X c = r}

variable {n m : Space} {α δ s : ℝ}

theorem norm_sub_axis_sq (hn : ‖n‖ = 1) (X : Space) (s : ℝ) :
    ‖X - s • n‖ ^ 2 = ‖X‖ ^ 2 - 2 * s * ⟪X, n⟫ + s ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, hn, mul_one, norm_eq_abs, sq_abs]; ring

theorem mem_tangentSphere_iff (hα : 0 < sin α) (X : Space) :
    X ∈ tangentSphere n α s ↔ ‖X - s • n‖ ^ 2 = s ^ 2 * sin α ^ 2 := by
  rw [tangentSphere, mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    sq_abs]

/-- Step 1, first half: `F` is a point of `E`, and Pythagoras in the right triangle `X, F, sn`. -/
theorem step_one_pythagoras (hm : ‖m‖ = 1) (h : |s * ⟪m, n⟫ - δ| = |s| * sin α) :
    foot n m δ s ∈ plane m δ ∧ ∀ X ∈ plane m δ,
      ‖X - s • n‖ ^ 2 = ‖X - foot n m δ s‖ ^ 2 + s ^ 2 * sin α ^ 2 := by
  have hF : ⟪foot n m δ s, m⟫ = δ := by
    rw [foot, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hm,
      real_inner_comm]
    simp
  refine ⟨hF, fun X hX => ?_⟩
  have horth : ⟪X - foot n m δ s, m⟫ = 0 := by
    rw [inner_sub_left, hF, show ⟪X, m⟫ = δ from hX, sub_self]
  have hsq : (δ - s * ⟪m, n⟫) ^ 2 = s ^ 2 * sin α ^ 2 := by
    rw [← sq_abs, abs_sub_comm, h, mul_pow, sq_abs]
  have hsplit : X - s • n = (X - foot n m δ s) + (δ - s * ⟪m, n⟫) • m := by
    rw [foot]; abel
  rw [hsplit, norm_add_sq_real, inner_smul_right, horth, norm_smul, hm, mul_one, norm_eq_abs,
    sq_abs, hsq]
  ring

/-- Step 1. The sphere and the plane have exactly the common point `F`. -/
theorem step_one (hm : ‖m‖ = 1) (hα : 0 < sin α) (h : |s * ⟪m, n⟫ - δ| = |s| * sin α) :
    tangentSphere n α s ∩ plane m δ = {foot n m δ s} := by
  obtain ⟨hF, hpyth⟩ := step_one_pythagoras hm h
  ext X
  rw [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hS, hE⟩
    have := hpyth X hE
    rw [(mem_tangentSphere_iff hα X).1 hS] at this
    have h0 : ‖X - foot n m δ s‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rintro rfl
    refine ⟨(mem_tangentSphere_iff hα _).2 ?_, hF⟩
    rw [hpyth _ hF, sub_self, norm_zero]; ring

/-- Step 2, the square of a binomial on the cone. -/
theorem step_two_square (hn : ‖n‖ = 1) (hc : 0 < cos α) {X : Space} (hX : X ∈ cone n α) :
    ‖X - s • n‖ ^ 2 - s ^ 2 * sin α ^ 2 = (⟪X, n⟫ / cos α - s * cos α) ^ 2 := by
  have hX' : ⟪X, n⟫ ^ 2 = cos α ^ 2 * ‖X‖ ^ 2 := hX
  have h1 : ‖X‖ ^ 2 = ⟪X, n⟫ ^ 2 / cos α ^ 2 := by rw [hX']; field_simp
  rw [norm_sub_axis_sq hn, h1, sin_sq]
  field_simp
  ring

/-- Step 2. The sphere and the cone have in common the points of the cone at the height
`s cos² α`. -/
theorem step_two (hn : ‖n‖ = 1) (hα : 0 < sin α) (hc : 0 < cos α) :
    tangentSphere n α s ∩ cone n α = {X | X ∈ cone n α ∧ ⟪X, n⟫ = s * cos α ^ 2} := by
  ext X
  refine ⟨fun ⟨hS, hC⟩ => ⟨hC, ?_⟩, fun ⟨hC, hh⟩ => ⟨(mem_tangentSphere_iff hα X).2 ?_, hC⟩⟩
  · have := step_two_square (s := s) hn hc hC
    rw [(mem_tangentSphere_iff hα X).1 hS, sub_self] at this
    have h0 := pow_eq_zero_iff two_ne_zero |>.1 this.symm
    field_simp at h0
    linarith
  · have := step_two_square (s := s) hn hc hC
    rw [hh, show s * cos α ^ 2 / cos α - s * cos α = 0 by field_simp; ring] at this
    linarith

/-- On the cone `|X - hn|² = h² tan² α`. -/
theorem radial_sq (hn : ‖n‖ = 1) (hc : 0 < cos α) (X : Space) :
    X ∈ cone n α ↔ ‖X - ⟪X, n⟫ • n‖ ^ 2 = ⟪X, n⟫ ^ 2 * tan α ^ 2 := by
  have e : ‖X - ⟪X, n⟫ • n‖ ^ 2 = ‖X‖ ^ 2 - ⟪X, n⟫ ^ 2 := by
    rw [norm_sub_axis_sq hn]; ring
  rw [e, tan_eq_sin_div_cos, div_pow, sin_sq]
  change ⟪X, n⟫ ^ 2 = cos α ^ 2 * ‖X‖ ^ 2 ↔ _
  field_simp
  constructor <;> intro h <;> linarith

/-- Step 2, end: the common points form a circle with a positive radius. -/
theorem step_two_circle (hn : ‖n‖ = 1) (hα : 0 < sin α) (hc : 0 < cos α) (hs : s ≠ 0) :
    IsCircle {X | X ∈ cone n α ∧ ⟪X, n⟫ = s * cos α ^ 2} := by
  have ht : 0 < tan α := by rw [tan_eq_sin_div_cos]; positivity
  have hh : s * cos α ^ 2 ≠ 0 := by positivity
  refine ⟨(s * cos α ^ 2) • n, n, |s * cos α ^ 2| * tan α, hn, by positivity, ?_⟩
  ext X
  have hin : ⟪X - (s * cos α ^ 2) • n, n⟫ = ⟪X, n⟫ - s * cos α ^ 2 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]; simp
  simp only [Set.mem_ofPred_eq]
  rw [hin, sub_eq_zero, and_comm, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_abs]
  refine and_congr_right fun h => ?_
  rw [radial_sq hn hc, h]

/-- Step 3. For `X` in `E` the first step gives the equation of (c). -/
theorem step_three (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α)
    (h : |s * ⟪m, n⟫ - δ| = |s| * sin α) {X : Space} (hX : X ∈ plane m δ) :
    ‖X - foot n m δ s‖ ^ 2 - (⟪X, n⟫ / cos α - s * cos α) ^ 2 =
      ‖X‖ ^ 2 - ⟪X, n⟫ ^ 2 / cos α ^ 2 := by
  have h1 : ‖X - foot n m δ s‖ ^ 2 = ‖X‖ ^ 2 - 2 * s * ⟪X, n⟫ + s ^ 2 * cos α ^ 2 := by
    have := (step_one_pythagoras hm h).2 X hX
    rw [norm_sub_axis_sq hn, sin_sq] at this
    linarith
  rw [h1]
  field_simp
  ring

/-- Step 3, end: what remains is `0` exactly for the points of the cone. -/
theorem step_three_iff (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hc : 0 < cos α)
    (h : |s * ⟪m, n⟫ - δ| = |s| * sin α) {X : Space} (hX : X ∈ plane m δ) :
    X ∈ cone n α ↔ ‖X - foot n m δ s‖ = |⟪X, n⟫ / cos α - s * cos α| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, ← sub_eq_zero (b := (_ - _) ^ 2),
    step_three hn hm hc h hX, sub_eq_zero]
  change ⟪X, n⟫ ^ 2 = cos α ^ 2 * ‖X‖ ^ 2 ↔ _
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The closing remark of the statement: for `X` on the cone, `|h/cos α - s cos α|` is the
distance from `X`, along the line `ℝX` of the cone, to the common circle. -/
theorem length_on_cone (hc : 0 < cos α) {X : Space} (hX : X ∈ cone n α) :
    (X ≠ 0 → ∃ Y, Y ∈ cone n α ∧ ⟪Y, n⟫ = s * cos α ^ 2 ∧ ∃ t : ℝ, Y = t • X) ∧
    ∀ Y, Y ∈ cone n α → ⟪Y, n⟫ = s * cos α ^ 2 → (∃ t : ℝ, X = t • Y) →
      ‖X - Y‖ = |⟪X, n⟫ / cos α - s * cos α| := by
  have hX' : ⟪X, n⟫ ^ 2 = cos α ^ 2 * ‖X‖ ^ 2 := hX
  constructor
  · intro h0
    have hh : ⟪X, n⟫ ≠ 0 := by
      intro h
      rw [h] at hX'
      have : 0 < cos α ^ 2 * ‖X‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
      linarith
    refine ⟨(s * cos α ^ 2 / ⟪X, n⟫) • X, ?_, ?_, _, rfl⟩
    · change ⟪_, n⟫ ^ 2 = _
      rw [inner_smul_left, norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs, hX']
      simp only [conj_trivial]; ring
    · rw [inner_smul_left]; simp only [conj_trivial]; field_simp
  · rintro Y hY hYn ⟨t, rfl⟩
    have hY' : ⟪Y, n⟫ ^ 2 = cos α ^ 2 * ‖Y‖ ^ 2 := hY
    rw [hYn] at hY'
    have hl : ‖Y‖ ^ 2 = (s * cos α) ^ 2 := by
      have : cos α ^ 2 * ‖Y‖ ^ 2 = cos α ^ 2 * (s * cos α) ^ 2 := by rw [← hY']; ring
      exact mul_left_cancel₀ (by positivity) this
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
      show t • Y - Y = (t - 1) • Y by rw [sub_smul, one_smul], norm_smul, mul_pow, hl,
      norm_eq_abs, sq_abs, inner_smul_left, hYn]
    simp only [conj_trivial]
    field_simp

/-- `geo.conics.dandelin.proof`: the parts (a), (b) and (c). -/
theorem dandelin (n m : Space) (α δ s : ℝ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h0 : 0 < α)
    (h1 : α < π / 2) (_hδ : 0 < δ) (hs : s ≠ 0) (h : |s * ⟪m, n⟫ - δ| = |s| * sin α) :
    tangentSphere n α s ∩ plane m δ = {foot n m δ s} ∧
    tangentSphere n α s ∩ cone n α = {X | X ∈ cone n α ∧ ⟪X, n⟫ = s * cos α ^ 2} ∧
    IsCircle (tangentSphere n α s ∩ cone n α) ∧
    ∀ X ∈ plane m δ,
      ‖X - foot n m δ s‖ ^ 2 - (⟪X, n⟫ / cos α - s * cos α) ^ 2 =
        ‖X‖ ^ 2 - ⟪X, n⟫ ^ 2 / cos α ^ 2 ∧
      (X ∈ cone n α ↔ ‖X - foot n m δ s‖ = |⟪X, n⟫ / cos α - s * cos α|) := by
  have hα : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨step_one hm hα h, step_two hn hα hc, ?_, fun X hX =>
    ⟨step_three hn hm hc h hX, step_three_iff hn hm hc h hX⟩⟩
  rw [step_two hn hα hc]
  exact step_two_circle hn hα hc hs

/-! ### Lemmas for the three sections -/

/-- The components of `X` and `m` orthogonal to `n` give `|δ - hκ| ≤ |h| λ tan α` on the
section, with `λ = √(1 - κ²)`. -/
theorem section_bound (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hα : 0 < sin α) (hc : 0 < cos α)
    {X : Space} (hE : X ∈ plane m δ) (hC : X ∈ cone n α) :
    |δ - ⟪X, n⟫ * ⟪m, n⟫| ≤ |⟪X, n⟫| * (√(1 - ⟪m, n⟫ ^ 2) * tan α) := by
  have ht : 0 < tan α := by rw [tan_eq_sin_div_cos]; positivity
  have hX' : ‖X - ⟪X, n⟫ • n‖ = |⟪X, n⟫| * tan α := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), (radial_sq hn hc X).1 hC, mul_pow, sq_abs]
  have hm' : ‖m - ⟪m, n⟫ • n‖ = √(1 - ⟪m, n⟫ ^ 2) := by
    rw [← sqrt_sq (norm_nonneg (m - ⟪m, n⟫ • n)), norm_sub_axis_sq hn, hm]
    congr 1; ring
  have hin : ⟪X - ⟪X, n⟫ • n, m - ⟪m, n⟫ • n⟫ = δ - ⟪X, n⟫ * ⟪m, n⟫ := by
    have hE' : ⟪X, m⟫ = δ := hE
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, hE', conj_trivial, real_inner_comm m n]
    ring
  calc _ = |⟪X - ⟪X, n⟫ • n, m - ⟪m, n⟫ • n⟫| := by rw [hin]
    _ ≤ ‖X - ⟪X, n⟫ • n‖ * ‖m - ⟪m, n⟫ • n‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hX', hm']; ring

/-- The inequality of Cauchy and Schwarz for the unit vectors `(κ, λ)` and
`(sin α, cos α)`. -/
theorem unit_bound {κ l : ℝ} (h : κ ^ 2 + l ^ 2 = 1) (α : ℝ) : κ * sin α + l * cos α ≤ 1 := by
  nlinarith [sq_nonneg (κ - sin α), sq_nonneg (l - cos α), sin_sq_add_cos_sq α]

/-- `|κ| ≤ 1`, so that `λ² = 1 - κ²`. -/
theorem sq_lambda (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    √(1 - ⟪m, n⟫ ^ 2) ^ 2 = 1 - ⟪m, n⟫ ^ 2 := by
  apply sq_sqrt
  have := abs_real_inner_le_norm m n
  rw [hn, hm, mul_one] at this
  have := (sq_le_one_iff_abs_le_one _).2 this
  linarith

/-- The distance of the two points of contact: `F₁ - F₂ = (s₁ - s₂)(n - κm)`. -/
theorem dist_foot (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (δ s₁ s₂ : ℝ) :
    ‖foot n m δ s₁ - foot n m δ s₂‖ = |s₁ - s₂| * √(1 - ⟪m, n⟫ ^ 2) := by
  have h : foot n m δ s₁ - foot n m δ s₂ = (s₁ - s₂) • (n - ⟪m, n⟫ • m) := by
    simp only [foot]; module
  have h2 : ‖n - ⟪m, n⟫ • m‖ ^ 2 = 1 - ⟪m, n⟫ ^ 2 := by
    rw [norm_sub_axis_sq hm, hn, real_inner_comm]; ring
  rw [h, norm_smul, norm_eq_abs, ← h2, sqrt_sq (norm_nonneg _)]

end Arche.Lessons.Conics.Dandelin
