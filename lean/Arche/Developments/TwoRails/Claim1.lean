import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.infinity.height.two-rails`, stated in the opening and in
the section "Put the zero into the eye".

The space is `ℝ × ℝ × ℝ` with the coordinates `(h, x, y)`, and the eye is `0`. The line through `0`
and a vector `w ≠ 0` is the subspace `ℝ ∙ w` of the multiples of `w`.
-/

open Filter Topology

/-- The space with the coordinates `(h, x, y)`. -/
abbrev Space := ℝ × ℝ × ℝ

/-- The ground, the plane `h = 1`. -/
def ground : Set Space := {w | w.1 = 1}

/-- The glass, the plane `y = 1`. -/
def glass : Set Space := {w | w.2.2 = 1}

/-- The picture on the glass of the point `(1, x, y)` of the ground. -/
noncomputable def picture (x y : ℝ) : Space := (1 / y, x / y, 1)

/-- The line through `0` and `(1, x, y)`, for `y ≠ 0`, meets the glass exactly in the picture. -/
theorem line_glass (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ((ℝ ∙ ((1, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass = {picture x y} := by
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton, glass,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, picture]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    have h : a * y = 1 := h
    obtain rfl : a = 1 / y := by rw [eq_div_iff hy, h]
    ext <;> simp [hy, div_eq_inv_mul]
  · rintro rfl
    exact ⟨⟨1 / y, by ext <;> simp [hy, div_eq_inv_mul]⟩, rfl⟩

/-- For `h ≠ 0` the line through `0` and `(h, x, y)` meets the ground exactly in `(1, x/h, y/h)`. -/
theorem line_ground {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    ((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ ground = {(1, x / h, y / h)} := by
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton, ground,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, e⟩
    have e : a * h = 1 := e
    obtain rfl : a = 1 / h := by rw [eq_div_iff hh, e]
    ext <;> simp [hh, div_eq_inv_mul]
  · rintro rfl
    exact ⟨⟨1 / h, by ext <;> simp [hh, div_eq_inv_mul]⟩, rfl⟩

/-- For `h = 0` all multiples have the height 0, and the line does not meet the ground. -/
theorem line_no_ground (x y : ℝ) :
    ((ℝ ∙ ((0, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ ground = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨hw, e⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have e : a * 0 = 1 := e
  simp at e

/-- For `y ≠ 0` the line through `0` and `(h, x, y)` meets the glass exactly in `(h/y, x/y, 1)`. -/
theorem any_line_glass (h x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass = {(h / y, x / y, 1)} := by
  ext w
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton, glass,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, e⟩
    have e : a * y = 1 := e
    obtain rfl : a = 1 / y := by rw [eq_div_iff hy, e]
    ext <;> simp [hy, div_eq_inv_mul]
  · rintro rfl
    exact ⟨⟨1 / y, by ext <;> simp [hy, div_eq_inv_mul]⟩, rfl⟩

/-- For `y = 0` the line through `0` and `(h, x, y)` does not meet the glass. -/
theorem line_no_glass (h x : ℝ) :
    ((ℝ ∙ ((h, x, 0) : Space) : Submodule ℝ Space) : Set Space) ∩ glass = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨hw, e⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have e : a * 0 = 1 := e
  simp at e

/-- Of the lines of the height `0` only the one through `(0, 1, 0)` does not meet the glass. -/
theorem only_one {x y : ℝ} (h0 : ((0, x, y) : Space) ≠ 0) :
    ((ℝ ∙ ((0, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass = ∅ ↔
      (ℝ ∙ ((0, x, y) : Space) : Submodule ℝ Space) = ℝ ∙ ((0, 1, 0) : Space) := by
  constructor
  · intro h
    obtain rfl : y = 0 := by
      by_contra hy
      rw [any_line_glass 0 x hy] at h
      exact (Set.singleton_nonempty _).ne_empty h
    have hx : x ≠ 0 := by
      rintro rfl
      exact h0 rfl
    rw [show ((0, x, 0) : Space) = x • ((0, 1, 0) : Space) by ext <;> simp]
    exact Submodule.span_singleton_smul_eq hx.isUnit _
  · intro h
    rw [h]
    exact line_no_glass 0 1

/-- The pictures of the points of the line with a fixed `x` tend to `(0, 0, 1)`. -/
theorem picture_tendsto (x : ℝ) : Tendsto (picture x) atTop (𝓝 ((0, 0, 1) : Space)) :=
  (tendsto_const_nhds.div_atTop tendsto_id).prodMk_nhds
    ((tendsto_const_nhds.div_atTop tendsto_id).prodMk_nhds tendsto_const_nhds)

/-- The claim `m1`. -/
theorem certificate :
    -- for `y > 0` the line through `0` and `(1, x, y)` meets the glass exactly in `(1/y, x/y, 1)`
    (∀ x y : ℝ, 0 < y →
      ((ℝ ∙ ((1, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass =
        {(1 / y, x / y, 1)}) ∧
    -- a line through `0`, spanned by `(h, x, y) ≠ 0`, meets the ground in exactly one point,
    -- `(1, x/h, y/h)`, if `h ≠ 0`, and in no point if `h = 0`
    (∀ h x y : ℝ, ((h, x, y) : Space) ≠ 0 →
      (h ≠ 0 → ((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ ground =
        {(1, x / h, y / h)}) ∧
      (h = 0 → ((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ ground = ∅)) ∧
    -- the same line meets the glass exactly if `y ≠ 0`, and then only in `(h/y, x/y, 1)`
    (∀ h x y : ℝ, ((h, x, y) : Space) ≠ 0 →
      ((((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass).Nonempty ↔ y ≠ 0) ∧
      (y ≠ 0 → ((ℝ ∙ ((h, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass =
        {(h / y, x / y, 1)})) ∧
    -- of the lines with `h = 0` only the one through `(0, 1, 0)` does not meet the glass
    (∀ x y : ℝ, ((0, x, y) : Space) ≠ 0 →
      (((ℝ ∙ ((0, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass = ∅ ↔
        (ℝ ∙ ((0, x, y) : Space) : Submodule ℝ Space) = ℝ ∙ ((0, 1, 0) : Space))) ∧
    -- and the others make the horizon: they meet the glass in the points `(0, x, 1)`, and in all of them
    (⋃ w ∈ {w : Space | w ≠ 0 ∧ w.1 = 0},
      ((ℝ ∙ w : Submodule ℝ Space) : Set Space) ∩ glass) = {w | w.1 = 0 ∧ w.2.2 = 1} ∧
    -- the pictures `(1/y, 1/y, 1)` and `(1/y, -1/y, 1)` of the points of the rails `x = 1` and
    -- `x = -1` tend to `(0, 0, 1)` as `y` tends to infinity
    (Tendsto (fun y : ℝ => ((1 / y, 1 / y, 1) : Space)) atTop (𝓝 (0, 0, 1)) ∧
      Tendsto (fun y : ℝ => ((1 / y, -1 / y, 1) : Space)) atTop (𝓝 (0, 0, 1))) ∧
    -- the line through `(0, 0, 1)` does not meet the ground
    ((ℝ ∙ ((0, 0, 1) : Space) : Submodule ℝ Space) : Set Space) ∩ ground = ∅ ∧
    -- the points at the depth `y > 0` of both rails are seen at the height `1/y`
    (∀ y : ℝ, 0 < y → ∀ x : ℝ, x = 1 ∨ x = -1 →
      ∀ w ∈ ((ℝ ∙ ((1, x, y) : Space) : Submodule ℝ Space) : Set Space) ∩ glass, w.1 = 1 / y) ∧
    -- and so is every point `(1, x, k)` of the sleeper at `y = k`, for `k = 1, 2, 3, ...`
    (∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      ∀ w ∈ ((ℝ ∙ ((1, x, (k : ℝ)) : Space) : Submodule ℝ Space) : Set Space) ∩ glass,
        w.1 = 1 / (k : ℝ)) := by
  refine ⟨fun x y hy => line_glass x hy.ne', fun h x y _ => ⟨fun hh => line_ground hh x y, ?_⟩,
    fun h x y _ => ⟨⟨?_, fun hy => ?_⟩, any_line_glass h x⟩, fun x y => only_one, ?_, ⟨picture_tendsto 1, picture_tendsto (-1)⟩, line_no_ground 0 1, ?_, ?_⟩
  · rintro rfl
    exact line_no_ground x y
  · rintro ⟨w, hw⟩ rfl
    rw [line_no_glass] at hw
    exact hw
  · rw [any_line_glass h x hy]
    exact Set.singleton_nonempty _
  · ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨v, ⟨-, hv⟩, hw, hg⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨by simp [hv], hg⟩
    · rintro ⟨h1, h2⟩
      refine ⟨w, ⟨?_, h1⟩, Submodule.mem_span_singleton_self w, h2⟩
      rintro rfl
      simp at h2
  · intro y hy x _ w hw
    rw [line_glass x hy.ne'] at hw
    rw [Set.mem_singleton_iff.1 hw, picture]
  · intro k hk x w hw
    rw [line_glass x (by positivity)] at hw
    rw [Set.mem_singleton_iff.1 hw, picture]

end Arche.Developments.TwoRails.Claim1
