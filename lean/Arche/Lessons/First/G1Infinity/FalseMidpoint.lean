import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Arche.Lessons.First.G1Affine.Lines
import Arche.Lessons.First.G1Infinity.Projection

set_option autoImplicit false

/-!
A central projection between two lines of a real plane need not keep midpoints: the view from
`Z = (0, 1)` of the line `y = 0` on the line `y = x`.
-/

namespace Arche.Lessons.First.G1Infinity.FalseMidpoint

open Projectivization
open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Lines (line IsLine)
open Arche.Lessons.First.G1Infinity.AffineMaps
open Arche.Lessons.First.G1Infinity.Projection (cone)

/-- The claim `geo.infinity.false-midpoint`. A real plane is an affine space over `ℝ` whose direction
has the dimension 2, and `line ℝ Z (A -ᵥ Z)` is the line `ZA`. -/
def Claim : Prop :=
  ∀ (V X : Type) [AddCommGroup V] [Module ℝ V] [AddTorsor V X], Module.finrank ℝ V = 2 →
    ∀ l l' : Set X, IsLine ℝ l → IsLine ℝ l' → ∀ Z : X, Z ∉ l → Z ∉ l' →
    ∀ A ∈ l, ∀ B ∈ l, ∀ M : X, M = midpoint ℝ A B →
    ∀ A' ∈ l', ∀ B' ∈ l', ∀ M' ∈ l', A' ∈ line ℝ Z (A -ᵥ Z) → B' ∈ line ℝ Z (B -ᵥ Z) →
      M' ∈ line ℝ Z (M -ᵥ Z) → M' = midpoint ℝ A' B'

/-- The centre `(0, 1)`. -/
def Z₀ : ℝ × ℝ := (0, 1)

/-- The line `y = 0`. -/
def road : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- The line `y = x`. -/
def screen : Set (ℝ × ℝ) := {p | p.2 = p.1}

theorem road_isLine : IsLine ℝ road := by
  refine ⟨(0, 0), (1, 0), by simp, ?_⟩
  ext ⟨x, y⟩
  simp [road, line]

theorem screen_isLine : IsLine ℝ screen := by
  refine ⟨(0, 0), (1, 1), by simp, ?_⟩
  ext ⟨x, y⟩
  simp [screen, line, eq_comm]

/-- The points on the line from `Z` to `(t, 0)` are the points `(s t, 1 - s)`. -/
theorem mem_ray (t : ℝ) (R : ℝ × ℝ) :
    R ∈ line ℝ Z₀ ((t, 0) -ᵥ Z₀) ↔ ∃ s : ℝ, R = (s * t, 1 - s) := by
  simp only [line, Set.mem_ofPred_eq, Z₀, vsub_eq_sub, vadd_eq_add]
  refine exists_congr fun s => ?_
  have h : s • (((t, 0) : ℝ × ℝ) - (0, 1)) + (0, 1) = (s * t, 1 - s) := by
    ext <;> simp; ring
  rw [h]

/-- For `t ≥ 0` the ray from `Z` to `(t, 0)` meets the line `y = x` exactly in
`(t / (1 + t), t / (1 + t))`, for the parameter `s = 1 / (1 + t)`. -/
theorem picture {t : ℝ} (ht : 0 ≤ t) (R : ℝ × ℝ) :
    R ∈ line ℝ Z₀ ((t, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (t / (1 + t), t / (1 + t)) := by
  have h0 : 1 + t ≠ 0 := by positivity
  rw [mem_ray]
  constructor
  · rintro ⟨⟨s, rfl⟩, h⟩
    have h1 : 1 - s = s * t := h
    have hs : s = 1 / (1 + t) := by field_simp; linear_combination -h1
    subst hs
    ext <;> field_simp
    ring
  · rintro rfl
    exact ⟨⟨1 / (1 + t), by ext <;> field_simp; ring⟩, rfl⟩

/-- If the second line is the parallel `y = c`, the picture of `(t, 0)` is its image under the
homothety with the centre `Z` and the ratio `1 - c`. -/
theorem parallel_picture (c t : ℝ) (R : ℝ × ℝ) :
    R ∈ line ℝ Z₀ ((t, 0) -ᵥ Z₀) ∧ R.2 = c ↔ R = AffineMap.homothety Z₀ (1 - c) (t, 0) := by
  have h : AffineMap.homothety Z₀ (1 - c) ((t, 0) : ℝ × ℝ) = ((1 - c) * t, c) := by
    rw [AffineMap.homothety_apply]; ext <;> simp [Z₀]
  rw [mem_ray, h]
  constructor
  · rintro ⟨⟨s, rfl⟩, h1⟩
    have h2 : s = 1 - c := by linear_combination -h1
    rw [h2]; ext <;> simp
  · rintro rfl
    exact ⟨⟨1 - c, by simp⟩, rfl⟩

/-- In the completed plane, the line through `Z` and the point at infinity `K (0, (1, 0))` of the line
`y = 0` meets the completion of the line `y = x` exactly in the point `(1, 1)`. -/
theorem infinity_picture (q : ℙ ℝ (ℝ × (ℝ × ℝ))) :
    q ∈ Projection.line (dirPt ℝ ((1, 0) : ℝ × ℝ) (by simp)) (pt ℝ (0 : ℝ × ℝ) Z₀) ∧
      q ∈ flat (cone (0 : ℝ × ℝ) (0 : ℝ × ℝ) (Submodule.span ℝ {((1, 1) : ℝ × ℝ)})) ↔
    q = pt ℝ (0 : ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  induction q using Projectivization.ind with | h w hw =>
  rw [dirPt, pt, Projection.mk_mem_line, mk_mem_flat, Projection.mem_cone,
    Submodule.mem_span_singleton, pt, mk_eq_mk_iff']
  obtain ⟨t, x, y⟩ := w
  constructor
  · rintro ⟨⟨a, b, h⟩, c, hc⟩
    simp [Z₀, Prod.ext_iff] at h hc
    refine ⟨t, ?_⟩
    simp only [vsub_eq_sub, sub_zero, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq, true_and]
    constructor <;> linarith [h.1, h.2.1, h.2.2, hc.1, hc.2]
  · rintro ⟨a, h⟩
    simp [Prod.ext_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨a, a, by simp [Z₀]⟩, a, by simp⟩

/-- Certifies `geo.infinity.false-midpoint.witness`. The two lines and `Z` satisfy the hypotheses, the
picture of `(t, 0)` is computed for `t ≥ 0`, the points `A = (0, 0)`, `M = (1, 0)`, `B = (2, 0)` have
pictures with the first coordinates `0`, `1/2`, `2/3`, and the midpoint of `A'`, `B'` has the first
coordinate `1/3`. So the claim is false. The last three parts are the remarks: a parallel `y = c` gives
a homothety, which keeps midpoints, and here the point at infinity goes to `(1, 1)`. -/
theorem witness :
    (IsLine ℝ road ∧ IsLine ℝ screen ∧ Z₀ ∉ road ∧ Z₀ ∉ screen) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ R, R ∈ line ℝ Z₀ ((t, 0) -ᵥ Z₀) ∧ R ∈ screen ↔
      R = (t / (1 + t), t / (1 + t))) ∧
    (((1, 0) : ℝ × ℝ) = midpoint ℝ (0, 0) (2, 0) ∧
      (∀ R, R ∈ line ℝ Z₀ ((0, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (0, 0)) ∧
      (∀ R, R ∈ line ℝ Z₀ ((1, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (1 / 2, 1 / 2)) ∧
      (∀ R, R ∈ line ℝ Z₀ ((2, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (2 / 3, 2 / 3)) ∧
      midpoint ℝ ((0, 0) : ℝ × ℝ) (2 / 3, 2 / 3) = (1 / 3, 1 / 3) ∧
      ((1 / 2, 1 / 2) : ℝ × ℝ) ≠ (1 / 3, 1 / 3)) ∧
    ¬ Claim ∧
    (∀ c t : ℝ, ∀ R, R ∈ line ℝ Z₀ ((t, 0) -ᵥ Z₀) ∧ R.2 = c ↔
      R = AffineMap.homothety Z₀ (1 - c) (t, 0)) ∧
    (∀ (c : ℝ) (A B : ℝ × ℝ), AffineMap.homothety Z₀ (1 - c) (midpoint ℝ A B) =
      midpoint ℝ (AffineMap.homothety Z₀ (1 - c) A) (AffineMap.homothety Z₀ (1 - c) B)) ∧
    (∀ q : ℙ ℝ (ℝ × (ℝ × ℝ)),
      q ∈ Projection.line (dirPt ℝ ((1, 0) : ℝ × ℝ) (by simp)) (pt ℝ (0 : ℝ × ℝ) Z₀) ∧
        q ∈ flat (cone (0 : ℝ × ℝ) (0 : ℝ × ℝ) (Submodule.span ℝ {((1, 1) : ℝ × ℝ)})) ↔
      q = pt ℝ (0 : ℝ × ℝ) ((1, 1) : ℝ × ℝ)) := by
  have hZ : Z₀ ∉ road := by simp [Z₀, road]
  have hZ' : Z₀ ∉ screen := by simp [Z₀, screen]
  have hM : ((1, 0) : ℝ × ℝ) = midpoint ℝ (0, 0) (2, 0) := by
    ext <;> simp [midpoint_eq_smul_add]
  have hA' : ∀ R, R ∈ line ℝ Z₀ ((0, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (0, 0) := fun R => by
    rw [picture le_rfl]; norm_num
  have hM' : ∀ R, R ∈ line ℝ Z₀ ((1, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (1 / 2, 1 / 2) := fun R => by
    rw [picture zero_le_one]; norm_num
  have hB' : ∀ R, R ∈ line ℝ Z₀ ((2, 0) -ᵥ Z₀) ∧ R ∈ screen ↔ R = (2 / 3, 2 / 3) := fun R => by
    rw [picture zero_le_two]; norm_num
  have hmid : midpoint ℝ ((0, 0) : ℝ × ℝ) (2 / 3, 2 / 3) = (1 / 3, 1 / 3) := by
    ext <;> norm_num [midpoint_eq_smul_add]
  have hne : ((1 / 2, 1 / 2) : ℝ × ℝ) ≠ (1 / 3, 1 / 3) := by norm_num
  refine ⟨⟨road_isLine, screen_isLine, hZ, hZ'⟩, fun t ht R => picture ht R,
    ⟨hM, hA', hM', hB', hmid, hne⟩, fun h => ?_, parallel_picture,
    fun c A B => AffineMap.map_midpoint _ A B, infinity_picture⟩
  obtain ⟨a1, a2⟩ := (hA' _).2 rfl
  obtain ⟨m1, m2⟩ := (hM' _).2 rfl
  obtain ⟨b1, b2⟩ := (hB' _).2 rfl
  have h1 := h (ℝ × ℝ) (ℝ × ℝ) (by simp) road screen road_isLine screen_isLine Z₀ hZ hZ' (0, 0) rfl
    (2, 0) rfl (1, 0) hM _ a2 _ b2 _ m2 a1 b1 m1
  exact hne (h1.trans hmid)

end Arche.Lessons.First.G1Infinity.FalseMidpoint
