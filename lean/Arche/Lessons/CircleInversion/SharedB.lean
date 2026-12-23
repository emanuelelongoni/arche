import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Common lemmas on circles of the plane, as sets of points: their equations, the common points of
two of them, and the fact that a circle determines its centre and radius. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.SharedB
open Complex Metric

lemma normSqXY (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; ring

lemma normEq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) : ‖z‖ = r ↔ z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
  rw [← normSqXY, sq_eq_sq₀ (norm_nonneg _) hr]

lemma memSphere {z a : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ sphere a r ↔ (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_norm, normEq hr, sub_re, sub_im]

/-- A circle determines its centre and its radius. -/
lemma sphereInj {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : sphere a r = sphere b s) :
    a = b ∧ r = s := by
  have m (z : ℂ) (hz : (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 = r ^ 2) :
      (z.re - b.re) ^ 2 + (z.im - b.im) ^ 2 = s ^ 2 :=
    (memSphere hs.le).mp (h ▸ (memSphere hr.le).mpr hz)
  have h₁ := m ⟨a.re + r, a.im⟩ (by simp)
  have h₂ := m ⟨a.re - r, a.im⟩ (by simp)
  have h₃ := m ⟨a.re, a.im + r⟩ (by simp)
  have h₄ := m ⟨a.re, a.im - r⟩ (by simp)
  simp only at h₁ h₂ h₃ h₄
  have x : a.re = b.re := by
    have : r * (a.re - b.re) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hr.ne']
  have y : a.im = b.im := by
    have : r * (a.im - b.im) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hr.ne']
  refine ⟨Complex.ext x y, ?_⟩
  rw [x, y] at h₁
  exact (sq_eq_sq₀ hr.le hs.le).mp (by linarith)

/-- The number that decides how many common points two circles have. -/
def height (d r s : ℝ) := r ^ 2 / d ^ 2 - ((d ^ 2 + r ^ 2 - s ^ 2) / (2 * d ^ 2)) ^ 2

/-- The common points of two circles with different centres `o`, `x`, in the coordinate in which
`o` is 0 and `x` is 1. -/
lemma common {o x : ℂ} (n : x ≠ o) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (w : ℂ) :
    (o + (x - o) * w ∈ sphere o r ∧ o + (x - o) * w ∈ sphere x s) ↔
    w.re = (‖x - o‖ ^ 2 + r ^ 2 - s ^ 2) / (2 * ‖x - o‖ ^ 2) ∧
      w.im ^ 2 = height ‖x - o‖ r s := by
  have d : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr n)
  have e₁ : o + (x - o) * w - o = (x - o) * w := by ring
  have e₂ : o + (x - o) * w - x = (x - o) * (w - 1) := by ring
  rw [mem_sphere_iff_norm, mem_sphere_iff_norm, e₁, e₂,
    ← sq_eq_sq₀ (norm_nonneg _) hr, ← sq_eq_sq₀ (norm_nonneg _) hs, norm_mul, norm_mul, mul_pow,
    mul_pow, normSqXY w, normSqXY (w - 1), sub_re, sub_im, one_re, one_im, height]
  generalize ‖x - o‖ = D at d
  constructor
  · rintro ⟨h, k⟩
    have e : w.re = (D ^ 2 + r ^ 2 - s ^ 2) / (2 * D ^ 2) := by
      field_simp; nlinarith
    refine ⟨e, ?_⟩
    rw [← e, ← h]; field_simp; ring
  · rintro ⟨h, k⟩
    have k' : D ^ 2 * (w.re ^ 2 + w.im ^ 2) = r ^ 2 := by
      rw [k, h]; field_simp; ring
    have h' : 2 * D ^ 2 * w.re = D ^ 2 + r ^ 2 - s ^ 2 := by rw [h]; field_simp
    exact ⟨k', by linear_combination k' - h'⟩

lemma coordinate {o x : ℂ} (n : x ≠ o) (z : ℂ) : z = o + (x - o) * ((z - o) / (x - o)) := by
  field_simp [sub_ne_zero.mpr n]; ring

lemma heightFactor {d r s : ℝ} (hd : 0 < d) :
    height d r s * (4 * d ^ 4) = ((d + r) ^ 2 - s ^ 2) * (s ^ 2 - (d - r) ^ 2) := by
  unfold height; field_simp; ring

/-- Two circles with different centres have exactly one common point if and only if the height
is 0. -/
lemma oneCommon {o x : ℂ} (n : x ≠ o) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃! z, z ∈ sphere o r ∧ z ∈ sphere x s) ↔ height ‖x - o‖ r s = 0 := by
  have nz := sub_ne_zero.mpr n
  constructor
  · rintro ⟨z, h, u⟩
    dsimp only at h u
    rw [coordinate n z, common n hr hs] at h
    generalize hw : (z - o) / (x - o) = w at h
    have := u (o + (x - o) * ⟨w.re, -w.im⟩) ((common n hr hs _).mpr (by simpa using h))
    rw [coordinate n z, hw, add_right_inj, mul_right_inj' nz] at this
    have := congrArg im this
    simp only at this
    rw [← h.2, show w.im = 0 by linarith]; simp
  · intro h
    refine ⟨o + (x - o) * ⟨_, 0⟩, (common n hr hs _).mpr ⟨rfl, by simp [h]⟩, ?_⟩
    intro z hz
    rw [coordinate n z] at hz ⊢
    obtain ⟨a, b⟩ := (common n hr hs _).mp hz
    congr 2
    exact Complex.ext a (by rw [h] at b; simpa using b)

/-- Two circles with different centres and positive height have two different common points. -/
lemma twoCommon {o x : ℂ} (n : x ≠ o) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : 0 < height ‖x - o‖ r s) :
    ∃ u v, u ≠ v ∧ (u ∈ sphere o r ∧ u ∈ sphere x s) ∧ (v ∈ sphere o r ∧ v ∈ sphere x s) := by
  refine ⟨o + (x - o) * ⟨_, √(height ‖x - o‖ r s)⟩, o + (x - o) * ⟨_, -√(height ‖x - o‖ r s)⟩, ?_,
    (common n hr hs _).mpr ⟨rfl, Real.sq_sqrt h.le⟩,
    (common n hr hs _).mpr ⟨rfl, by simp [Real.sq_sqrt h.le]⟩⟩
  intro e
  rw [add_right_inj, mul_right_inj' (sub_ne_zero.mpr n)] at e
  have := congrArg im e
  simp only at this
  linarith [Real.sqrt_pos.mpr h]

end Arche.Lessons.CircleInversion.SharedB
