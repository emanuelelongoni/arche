import Arche.Developments.SquaredPaper.Claim1
import Arche.Lessons.PlaneGeometry.LatticeTriangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.SquaredPaper.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.motions.right-angle.squared-paper`, stated in the section
"The triangle that cannot be", with its margin note and the pause.

The plane is `ℂ`, with the point `(x, y)` written `⟨x, y⟩`, as in `Claim1`. The area of a triangle is
the Lebesgue measure of the convex hull of its corners.
-/

open scoped RealInnerProductSpace
open Arche.Lessons.Triangles.TriangleArea (area area_eq)
open Arche.Developments.SquaredPaper.Claim1 (IsSquare inner_eq dist_sq)

/-- A crossing of the squared paper: a point with integer coordinates. -/
def Crossing (P : ℂ) : Prop := ∃ x y : ℤ, P = ⟨x, y⟩

/-- The turn around `M` by the angle `t`. -/
noncomputable def turn (t : ℝ) (M P : ℂ) : ℂ := M + Complex.exp (t * Complex.I) * (P - M)

theorem turn_eq (t : ℝ) (M P : ℂ) : turn t M P =
    ⟨M.re + (Real.cos t * (P.re - M.re) - Real.sin t * (P.im - M.im)),
      M.im + (Real.cos t * (P.im - M.im) + Real.sin t * (P.re - M.re))⟩ := by
  apply Complex.ext <;>
    simp [turn, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem norm_sq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← dist_zero_right, dist_sq]; simp

theorem area_zero (a b c d : ℝ) : area 0 ⟨a, b⟩ ⟨c, d⟩ = |a * d - b * c| / 2 := by
  rw [area_eq]; simp [Arche.Lessons.Triangles.Centres.det]

/-- The margin note: the height over the side `u`. The number `t` marks its foot `t u`. -/
theorem height {a b c d : ℝ} (hu : (⟨a, b⟩ : ℂ) ≠ 0) :
    (∃! t : ℝ, ⟪(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩, ⟨a, b⟩⟫ = 0) ∧
    ∀ t h : ℝ, ⟪(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩, ⟨a, b⟩⟫ = 0 → h = ‖(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩‖ →
      h ^ 2 = ‖(⟨c, d⟩ : ℂ)‖ ^ 2 - ⟪(⟨a, b⟩ : ℂ), ⟨c, d⟩⟫ ^ 2 / ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ∧
      ‖(⟨a, b⟩ : ℂ)‖ ^ 2 * h ^ 2 = (a * d - b * c) ^ 2 ∧
      area 0 ⟨a, b⟩ ⟨c, d⟩ = ‖(⟨a, b⟩ : ℂ)‖ * h / 2 := by
  have n0 : 0 < a ^ 2 + b ^ 2 := norm_sq a b ▸ pow_pos (norm_pos_iff.2 hu) 2
  have key : ∀ t : ℝ, ⟪(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩, ⟨a, b⟩⟫ = a * c + b * d - t * (a ^ 2 + b ^ 2) := by
    intro t; rw [inner_eq]; simp; ring
  refine ⟨⟨(a * c + b * d) / (a ^ 2 + b ^ 2), ?_, fun t ht => ?_⟩, fun t h ht hh => ?_⟩
  · simp only [key]; rw [div_mul_cancel₀ _ n0.ne', sub_self]
  · simp only [key] at ht
    rw [eq_div_iff n0.ne']; linarith
  · rw [key] at ht
    have h2 : h ^ 2 = (c - t * a) ^ 2 + (d - t * b) ^ 2 := by
      rw [hh, ← norm_sq]; congr 2; apply Complex.ext <;> simp
    have e : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 * h ^ 2 = (a * d - b * c) ^ 2 := by
      rw [norm_sq, h2]; linear_combination (a * c + b * d - t * (a ^ 2 + b ^ 2)) * ht
    refine ⟨?_, e, ?_⟩
    · rw [norm_sq] at e
      rw [norm_sq, norm_sq, inner_eq, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff n0.ne']
      linear_combination e
    · rw [area_zero, ← sq_abs (a * d - b * c), ← mul_pow, pow_left_inj₀
        (mul_nonneg (norm_nonneg _) (hh ▸ norm_nonneg _)) (abs_nonneg _) two_ne_zero] at *
      rw [e]

/-- The argument of the exercise, up to the equation `4 (ad - bc)² = 3 s⁴`. -/
theorem equilateral {a b c d s : ℝ} (hu : ‖(⟨a, b⟩ : ℂ)‖ = s) (hv : ‖(⟨c, d⟩ : ℂ)‖ = s)
    (huv : ‖(⟨a, b⟩ : ℂ) - ⟨c, d⟩‖ = s) :
    2 * ⟪(⟨a, b⟩ : ℂ), ⟨c, d⟩⟫ = s ^ 2 ∧ 4 * (a * d - b * c) ^ 2 = 3 * s ^ 4 := by
  have h1 := norm_sq a b
  have h2 := norm_sq c d
  have h3 : ‖(⟨a, b⟩ : ℂ) - ⟨c, d⟩‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by rw [← norm_sq]; rfl
  rw [hu] at h1; rw [hv] at h2; rw [huv] at h3
  have h4 : 2 * (a * c + b * d) = s ^ 2 := by linear_combination h3 - h1 - h2
  refine ⟨by rw [inner_eq]; exact h4, ?_⟩
  calc 4 * (a * d - b * c) ^ 2
      = 4 * ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) - (2 * (a * c + b * d)) ^ 2 := by ring
    _ = 3 * s ^ 4 := by rw [h4, ← h1, ← h2]; ring

/-- No sheet is large enough. -/
theorem no_triangle {P Q R : ℂ} (hP : Crossing P) (hQ : Crossing Q) (hR : Crossing R)
    (hPQ : P ≠ Q) (h1 : dist Q R = dist P Q) (h2 : dist R P = dist P Q) : False := by
  obtain ⟨p, p', rfl⟩ := hP
  obtain ⟨q, q', rfl⟩ := hQ
  obtain ⟨r, r', rfl⟩ := hR
  have pos := pow_pos (dist_pos.2 hPQ) 2
  have k1 := congrArg (· ^ 2) h1
  have k2 := congrArg (· ^ 2) h2
  simp only [dist_sq] at pos k1 k2
  norm_cast at pos k1 k2
  refine Arche.Lessons.PlaneGeometry.LatticeTriangle.impossible (p, p') (q, q') (r, r') ?_ ?_ ?_ <;>
    simp only [Arche.Lessons.PlaneGeometry.LatticeTriangle.sq] <;> linarith

/-- The triangle `(0, 0), (2 n, 0), (n, m)` with `m` the integer part of `√3 n`. Its two other sides
have a length between `2 n - 1` and `2 n`. -/
theorem nearly {e : ℝ} (he : 0 < e) : ∃ P Q R : ℂ, (Crossing P ∧ Crossing Q ∧ Crossing R) ∧
    0 < area P Q R ∧ ∀ s ∈ ({dist P Q, dist Q R, dist R P} : Set ℝ),
      0 < s ∧ ∀ t ∈ ({dist P Q, dist Q R, dist R P} : Set ℝ), 1 - e < s / t ∧ s / t < 1 + e := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / e)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = k + 1 := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have ne : 1 < e * n := by
    rw [div_lt_iff₀ he] at hk
    rw [hn]; push_cast; nlinarith
  have q0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have q2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have q1 : 1 < √3 := by nlinarith
  have q3 : √3 < 2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊√3 * n⌋ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ √3 * n := hm ▸ Int.floor_le _
  have m2 : √3 * n < m + 1 := hm ▸ Int.lt_floor_add_one _
  have m0 : (0 : ℝ) < m := by
    have : (1 : ℤ) ≤ m := by rw [hm, Int.le_floor]; push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √((n : ℝ) ^ 2 + m ^ 2) := ⟨_, rfl⟩
  have s1 : s ≤ 2 * n := by
    rw [hs, Real.sqrt_le_left (by positivity)]
    nlinarith
  have s2 : 2 * n - 1 < s := by
    rw [hs]
    apply Real.lt_sqrt_of_sq_lt
    have : (√3 * n - 1) ^ 2 < (m : ℝ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by nlinarith) two_ne_zero
    nlinarith
  have d1 : dist (⟨0, 0⟩ : ℂ) ⟨2 * n, 0⟩ = 2 * n := by
    rw [Complex.dist_eq_re_im, Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]; ring
  have d2 : dist (⟨2 * n, 0⟩ : ℂ) ⟨n, m⟩ = s := by
    rw [Complex.dist_eq_re_im, hs]; congr 1; ring
  have d3 : dist (⟨n, m⟩ : ℂ) ⟨0, 0⟩ = s := by
    rw [Complex.dist_eq_re_im, hs]; congr 1; ring
  refine ⟨⟨0, 0⟩, ⟨2 * n, 0⟩, ⟨n, m⟩, ⟨⟨0, 0, by simp⟩, ⟨2 * n, 0, by simp⟩, ⟨n, m, by simp⟩⟩, ?_, ?_⟩
  · have := area_zero (2 * n) 0 n m
    change area ⟨0, 0⟩ _ _ = _ at this
    rw [this, zero_mul, sub_zero]
    have : (0 : ℝ) < 2 * n * m := by positivity
    positivity
  · -- every side lies in the interval from `2 n - 1` to `2 n`
    have key : ∀ x ∈ ({dist (⟨0, 0⟩ : ℂ) ⟨2 * n, 0⟩, dist (⟨2 * n, 0⟩ : ℂ) ⟨n, m⟩,
        dist (⟨n, m⟩ : ℂ) ⟨0, 0⟩} : Set ℝ), 2 * n - 1 < x ∧ x ≤ 2 * n := by
      rw [d1, d2, d3]
      rintro x (rfl | rfl | rfl)
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨s2, s1⟩
      · exact ⟨s2, s1⟩
    intro x hx
    obtain ⟨x1, x2⟩ := key x hx
    refine ⟨by linarith, fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := key y hy
    have y0 : 0 < y := by linarith
    have ey : 1 < e * y := by nlinarith
    rw [lt_div_iff₀ y0, div_lt_iff₀ y0]
    constructor <;> nlinarith

/-- A turn by a sixth of a full turn, in either direction, would give an equilateral triangle. -/
theorem no_sixth {M P : ℂ} (hM : Crossing M) (hP : Crossing P) (h : P ≠ M) {t : ℝ}
    (hc : Real.cos t = 1 / 2) : ¬ Crossing (turn t M P) := by
  intro hT
  have hs := Real.sin_sq_add_cos_sq t
  rw [hc] at hs
  refine no_triangle hM hP hT h.symm ?_ ?_ <;>
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq, dist_sq, turn_eq, hc]
  · linear_combination ((P.re - M.re) ^ 2 + (P.im - M.im) ^ 2) * hs
  · linear_combination ((P.re - M.re) ^ 2 + (P.im - M.im) ^ 2) * hs

/-- The claim `m2`. -/
theorem certificate :
    (∀ a b c d : ℝ,
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) ∧
    -- the height `h` over the side `u = (a, b) ≠ 0` of the triangle `0, u, v` with `v = (c, d)`:
    -- there is one foot `t u`, and `h` is its distance from `v`
    (∀ a b c d : ℝ, (⟨a, b⟩ : ℂ) ≠ 0 →
      (∃! t : ℝ, ⟪(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩, ⟨a, b⟩⟫ = 0) ∧
      ∀ t h : ℝ, ⟪(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩, ⟨a, b⟩⟫ = 0 → h = ‖(⟨c, d⟩ : ℂ) - t • ⟨a, b⟩‖ →
        h ^ 2 = ‖(⟨c, d⟩ : ℂ)‖ ^ 2 - ⟪(⟨a, b⟩ : ℂ), ⟨c, d⟩⟫ ^ 2 / ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ∧
        ‖(⟨a, b⟩ : ℂ)‖ ^ 2 * h ^ 2 = (a * d - b * c) ^ 2 ∧
        area 0 ⟨a, b⟩ ⟨c, d⟩ = ‖(⟨a, b⟩ : ℂ)‖ * h / 2) ∧
    -- half of `|ad - bc|` is the area
    (∀ a b c d : ℝ, area 0 ⟨a, b⟩ ⟨c, d⟩ = |a * d - b * c| / 2) ∧
    -- the argument of the exercise, and its conclusion
    (∀ a b c d s : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = s → ‖(⟨c, d⟩ : ℂ)‖ = s → ‖(⟨a, b⟩ : ℂ) - ⟨c, d⟩‖ = s →
      2 * ⟪(⟨a, b⟩ : ℂ), ⟨c, d⟩⟫ = s ^ 2 ∧ 4 * (a * d - b * c) ^ 2 = 3 * s ^ 4) ∧
    (¬ ∃ P Q R : ℂ, (Crossing P ∧ Crossing Q ∧ Crossing R) ∧ P ≠ Q ∧
      dist Q R = dist P Q ∧ dist R P = dist P Q) ∧
    -- as close as one likes: any two of the three sides have a ratio between `1 - e` and `1 + e`
    (∀ e : ℝ, 0 < e → ∃ P Q R : ℂ, (Crossing P ∧ Crossing Q ∧ Crossing R) ∧
      0 < area P Q R ∧ ∀ s ∈ ({dist P Q, dist Q R, dist R P} : Set ℝ),
        0 < s ∧ ∀ t ∈ ({dist P Q, dist Q R, dist R P} : Set ℝ), 1 - e < s / t ∧ s / t < 1 + e) ∧
    -- squares
    (∀ a b : ℤ, ¬ (a = 0 ∧ b = 0) →
      (Crossing 0 ∧ Crossing ⟨a, b⟩ ∧ Crossing ⟨a - b, a + b⟩ ∧ Crossing ⟨-b, a⟩) ∧
      IsSquare 0 ⟨a, b⟩ ⟨a - b, a + b⟩ ⟨-b, a⟩ √((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) ∧
    -- the quarter turn, in either direction, around `0` and around every other crossing
    (∀ x y : ℝ, turn (Real.pi / 2) 0 ⟨x, y⟩ = ⟨-y, x⟩) ∧
    (∀ M P : ℂ, Crossing M → Crossing P →
      Crossing (turn (Real.pi / 2) M P) ∧ Crossing (turn (-(Real.pi / 2)) M P)) ∧
    -- a sixth of a full turn, in either direction, around a crossing
    (∀ M P : ℂ, Crossing M → Crossing P → P ≠ M →
      ¬ Crossing (turn (2 * Real.pi / 6) M P) ∧ ¬ Crossing (turn (-(2 * Real.pi / 6)) M P)) := by
  have hc : Real.cos (2 * Real.pi / 6) = 1 / 2 := by
    rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  refine ⟨fun a b c d => by ring, fun a b c d => height, area_zero, fun a b c d s => equilateral,
    ?_, fun e => nearly, fun a b hab => ⟨⟨⟨0, 0, ?_⟩, ⟨a, b, rfl⟩, ⟨a - b, a + b, ?_⟩, ⟨-b, a, ?_⟩⟩,
    ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun x y => ?_, ?_, fun M P hM hP h =>
    ⟨no_sixth hM hP h hc, no_sixth hM hP h (by rw [Real.cos_neg, hc])⟩⟩
  · rintro ⟨P, Q, R, ⟨hP, hQ, hR⟩, h, h1, h2⟩
    exact no_triangle hP hQ hR h h1 h2
  · apply Complex.ext <;> simp
  · push_cast; rfl
  · push_cast; rfl
  · apply Real.sqrt_pos.2
    rcases not_and_or.1 hab with h | h
    · have : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
      positivity
    · have : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
      positivity
  iterate 4 rw [Complex.dist_eq_re_im]; congr 1; simp only [Complex.zero_re, Complex.zero_im]; ring
  · simp only [inner_eq, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rw [turn_eq]; simp
  · rintro _ _ ⟨m, m', rfl⟩ ⟨p, p', rfl⟩
    refine ⟨⟨m - (p' - m'), m' + (p - m), ?_⟩, ⟨m + (p' - m'), m' - (p - m), ?_⟩⟩ <;>
      rw [turn_eq] <;> apply Complex.ext <;> simp <;> ring

end Arche.Developments.SquaredPaper.Claim2
