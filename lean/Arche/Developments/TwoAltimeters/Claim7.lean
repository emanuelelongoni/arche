import Arche.Developments.TwoAltimeters.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
problem "As far as the road", 2.

The Euclidean plane is `ℂ` as a real space, and `‖z‖` is the distance from 0.
-/

namespace Arche.Developments.TwoAltimeters.Claim7

open Set
open Arche.Developments.TwoAltimeters.Basic

/-- The ring of all points with a distance between 1 and 2 from 0. -/
def ring : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

/-- The corners of the polygon: `y` is turned `k` times by the angle `α`. -/
noncomputable def corner (y : ℂ) (α : ℝ) (k : ℕ) : ℂ := Complex.exp (Complex.I * α) ^ k * y

theorem norm_turn (α : ℝ) : ‖Complex.exp (Complex.I * α)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α

theorem norm_corner (y : ℂ) (α : ℝ) (k : ℕ) : ‖corner y α k‖ = ‖y‖ := by
  rw [corner, norm_mul, norm_pow, norm_turn, one_pow, one_mul]

/-- A side is a chord, so it is not longer than the arc. -/
theorem side (y : ℂ) (α : ℝ) (k : ℕ) : ‖corner y α (k + 1) - corner y α k‖ ≤ |α| * ‖y‖ := by
  have e : corner y α (k + 1) - corner y α k =
      Complex.exp (Complex.I * α) ^ k * (Complex.exp (Complex.I * α) - 1) * y := by
    unfold corner; ring
  rw [e, norm_mul, norm_mul, norm_pow, norm_turn, one_pow, one_mul]
  gcongr
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- If the sides are short, the polygon stays in the ring. -/
theorem polygon {x y : ℂ} {L : ℝ} (h : Road ℝ ring x y L) {α : ℝ} (hy : y ∈ ring)
    (hα : |α| * ‖y‖ < ‖y‖ - 1) (k : ℕ) :
    ∃ L', Road ℝ ring x (corner y α k) L' ∧ L' ≤ L + k * (|α| * ‖y‖) := by
  induction k with
  | zero => exact ⟨L, by simpa [corner] using h, by simp⟩
  | succ k ih =>
    obtain ⟨L', hL', hle⟩ := ih
    have hs := side y α k
    refine ⟨_, Road.go _ _ L' hL' fun t ht => ?_, ?_⟩
    · set b := corner y α k with hb
      set c := corner y α (k + 1) with hc
      have nb : ‖b‖ = ‖y‖ := norm_corner y α k
      have nc : ‖c‖ = ‖y‖ := norm_corner y α (k + 1)
      have ht' : ‖(t : ℝ) • (c - b)‖ ≤ ‖c - b‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      constructor
      · have := norm_sub_le (b + t • (c - b)) (t • (c - b))
        rw [add_sub_cancel_right, nb] at this
        change 1 < ‖b + t • (c - b)‖
        linarith
      · change ‖b + t • (c - b)‖ < 2
        have e : b + t • (c - b) = (1 - t) • b + t • c := by module
        rw [e]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
          nb, nc]
        linarith [hy.2]
    · push_cast
      linarith

/-- Straight towards 0 and then along a polygon: a road that is shorter than `1 + 2π`. -/
theorem road {x y : ℂ} (hx : x ∈ ring) (hy : y ∈ ring) (hle : ‖x‖ ≤ ‖y‖) :
    ∃ L, Road ℝ ring y x L ∧ L < 1 + 2 * Real.pi := by
  have py : 0 < ‖y‖ := one_pos.trans hy.1
  have px : 0 < ‖x‖ := one_pos.trans hx.1
  -- the point on the way to 0 that has the distance of `x`
  set c : ℝ := ‖x‖ / ‖y‖ with hc
  have pc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one py).2 hle
  set z : ℂ := c • y with hz
  have nz : ‖z‖ = ‖x‖ := by
    rw [hz, norm_smul, Real.norm_of_nonneg pc.le, hc, div_mul_cancel₀ _ py.ne']
  have hzr : z ∈ ring := by rw [ring, Set.mem_ofPred_eq, nz]; exact hx
  have first : Road ℝ ring y z (0 + ‖z - y‖) := by
    refine Road.go _ _ 0 (Road.stay hy) fun t ht => ?_
    have e : y + (t : ℝ) • (z - y) = (1 - t + t * c) • y := by rw [hz]; module
    have hk : c ≤ 1 - t + t * c := by nlinarith [ht.1, ht.2]
    have hk1 : 1 - t + t * c ≤ 1 := by nlinarith [ht.1, ht.2]
    have n : ‖y + (t : ℝ) • (z - y)‖ = (1 - t + t * c) * ‖y‖ := by
      rw [e, norm_smul, Real.norm_of_nonneg (pc.le.trans hk)]
    have hcy : c * ‖y‖ = ‖x‖ := by rw [hc, div_mul_cancel₀ _ py.ne']
    change 1 < ‖y + (t : ℝ) • (z - y)‖ ∧ ‖y + (t : ℝ) • (z - y)‖ < 2
    rw [n]
    constructor
    · nlinarith [hx.1, mul_le_mul_of_nonneg_right hk py.le]
    · nlinarith [hy.2, mul_le_mul_of_nonneg_right hk1 py.le]
  have len : ‖z - y‖ < 1 := by
    have e : z - y = (-(1 - c)) • y := by rw [hz]; module
    have hcy : c * ‖y‖ = ‖x‖ := by rw [hc, div_mul_cancel₀ _ py.ne']
    rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.2 hc1)]
    nlinarith [hx.1, hy.2]
  -- the angle from `z` to `x`, on the shorter side
  have z0 : z ≠ 0 := norm_pos_iff.1 (nz ▸ px)
  set φ : ℝ := (x / z).arg with hφ
  have turn : Complex.exp (Complex.I * φ) * z = x := by
    have h1 : ‖x / z‖ = 1 := by rw [norm_div, nz, div_self px.ne']
    have h2 := Complex.norm_mul_exp_arg_mul_I (x / z)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [mul_comm Complex.I, h2, div_mul_cancel₀ _ z0]
  have hφπ : |φ| ≤ Real.pi := Complex.abs_arg_le_pi _
  -- enough corners
  obtain ⟨n, hn⟩ := exists_nat_gt (|φ| * ‖z‖ / (‖z‖ - 1))
  have gap : 0 < ‖z‖ - 1 := sub_pos.2 hzr.1
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have habs : |φ / n| = |φ| / n := by rw [abs_div, abs_of_pos hn0]
  have small : |φ / n| * ‖z‖ < ‖z‖ - 1 := by
    rw [div_lt_iff₀ gap] at hn
    rw [habs, div_mul_eq_mul_div, div_lt_iff₀ hn0]
    linarith
  obtain ⟨L, hL, hLle⟩ := polygon first hzr small n
  have last : corner z (φ / n) n = x := by
    rw [corner, ← Complex.exp_natCast_mul, ← turn]
    congr 2
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    push_cast
    field_simp
  rw [last] at hL
  refine ⟨L, hL, hLle.trans_lt ?_⟩
  have e : (n : ℝ) * (|φ / n| * ‖z‖) = |φ| * ‖z‖ := by rw [habs]; field_simp
  rw [e]
  have : |φ| * ‖z‖ ≤ Real.pi * 2 := mul_le_mul hφπ hzr.2.le (norm_nonneg _) Real.pi_pos.le
  linarith

/-- The claim `m7`. -/
theorem certificate :
    -- the road of the solution: from the farther point to the nearer one, shorter than `1 + 2π < 8`
    (∀ x ∈ ring, ∀ y ∈ ring, ‖x‖ ≤ ‖y‖ → ∃ L, Road ℝ ring y x L ∧ L < 1 + 2 * Real.pi) ∧
    1 + 2 * Real.pi < 8 ∧
    -- the bound
    ∀ (f : ℂ → ℝ) (D : ℂ → ℂ →L[ℝ] ℝ) (M : ℝ), (∀ x ∈ ring, HasFDerivAt f (D x) x) →
      (∀ x ∈ ring, ‖D x‖ ≤ M) → ∀ x ∈ ring, ∀ y ∈ ring, |f x - f y| ≤ 8 * M := by
  have h8 : 1 + 2 * Real.pi < 8 := by linarith [Real.pi_lt_d2]
  refine ⟨fun x hx y hy h => road hx hy h, h8, fun f D M hf hM => ?_⟩
  have key : ∀ x ∈ ring, ∀ y ∈ ring, ‖x‖ ≤ ‖y‖ → |f x - f y| ≤ 8 * M := by
    intro x hx y hy h
    obtain ⟨L, hL, hlt⟩ := road hx hy h
    have h1 : |f x - f y| ≤ M * L := road_bound hf hM hL
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
    nlinarith
  intro x hx y hy
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact key x hx y hy h
  · rw [abs_sub_comm]; exact key y hy x hx h

end Arche.Developments.TwoAltimeters.Claim7
