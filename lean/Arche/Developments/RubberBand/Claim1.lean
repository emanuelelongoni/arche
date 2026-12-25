import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RubberBand.Claim1
open Metric

/-!
Certificate for the claim `m1` of `dev.grp.order.closure-operator.rubber-band`. The plane is
`EuclideanSpace ℝ (Fin 2)`, and the closed round disc with the centre `c` and the radius `r` is
`closedBall c r`.
-/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The four corners of the square. -/
def corners : Set Plane := {!₂[1, 1], !₂[1, -1], !₂[-1, 1], !₂[-1, -1]}

theorem normSq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- A disc with radius `r ≥ 0`, described by the coordinates. -/
theorem mem_disc {r : ℝ} (hr : 0 ≤ r) (p c : Plane) :
    p ∈ closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, normSq]
  simp

/-- A disc around the corners, described by the coordinates. -/
theorem corners_subset {r : ℝ} (hr : 0 ≤ r) (c : Plane) :
    corners ⊆ closedBall c r ↔
      (1 - c 0) ^ 2 + (1 - c 1) ^ 2 ≤ r ^ 2 ∧ (1 - c 0) ^ 2 + (-1 - c 1) ^ 2 ≤ r ^ 2 ∧
      (-1 - c 0) ^ 2 + (1 - c 1) ^ 2 ≤ r ^ 2 ∧ (-1 - c 0) ^ 2 + (-1 - c 1) ^ 2 ≤ r ^ 2 := by
  simp [corners, Set.insert_subset_iff, mem_disc hr, -mem_closedBall]

/-- A disc that contains a point has a radius `r ≥ 0`. -/
theorem radius_nonneg {r : ℝ} {c : Plane} (h : corners ⊆ closedBall c r) : 0 ≤ r :=
  dist_nonneg.trans (h (show !₂[1, 1] ∈ corners by simp [corners]))

/-- The disc with centre `0` and radius `√2` contains the corners. -/
theorem first_disc : corners ⊆ closedBall (0 : Plane) √2 := by
  rw [corners_subset (Real.sqrt_nonneg 2)]
  norm_num

/-- Each disc around the corners has a radius of at least `√2`, and with this radius the centre `0`. -/
theorem smallest_radius {c : Plane} {r : ℝ} (h : corners ⊆ closedBall c r) :
    √2 ≤ r ∧ (r = √2 → c = 0) := by
  have hr := radius_nonneg h
  obtain ⟨h1, h2, h3, h4⟩ := (corners_subset hr c).1 h
  refine ⟨Real.sqrt_le_iff.2 ⟨hr, by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]⟩, fun e => ?_⟩
  have e2 : r ^ 2 = 2 := by rw [e]; exact Real.sq_sqrt (by norm_num)
  have h0 : c 0 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have h1 : c 1 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The disc with centre `(1, 0)` and radius `√5` contains the corners, and not the first disc. -/
theorem second_disc : corners ⊆ closedBall (!₂[1, 0] : Plane) √5 ∧
    ¬ closedBall (0 : Plane) √2 ⊆ closedBall (!₂[1, 0] : Plane) √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [corners_subset (Real.sqrt_nonneg 5), h5]; norm_num, fun h => ?_⟩
  have := h (show !₂[-√2, 0] ∈ _ by rw [mem_disc (Real.sqrt_nonneg 2)]; simp)
  rw [mem_disc (Real.sqrt_nonneg 5), h5] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  nlinarith [Real.sqrt_nonneg 2]

/-- For any two vectors of the plane there is a vector of length `1` that makes no acute angle with
either: one that is perpendicular to the first, in one of the two directions. -/
theorem direction (a b : Plane) : ∃ u : Plane, ‖u‖ = 1 ∧ inner ℝ a u ≤ 0 ∧ inner ℝ b u ≤ 0 := by
  obtain ⟨v, hv, ha⟩ : ∃ v : Plane, ‖v‖ = 1 ∧ inner ℝ a v = 0 := by
    by_cases h : a = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have hw : (!₂[-a 1, a 0] : Plane) ≠ 0 := by
        intro hw
        apply h
        have h0 := congrArg (fun v : Plane => v 0) hw
        have h1 := congrArg (fun v : Plane => v 1) hw
        ext i
        fin_cases i
        · simpa using h1
        · simpa using h0
      refine ⟨‖(!₂[-a 1, a 0] : Plane)‖⁻¹ • !₂[-a 1, a 0], norm_smul_inv_norm hw, ?_⟩
      rw [inner_smul_right]
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rcases le_total (inner ℝ b v) 0 with hb | hb
  · exact ⟨v, hv, ha.le, hb⟩
  · exact ⟨-v, by simpa using hv, by simp [ha], by simpa using hb⟩

/-- If a disc with radius `r ≥ 0` lies in another disc, the distance of the centres is at most the
difference of the radii. -/
theorem centres {c d : Plane} {r s : ℝ} (hr : 0 ≤ r) (h : closedBall c r ⊆ closedBall d s) :
    ‖c - d‖ + r ≤ s := by
  by_cases e : c - d = 0
  · obtain ⟨u, hu, -⟩ := direction 0 0
    have := h (show c + r • u ∈ closedBall c r by
      simp [norm_smul, hu, abs_of_nonneg hr])
    rw [mem_closedBall_iff_norm, show c + r • u - d = (c - d) + r • u by abel, e, zero_add,
      norm_smul, hu, Real.norm_of_nonneg hr] at this
    simpa [e] using this
  · have hn : 0 < ‖c - d‖ := norm_pos_iff.2 e
    have := h (show c + (r * ‖c - d‖⁻¹) • (c - d) ∈ closedBall c r by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by positivity), mul_assoc, inv_mul_cancel₀ hn.ne', mul_one])
    rw [mem_closedBall_iff_norm, show c + (r * ‖c - d‖⁻¹) • (c - d) - d
      = (1 + r * ‖c - d‖⁻¹) • (c - d) by rw [add_smul, one_smul]; abel, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, inv_mul_cancel₀ hn.ne'] at this
    linarith

/-- The intersection of two discs that overlap, neither inside the other, is not a disc. -/
theorem lens {c₁ c₂ : Plane} {r₁ r₂ : ℝ} (ho : (ball c₁ r₁ ∩ ball c₂ r₂).Nonempty)
    (h₁ : ¬ closedBall c₁ r₁ ⊆ closedBall c₂ r₂) (h₂ : ¬ closedBall c₂ r₂ ⊆ closedBall c₁ r₁) :
    ¬ ∃ (c : Plane) (r : ℝ), closedBall c₁ r₁ ∩ closedBall c₂ r₂ = closedBall c r := by
  rintro ⟨c, r, h⟩
  -- the radius `r` is positive, since the intersection has inner points
  have hr : 0 < r := by
    obtain ⟨p, hp⟩ := ho
    have hi : p ∈ interior (closedBall c r) := by
      rw [← h, interior_inter, interior_closedBall', interior_closedBall']
      exact hp
    rw [interior_closedBall'] at hi
    exact pos_of_mem_ball hi
  have s₁ : closedBall c r ⊆ closedBall c₁ r₁ := h ▸ Set.inter_subset_left
  have s₂ : closedBall c r ⊆ closedBall c₂ r₂ := h ▸ Set.inter_subset_right
  have d₁ := centres hr.le s₁
  have d₂ := centres hr.le s₂
  -- and it is smaller than both radii
  have lt : ∀ {d d' : Plane} {s s' : ℝ}, closedBall c r ⊆ closedBall d' s' →
      ¬ closedBall d s ⊆ closedBall d' s' → ‖c - d‖ + r ≤ s → r < s := by
    intro d d' s s' hs hn hd
    refine lt_of_le_of_ne (by linarith [norm_nonneg (c - d)]) fun e => hn ?_
    have : c = d := sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
    rwa [← this, ← e]
  have l₁ := lt s₂ h₁ d₁
  have l₂ := lt s₁ h₂ d₂
  -- a point a little outside the disc, in a direction that leads away from neither centre
  obtain ⟨u, hu, i₁, i₂⟩ := direction (c - c₁) (c - c₂)
  have hm : r < min r₁ r₂ := lt_min l₁ l₂
  have hq : r ^ 2 < 2 * r * min r₁ r₂ - r ^ 2 := by nlinarith
  set t := √(2 * r * min r₁ r₂ - r ^ 2) with ht
  have t2 : t ^ 2 = 2 * r * min r₁ r₂ - r ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have rt : r < t := lt_of_pow_lt_pow_left₀ 2 t0 (by rw [t2]; exact hq)
  have far : ∀ {d : Plane} {s : ℝ}, ‖c - d‖ + r ≤ s → min r₁ r₂ ≤ s →
      inner ℝ (c - d) u ≤ 0 → c + t • u ∈ closedBall d s := by
    intro d s hd hs hi
    have h0 := norm_nonneg (c - d)
    rw [mem_closedBall_iff_norm, show c + t • u - d = (c - d) + t • u by abel]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hu, Real.norm_of_nonneg t0, mul_one, t2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos t0 hi, mul_le_mul_of_nonneg_left hs hr.le]
  have := h.subset ⟨far d₁ (min_le_left _ _) i₁, far d₂ (min_le_right _ _) i₂⟩
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hu, Real.norm_of_nonneg t0,
    mul_one] at this
  linarith

/-- Claim m1. The disc with centre `0` and radius `√2` contains the four corners, every disc around them
has at least this radius, and no other disc with this radius contains them. The disc with centre `(1, 0)`
and radius `√5` contains the corners, and not the first disc. So no disc around the corners lies in all
discs around them. Two discs overlap if they have a point in common that is inside both. If they do, and
neither lies in the other, then their intersection is not a disc, whatever the centre and the radius. -/
theorem certificate :
    (corners ⊆ closedBall (0 : Plane) √2 ∧
      (∀ (c : Plane) (r : ℝ), corners ⊆ closedBall c r → √2 ≤ r ∧ (r = √2 → c = 0))) ∧
    (corners ⊆ closedBall (!₂[1, 0] : Plane) √5 ∧
      ¬ closedBall (0 : Plane) √2 ⊆ closedBall (!₂[1, 0] : Plane) √5) ∧
    (¬ ∃ (c : Plane) (r : ℝ), corners ⊆ closedBall c r ∧
      ∀ (d : Plane) (s : ℝ), corners ⊆ closedBall d s → closedBall c r ⊆ closedBall d s) ∧
    (∀ (c₁ c₂ : Plane) (r₁ r₂ : ℝ), (ball c₁ r₁ ∩ ball c₂ r₂).Nonempty →
      ¬ closedBall c₁ r₁ ⊆ closedBall c₂ r₂ → ¬ closedBall c₂ r₂ ⊆ closedBall c₁ r₁ →
      ¬ ∃ (c : Plane) (r : ℝ), closedBall c₁ r₁ ∩ closedBall c₂ r₂ = closedBall c r) := by
  refine ⟨⟨first_disc, fun _ _ => smallest_radius⟩, second_disc, ?_, fun _ _ _ _ => lens⟩
  rintro ⟨c, r, hc, h⟩
  obtain ⟨h1, h2⟩ := smallest_radius hc
  have h3 := centres (radius_nonneg hc) (h 0 √2 first_disc)
  have e : r = √2 := le_antisymm (by linarith [norm_nonneg (c - 0)]) h1
  have := h _ _ second_disc.1
  rw [h2 e, e] at this
  exact second_disc.2 this

end Arche.Developments.RubberBand.Claim1
