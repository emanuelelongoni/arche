import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-! Two projections at a distance less than one are unitarily equivalent. -/

namespace Arche.Lessons.CStarAlgebras.Projections

variable {A : Type*} [CStarAlgebra A]

/-- `z = q p + (1 - q)(1 - p)`. -/
def link (p q : A) : A := q * p + (1 - q) * (1 - p)

/-- Step 1. `z p = q z`. -/
theorem link_swap {p q : A} (hp : p * p = p) (hq : q * q = q) : link p q * p = q * link p q := by
  have a : link p q * p = q * p := by
    have h0 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    rw [link, add_mul, mul_assoc, hp, mul_assoc, h0, mul_zero, add_zero]
  have b : q * link p q = q * p := by
    have h0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
    rw [link, mul_add, ← mul_assoc, hq, ← mul_assoc, h0, zero_mul, add_zero]
  rw [a, b]

theorem link_star {p q : A} (hp : star p = p) (hq : star q = q) : star (link p q) = link q p := by
  simp [link, hp, hq]

/-- Step 1. `z* z = 1 - (p - q)²`. -/
theorem link_mul {p q : A} (hp : p * p = p) (hq : q * q = q) :
    link q p * link p q = 1 - (p - q) * (p - q) := by
  have q0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have q0' : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq, sub_self]
  have q1 : (1 - q) * (1 - q) = 1 - q := by rw [mul_sub, mul_one, q0', sub_zero]
  have e : link q p * link p q = p * q * p + (1 - p) * (1 - q) * (1 - p) := by
    calc link q p * link p q = p * (q * q) * p + p * (q * (1 - q)) * (1 - p) +
          (1 - p) * ((1 - q) * q) * p + (1 - p) * ((1 - q) * (1 - q)) * (1 - p) := by
          simp only [link]; noncomm_ring
      _ = _ := by rw [q0, q0', q1, hq]; simp
  have f : (1 - p) * (1 - q) * (1 - p) = 1 - p - q + p * q + q * p - p * q * p := by
    calc _ = 1 - p - p + p * p - q + p * q + q * p - p * q * p := by noncomm_ring
      _ = _ := by rw [hp]; abel
  rw [e, f]
  calc _ = 1 - (p - p * q - q * p + q) := by abel
    _ = 1 - (p * p - p * q - q * p + q * q) := by rw [hp, hq]
    _ = _ := by congr 1; noncomm_ring

/-- Step 2. The element `z` is invertible. -/
theorem link_unit {p q : A} (hp : p * p = p) (hq : q * q = q) (h : ‖p - q‖ < 1) :
    IsUnit (1 - (p - q) * (p - q)) ∧ IsUnit (link p q) := by
  have n : ‖(p - q) * (p - q)‖ < 1 := (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (p - q)])
  have u : IsUnit (1 - (p - q) * (p - q)) := isUnit_one_sub_of_norm_lt_one n
  refine ⟨u, ?_⟩
  obtain ⟨w, hw⟩ := u
  have left := link_mul hp hq
  have right := link_mul hq hp
  rw [show (q - p) * (q - p) = (p - q) * (p - q) by noncomm_ring] at right
  rw [← hw] at left right
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨link q p * ↑w⁻¹, ?_⟩, ⟨↑w⁻¹ * link q p, ?_⟩⟩
  · rw [← mul_assoc, right, w.mul_inv]
  · rw [mul_assoc, left, w.inv_mul]

/-- `c = (z* z)^{-1/2}`. -/
noncomputable def root (z : A) : A := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star z * z)

/-- `c = c*` and `c (z* z) c = 1` for an invertible `z`. -/
theorem root_spec {z : A} (hz : IsUnit z) :
    star (root z) = root z ∧ root z * (star z * z) * root z = 1 := by
  have sa : IsSelfAdjoint (star z * z) := .star_mul_self z
  refine ⟨cfc_predicate (p := IsSelfAdjoint) _ _, ?_⟩
  -- the spectrum lies in `(0, ∞)`
  have pos : ∀ t ∈ spectrum ℝ (star z * z), 0 < t := by
    intro t ht
    refine lt_of_le_of_ne (spectrum_star_mul_self_nonneg t ht) ?_
    rintro rfl
    exact spectrum.zero_notMem ℝ (hz.star.mul hz) ht
  have ct : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (spectrum ℝ (star z * z)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun t ht => (Real.sqrt_pos.mpr (pos t ht)).ne'
  have e : root z * (star z * z) * root z =
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹) (star z * z) := by
    rw [cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹ * t) _ _ (ct.mul continuousOn_id) ct,
      cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹) (fun t : ℝ => t) _ ct continuousOn_id, cfc_id' ℝ _ sa]
    rfl
  rw [e, cfc_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_, cfc_const_one ℝ _ sa]
  have h0 := pos t ht
  have := Real.mul_self_sqrt h0.le
  have := (Real.sqrt_pos.mpr h0).ne'
  change (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = 1
  field_simp
  nlinarith

/-- Step 3. `u = z (z* z)^{-1/2}` is unitary and `u p u* = q`. -/
theorem conjugate {p q : A} (hp : star p = p) (hp' : p * p = p) (hq : star q = q) (hq' : q * q = q)
    (h : ‖p - q‖ < 1) {z u : A} (hzd : z = link p q) (hu : u = z * root z) :
    star u * u = 1 ∧ u * star u = 1 ∧ u * p * star u = q := by
  have hz : IsUnit z := hzd ▸ (link_unit hp' hq' h).2
  obtain ⟨cs, cc⟩ := root_spec hz
  have u1 : star u * u = 1 := by
    rw [hu, star_mul, cs, ← cc]; simp only [mul_assoc]
  -- `c` is invertible, so `u` is
  have uc : IsUnit (root z) := by
    have a : (root z * (star z * z)) * root z = 1 := cc
    have b : root z * ((star z * z) * root z) = 1 := by rw [← mul_assoc]; exact cc
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, b⟩, ⟨_, a⟩⟩
  have u2 : u * star u = 1 := by
    obtain ⟨w, hw⟩ := hz.mul uc
    have hw' : (w : A) = u := hw.trans hu.symm
    have : star u = ↑w⁻¹ := by
      rw [← hw'] at u1 ⊢
      exact (Units.eq_inv_of_mul_eq_one_right u1)
    rw [this, ← hw', w.mul_inv]
  -- `p` commutes with `z* z` and with `c`
  have sw : z * p = q * z := hzd ▸ link_swap hp' hq'
  have sw' : p * star z = star z * q := by
    have := congrArg star sw
    rwa [star_mul, star_mul, hp, hq] at this
  have com : Commute (star z * z) p := by
    change star z * z * p = p * (star z * z)
    rw [mul_assoc, sw, ← mul_assoc, ← sw', mul_assoc]
  have comc : root z * p = p * root z := com.cfc_real _
  refine ⟨u1, u2, ?_⟩
  calc u * p * star u = z * (root z * p) * star u := by simp only [hu, mul_assoc]
    _ = q * (u * star u) := by rw [comc, ← mul_assoc, sw]; simp only [hu, mul_assoc]
    _ = q := by rw [u2, mul_one]

/-- x.ana.cstar.projections.solution. Projections with `‖p - q‖ < 1` are related by the unitary
element `u = z (z* z)^{-1/2}`; for `‖p - q‖ = 1` this fails for `p = 0` and `q = 1`. -/
theorem projections (A : Type*) [CStarAlgebra A] :
    (∀ p q : A, star p = p → p * p = p → star q = q → q * q = q → ‖p - q‖ < 1 →
      let z := q * p + (1 - q) * (1 - p)
      z * p = q * z ∧ star z * z = 1 - (p - q) ^ 2 ∧ z * star z = 1 - (p - q) ^ 2 ∧
      ∃ u : A, u = z * root z ∧ star u * u = 1 ∧ u * star u = 1 ∧ u * p * star u = q) ∧
    (Nontrivial A → ∃ p q : A, star p = p ∧ p * p = p ∧ star q = q ∧ q * q = q ∧ ‖p - q‖ = 1 ∧
      ¬ ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ u * p * star u = q) := by
  refine ⟨fun p q hp hp' hq hq' h => ⟨link_swap hp' hq', ?_, ?_,
    _, rfl, conjugate hp hp' hq hq' h rfl rfl⟩, fun _ => ⟨0, 1, by simp, by simp, by simp, by simp,
      by simp, ?_⟩⟩
  · change star (link p q) * link p q = _
    rw [link_star hp hq, link_mul hp' hq', sq]
  · change link p q * star (link p q) = _
    rw [link_star hp hq, link_mul hq' hp', sq]; congr 1; noncomm_ring
  · rintro ⟨u, -, -, h⟩
    rw [mul_zero, zero_mul] at h
    exact zero_ne_one h

end Arche.Lessons.CStarAlgebras.Projections
