import Arche.Lessons.Next.N10Roads.OwnLane

set_option autoImplicit false

/-! Certificate for `x.geo.roads.rollers.solution`. -/

open Real MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Next.N10Roads.Rollers
open SharedB Closing OwnLane

/-- The radius of curvature `ϱ(θ) = 2 + cos nθ`. -/
def radius (n : ℕ) (θ : ℝ) : ℝ := 2 + cos (n * θ)

theorem radius_continuous (n : ℕ) : Continuous (radius n) := by unfold radius; fun_prop

theorem radius_pos (n : ℕ) (θ : ℝ) : 0 < radius n θ := by
  unfold radius
  linarith [neg_one_le_cos (n * θ)]

theorem radius_periodic (n : ℕ) : Function.Periodic (radius n) (2 * π) := fun θ => by
  rw [radius, radius, mul_add, cos_add_nat_mul_two_pi]

/-- Over a period the waves have the integral `0`. -/
theorem waves {m : ℕ} (hm : m ≠ 0) : (∫ t in (0 : ℝ)..2 * π, cos (m * t)) = 0 ∧
    (∫ t in (0 : ℝ)..2 * π, sin (m * t)) = 0 := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) h,
    intervalIntegral.integral_comp_mul_left (fun t => sin t) h, integral_cos, integral_sin]
  have := cos_nat_mul_two_pi m
  have := sin_nat_mul_pi (2 * m)
  push_cast at this
  rw [show (m : ℝ) * (2 * π) = 2 * m * π by ring] at *
  simp_all

/-- Step 1. -/
theorem closes {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (road (radius n)) (2 * π) ↔ 2 ≤ n := by
  rw [periodic_iff (radius_continuous n) (radius_periodic n)]
  have one : (∫ t in (0 : ℝ)..2 * π, cos t) = 0 ∧ (∫ t in (0 : ℝ)..2 * π, sin t) = 0 := by
    simp
  constructor
  · rintro ⟨h, -⟩
    by_contra hlt
    obtain rfl : n = 1 := by omega
    have e : (∫ t in (0 : ℝ)..2 * π, radius 1 t * cos t) = π := by
      have p (t : ℝ) : radius 1 t * cos t = 2 * cos t + cos t ^ 2 := by simp [radius]; ring
      simp only [p]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        one.1, integral_cos_sq]
      simp
    rw [e] at h
    exact pi_pos.ne' h
  · intro h
    obtain ⟨c₁, s₁⟩ := waves (m := n + 1) (by omega)
    obtain ⟨c₂, s₂⟩ := waves (m := n - 1) (by omega)
    have cast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have ic (m : ℕ) (r : ℝ) : IntervalIntegrable (fun t => r * cos (m * t)) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have is (m : ℕ) (r : ℝ) : IntervalIntegrable (fun t => r * sin (m * t)) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    constructor
    · have p (t : ℝ) : radius n t * cos t =
          2 * cos t + 1 / 2 * cos ((n + 1 : ℕ) * t) + 1 / 2 * cos ((n - 1 : ℕ) * t) := by
        rw [cast, radius, show ((n : ℝ) - 1) * t = n * t - t by ring, cos_sub]
        push_cast
        rw [show ((n : ℝ) + 1) * t = n * t + t by ring, cos_add]
        ring
      simp only [p]
      rw [intervalIntegral.integral_add (((Continuous.intervalIntegrable (by fun_prop) _ _)).add
        (ic _ _)) (ic _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (ic _ _)]
      simp only [intervalIntegral.integral_const_mul, one.1, c₁, c₂]
      ring
    · have p (t : ℝ) : radius n t * sin t =
          2 * sin t + 1 / 2 * sin ((n + 1 : ℕ) * t) + -(1 / 2) * sin ((n - 1 : ℕ) * t) := by
        rw [cast, radius, show ((n : ℝ) - 1) * t = n * t - t by ring, sin_sub]
        push_cast
        rw [show ((n : ℝ) + 1) * t = n * t + t by ring, sin_add]
        ring
      simp only [p]
      rw [intervalIntegral.integral_add (((Continuous.intervalIntegrable (by fun_prop) _ _)).add
        (is _ _)) (is _ _), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (is _ _)]
      simp only [intervalIntegral.integral_const_mul, one.2, s₁, s₂]
      ring

/-- Step 2: `ϱ(θ) + ϱ(θ + π) = 4 + (1 + (-1)ⁿ) cos nθ`. -/
theorem opposite (n : ℕ) (θ : ℝ) :
    radius n θ + radius n (θ + π) = 4 + (1 + (-1) ^ n) * cos (n * θ) := by
  rw [radius, radius, mul_add, cos_add_nat_mul_pi]
  ring

/-- This is constant exactly for odd `n`, and then it is `4`. -/
theorem constant_iff {n : ℕ} (hn : 1 ≤ n) :
    ((∃ w₀, ∀ θ, radius n θ + radius n (θ + π) = w₀) ↔ Odd n) ∧
      (Odd n → ∀ θ, radius n θ + radius n (θ + π) = 4) := by
  have four (o : Odd n) (θ : ℝ) : radius n θ + radius n (θ + π) = 4 := by
    rw [opposite, o.neg_one_pow]
    ring
  refine ⟨⟨fun ⟨w, h⟩ => ?_, fun o => ⟨4, four o⟩⟩, four⟩
  by_contra e
  rw [Nat.not_odd_iff_even] at e
  have h₀ := h 0
  have h₁ := h (π / n)
  have : (n : ℝ) ≠ 0 := by positivity
  rw [opposite, e.neg_one_pow, mul_zero, cos_zero] at h₀
  rw [opposite, e.neg_one_pow, mul_div_cancel₀ _ this, cos_pi] at h₁
  linarith

/-- Step 3: `ϱ' = -n sin nθ` has `2n` zeros in a period. -/
theorem zeros {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    {θ ∈ Ico a (a + 2 * π) | deriv (radius n) θ = 0}.ncard = 2 * n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d (θ : ℝ) : deriv (radius n) θ = -n * sin (n * θ) := by
    have : HasDerivAt (radius n) (-n * sin (n * θ)) θ :=
      ((((hasDerivAt_id θ).const_mul (n : ℝ)).cos).const_add 2).congr_deriv (by simp; ring)
    exact this.deriv
  let z : ℤ → ℝ := fun k => k * (π / n)
  have zpos : 0 < π / n := div_pos pi_pos n0
  have zinj : Function.Injective z := fun i j e => by
    exact_mod_cast mul_right_cancel₀ zpos.ne' e
  have e : {θ ∈ Ico a (a + 2 * π) | deriv (radius n) θ = 0} =
      z '' (Finset.Ico ⌈a / (π / n)⌉ (⌈a / (π / n)⌉ + 2 * n) : Finset ℤ) := by
    have up : (a + 2 * π) / (π / n) = a / (π / n) + ((2 * n : ℤ) : ℝ) := by
      have := pi_pos.ne'
      push_cast
      field_simp
    ext θ
    simp only [mem_ofPred_eq, mem_image, Finset.coe_Ico, mem_Ico]
    rw [← Int.ceil_add_intCast, ← up]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      rw [d, mul_eq_zero, or_iff_right (neg_ne_zero.2 n0.ne'), sin_eq_zero_iff] at h₃
      obtain ⟨k, hk⟩ := h₃
      have ek : z k = θ := by
        simp only [z]
        rw [← mul_div_assoc, hk, mul_div_cancel_left₀ _ n0.ne']
      refine ⟨k, ⟨Int.ceil_le.2 ?_, Int.lt_ceil.2 ?_⟩, ek⟩
      · rw [div_le_iff₀ zpos]
        exact h₁.trans_eq ek.symm
      · rw [lt_div_iff₀ zpos]
        exact ek.trans_lt h₂
    · rintro ⟨k, ⟨h₁, h₂⟩, rfl⟩
      rw [Int.ceil_le, div_le_iff₀ zpos] at h₁
      rw [Int.lt_ceil, lt_div_iff₀ zpos] at h₂
      refine ⟨⟨h₁, h₂⟩, ?_⟩
      rw [d, show (n : ℝ) * z k = k * π by simp only [z]; field_simp, sin_int_mul_pi, mul_zero]
  rw [e, ncard_image_of_injective _ zinj, ncard_coe_finset, Int.card_Ico]
  omega

/-- `x.geo.roads.rollers.solution`. Let `n ≥ 1` and `ϱ(θ) = 2 + cos nθ`. (a) The road closes exactly
for `n ≥ 2`. (b) For `n ≥ 2` it has constant width exactly for odd `n`, and then the width is `4` and
the length `4π`. (c) In each period `ϱ'` has `2n` zeros. -/
theorem rollers {n : ℕ} (hn : 1 ≤ n) :
    (Function.Periodic (road (radius n)) (2 * π) ↔ 2 ≤ n) ∧
    (2 ≤ n → ((∃ w₀, ∀ θ, width (hull (radius n)) θ = w₀) ↔ Odd n) ∧
      (Odd n → (∀ θ, width (hull (radius n)) θ = 4) ∧
        length (road (radius n)) 0 (2 * π) = 4 * π)) ∧
    ∀ a, {θ ∈ Ico a (a + 2 * π) | deriv (radius n) θ = 0}.ncard = 2 * n := by
  refine ⟨closes hn, fun h => ?_, zeros hn⟩
  have key := (own_lane (radius_continuous n) (radius_pos n)
    ((closes hn).2 h)).2.2
  have iff (w₀ : ℝ) := (key w₀).1.out 1 2
  refine ⟨(exists_congr iff).trans (constant_iff hn).1, fun o => ?_⟩
  have w := (iff 4).2 ((constant_iff hn).2 o)
  exact ⟨w, by rw [(key 4).2 w, mul_comm]⟩

end Arche.Lessons.Next.N10Roads.Rollers
