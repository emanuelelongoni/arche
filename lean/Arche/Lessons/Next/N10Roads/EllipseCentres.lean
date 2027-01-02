import Arche.Lessons.Next.N10Roads.Centres

namespace Arche.Lessons.Next.N10Roads.EllipseCentres
open Set SharedA Lanes Centres Real
open Arche.Lessons.Curves.Curvature (U unit)
noncomputable section

/-- The ellipse. -/
def ell (t : ℝ) : ℂ := ⟨2 * cos t, sin t⟩

/-- Its speed. -/
def v (t : ℝ) : ℝ := √(4 * sin t ^ 2 + cos t ^ 2)

/-- The radius of curvature. -/
def rad (t : ℝ) : ℝ := v t ^ 3 / 2

lemma v_sq (t : ℝ) : v t ^ 2 = 1 + 3 * sin t ^ 2 := by
  rw [v, sq_sqrt (by positivity)]; linarith [sin_sq_add_cos_sq t]

lemma v_sq' (t : ℝ) : v t ^ 2 = 4 - 3 * cos t ^ 2 := by
  rw [v_sq]; linarith [sin_sq_add_cos_sq t]

lemma v_pos (t : ℝ) : 0 < v t := by
  refine sqrt_pos.2 ?_
  nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]

lemma v_cont : Continuous v := by unfold v; fun_prop

lemma v_deriv (t : ℝ) : HasDerivAt v (3 * sin t * cos t / v t) t := by
  have h0 : 4 * sin t ^ 2 + cos t ^ 2 ≠ 0 := (sqrt_pos.1 (v_pos t)).ne'
  refine (((((hasDerivAt_sin t).pow 2).const_mul 4).add ((hasDerivAt_cos t).pow 2)).sqrt
    h0).congr_deriv ?_
  change _ / (2 * v t) = _
  have := (v_pos t).ne'
  field_simp
  push_cast
  ring

/-- The unit tangent vector. -/
def T (t : ℝ) : ℂ := ⟨-2 * sin t / v t, cos t / v t⟩

lemma T_deriv (t : ℝ) : HasDerivAt T (((2 / v t ^ 2 : ℝ) : ℂ) * (Complex.I * T t)) t := by
  have hv := (v_pos t).ne'
  refine (pair (((hasDerivAt_sin t).const_mul (-2)).div (v_deriv t) hv)
    ((hasDerivAt_cos t).div (v_deriv t) hv)).congr_deriv ?_
  apply Complex.ext
  · simp only [Complex.re_ofReal_mul, Complex.I_mul_re, T]
    field_simp
    linear_combination (-cos t) * v_sq t
  · simp only [Complex.im_ofReal_mul, Complex.I_mul_im, T]
    field_simp
    linear_combination (-sin t) * v_sq' t

/-- The angle of the direction exists and has the derivative `2/v²`. -/
lemma exists_angle : ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (2 / v t ^ 2) t) ∧ ∀ t, U (θ t) = T t := by
  have hc : Continuous fun t => 2 / v t ^ 2 :=
    continuous_const.div (v_cont.pow 2) fun t => (pow_pos (v_pos t) 2).ne'
  let θ := fun t => π / 2 + ∫ u in (0 : ℝ)..t, 2 / v u ^ 2
  have hθ (t) : HasDerivAt θ (2 / v t ^ 2) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hF (t) : HasDerivAt (fun t => T t * U (-θ t)) 0 t := by
    have hU := hasDerivWithinAt_univ.1 (U_deriv (hθ t).neg.hasDerivWithinAt)
    refine ((T_deriv t).mul hU).congr_deriv ?_
    simp only [N, Complex.real_smul, Pi.neg_apply, Complex.ofReal_neg]
    ring
  refine ⟨θ, hθ, fun t => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt)
    (fun x => (hF x).deriv) t 0
  have h0 : T 0 * U (-θ 0) = 1 := by
    have e : T 0 = U (θ 0) := by
      apply Complex.ext
      · simp [U_re, T, θ]
      · simp [U_im, T, θ, v]
    rw [e, ← U_add, add_neg_cancel, U_zero]
  simp only [h0] at h
  calc U (θ t) = (T t * U (-θ t)) * U (θ t) := by rw [h, one_mul]
    _ = T t := by rw [mul_assoc, ← U_add, neg_add_cancel, U_zero, mul_one]

lemma ell_deriv (t : ℝ) : HasDerivAt ell ⟨-2 * sin t, cos t⟩ t :=
  (pair ((hasDerivAt_cos t).const_mul 2) (hasDerivAt_sin t)).congr_deriv
    (by congr 1; ring)

lemma ell_deriv' (t : ℝ) : HasDerivAt (fun t => (⟨-2 * sin t, cos t⟩ : ℂ))
    ⟨-2 * cos t, -sin t⟩ t :=
  pair ((hasDerivAt_sin t).const_mul (-2)) (hasDerivAt_cos t)

lemma vel_T (t : ℝ) : (⟨-2 * sin t, cos t⟩ : ℂ) = v t • T t := by
  have hv := (v_pos t).ne'
  apply Complex.ext
  · simp only [T, Complex.smul_re, smul_eq_mul]; field_simp
  · simp only [T, Complex.smul_im, smul_eq_mul]; field_simp

lemma rad_deriv (t : ℝ) : HasDerivAt rad (9 / 2 * v t * (sin t * cos t)) t := by
  have hv := (v_pos t).ne'
  refine (((v_deriv t).pow 3).div_const 2).congr_deriv ?_
  push_cast; field_simp; ring

/-! ### Where the radius rises and falls -/

lemma rad_lt {s t : ℝ} : rad s < rad t ↔ cos (2 * t) < cos (2 * s) := by
  have h (x) : sin x ^ 2 = (1 - cos (2 * x)) / 2 := by rw [sin_sq_eq_half_sub]; ring
  have h1 : rad s < rad t ↔ v s ^ 2 < v t ^ 2 := by
    unfold rad
    rw [div_lt_div_iff_of_pos_right two_pos,
      pow_lt_pow_iff_left₀ (v_pos s).le (v_pos t).le (by norm_num),
      pow_lt_pow_iff_left₀ (v_pos s).le (v_pos t).le (by norm_num)]
  rw [h1, v_sq, v_sq, h, h]
  constructor <;> intro _ <;> linarith

lemma rad_eq {s t : ℝ} : rad s = rad t ↔ cos (2 * s) = cos (2 * t) := by
  have a := @rad_lt s t
  have b := @rad_lt t s
  constructor <;> intro h
  · exact le_antisymm (not_lt.1 fun l => h.not_lt (a.2 l) |>.elim) (not_lt.1 fun l =>
      h.not_gt (b.2 l) |>.elim)
  · exact le_antisymm (not_lt.1 fun l => h.not_lt (b.1 l) |>.elim) (not_lt.1 fun l =>
      h.not_gt (a.1 l) |>.elim)

lemma rises : StrictMonoOn rad (Icc 0 (π / 2)) := fun s hs t ht hst =>
  rad_lt.2 (strictAntiOn_cos ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith))

lemma rad_add_pi (t : ℝ) : rad (t + π) = rad t := by
  rw [rad_eq, mul_add, cos_add_two_pi]

lemma rad_pi_sub (t : ℝ) : rad (π - t) = rad t := by
  rw [rad_eq, mul_sub, cos_two_pi_sub]

lemma falls : StrictAntiOn rad (Icc (π / 2) π) := fun s hs t ht hst => by
  rw [← rad_pi_sub s, ← rad_pi_sub t]
  exact rises ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (by linarith)

lemma rises' : StrictMonoOn rad (Icc π (3 * π / 2)) := fun s hs t ht hst => by
  rw [← sub_add_cancel s π, ← sub_add_cancel t π, rad_add_pi, rad_add_pi]
  exact rises ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith)

lemma falls' : StrictAntiOn rad (Icc (3 * π / 2) (2 * π)) := fun s hs t ht hst => by
  rw [← sub_add_cancel s π, ← sub_add_cancel t π, rad_add_pi, rad_add_pi]
  exact falls ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith)

lemma rad_zero : rad 0 = 1 / 2 := by simp [rad, v]

lemma rad_quarter : rad (π / 2) = 4 := by
  have : v (π / 2) = 2 := by
    rw [v, sin_pi_div_two, cos_pi_div_two, show (4 * 1 ^ 2 + 0 ^ 2 : ℝ) = 2 ^ 2 by norm_num]
    exact sqrt_sq two_pos.le
  rw [rad, this]; norm_num

lemma tips : rad π = 1 / 2 ∧ rad (3 * π / 2) = 4 ∧ rad (2 * π) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← rad_zero, ← rad_add_pi 0, zero_add]
  · rw [← rad_quarter, ← rad_add_pi (π / 2)]; congr 1; ring
  · rw [← rad_zero, ← rad_add_pi 0, ← rad_add_pi (0 + π)]; congr 1; ring

/-- For `1/2 < d < 4` the radius is `d` at four places of one round. -/
lemma four_places {d : ℝ} (h1 : 1 / 2 < d) (h2 : d < 4) :
    {t ∈ Ico 0 (2 * π) | rad t = d}.ncard = 4 := by
  have hpi := pi_pos
  have hc : ContinuousOn rad (Icc 0 (π / 2)) := fun t _ =>
    (rad_deriv t).continuousAt.continuousWithinAt
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith) hc
    ⟨by rwa [rad_zero], by rwa [rad_quarter]⟩
  have e : {t ∈ Ico 0 (2 * π) | rad t = rad u} = {u, π - u, π + u, 2 * π - u} := by
    ext t
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨k, hk⟩ := cos_eq_cos_iff.1 (rad_eq.1 h.symm)
      have k0 : -1 < k := by
        have : (-1 : ℝ) < k := by
          by_contra! l
          rcases hk with hk | hk <;> nlinarith [hu.1, hu.2, ht.1]
        exact_mod_cast this
      have k3 : k < 3 := by
        have : (k : ℝ) < 3 := by
          by_contra! l
          rcases hk with hk | hk <;> nlinarith [hu.1, hu.2, ht.2]
        exact_mod_cast this
      interval_cases k <;> rcases hk with hk | hk <;> norm_num at hk
      · left; linarith
      · linarith [hu.1, ht.1]
      · right; right; left; linarith
      · right; left; linarith
      · linarith [hu.1, ht.2]
      · right; right; right; linarith
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨hu.1.le, by linarith [hu.2]⟩, rfl⟩
      · exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, rad_pi_sub u⟩
      · exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by rw [add_comm, rad_add_pi]⟩
      · exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, by
          rw [show 2 * π - u = π - u + π by ring, rad_add_pi, rad_pi_sub]⟩
  have a1 : u ≠ π - u := by intro h; linarith [hu.2]
  have a2 : u ≠ π + u := by intro h; linarith
  have a3 : u ≠ 2 * π - u := by intro h; linarith [hu.2]
  have a4 : π - u ≠ π + u := by intro h; linarith [hu.1]
  have a5 : π - u ≠ 2 * π - u := by intro h; linarith
  have a6 : π + u ≠ 2 * π - u := by intro h; linarith [hu.2]
  rw [e, ncard_insert_of_notMem (by simp [a1, a2, a3]),
    ncard_insert_of_notMem (by simp [a4, a5]), ncard_pair a6]

/-! ### The way of the centres -/

section
variable {θ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt θ (2 / v t ^ 2) t) (h2 : ∀ t, U (θ t) = T t)
include h1 h2

omit h1 in
lemma vel (t : ℝ) : HasDerivAt ell (v t • U (θ t)) t := by
  rw [h2, ← vel_T]; exact ell_deriv t

lemma way_deriv (t : ℝ) :
    HasDerivAt (centre ell θ rad) ((9 / 2 * v t * (sin t * cos t)) • N (θ t)) t := by
  refine hasDerivWithinAt_univ.1 (centre_deriv (vel h2 t).hasDerivWithinAt
    (h1 t).hasDerivWithinAt (rad_deriv t).hasDerivWithinAt ?_)
  have := (v_pos t).ne'
  unfold rad; field_simp

/-- The length of a quarter, by `geo.roads.centres` (c). -/
lemma quarter {a b : ℝ} (hab : a < b) (h : ∀ u ∈ Ioo a b, sin u * cos u ≠ 0) :
    (∫ t in a..b, ‖deriv (centre ell θ rad) t‖) = |rad b - rad a| := by
  have e := way_length hab (fun u _ => (way_deriv h1 h2 u).hasDerivWithinAt)
    (fun u _ => (rad_deriv u).hasDerivWithinAt)
    (((continuous_const.mul v_cont).mul (continuous_sin.mul continuous_cos)).continuousOn)
    fun u hu => mul_ne_zero (mul_pos (by norm_num) (v_pos u)).ne' (h u hu)
  rw [← e]
  exact (length_eq hab (fun s _ => (way_deriv h1 h2 s).hasDerivWithinAt)
    fun s _ => by rw [(way_deriv h1 h2 s).deriv]).symm

lemma whole : length (centre ell θ rad) 0 (2 * π) = 4 * (4 - 1 / 2) := by
  have hpi := pi_pos
  have hcont : Continuous fun t => ‖deriv (centre ell θ rad) t‖ := by
    have e : (fun t => ‖deriv (centre ell θ rad) t‖) = fun t => |9 / 2 * v t * (sin t * cos t)| := by
      funext t
      rw [(way_deriv h1 h2 t).deriv, norm_smul, N_norm, mul_one, norm_eq_abs]
    rw [e]
    exact ((continuous_const.mul v_cont).mul (continuous_sin.mul continuous_cos)).abs
  have e : length (centre ell θ rad) 0 (2 * π) =
      ∫ t in (0 : ℝ)..2 * π, ‖deriv (centre ell θ rad) t‖ :=
    length_eq two_pi_pos (fun s _ => (way_deriv h1 h2 s).hasDerivWithinAt)
      fun s _ => by rw [(way_deriv h1 h2 s).deriv]
  have i (a b : ℝ) := hcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  -- between the tips neither the sine nor the cosine is `0`
  have q1 := quarter h1 h2 (a := 0) (b := π / 2) (by linarith) fun u hu =>
    mul_ne_zero (sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2])).ne'
      (cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩).ne'
  have q2 := quarter h1 h2 (a := π / 2) (b := π) (by linarith) fun u hu =>
    mul_ne_zero (sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) hu.2).ne'
      (cos_neg_of_pi_div_two_lt_of_lt hu.1 (by linarith [hu.2])).ne
  have q3 := quarter h1 h2 (a := π) (b := 3 * π / 2) (by linarith) fun u hu => by
    refine mul_ne_zero ?_ (cos_neg_of_pi_div_two_lt_of_lt (by linarith [hu.1])
      (by linarith [hu.2])).ne
    rw [← sin_sub_two_pi]
    exact (sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1])).ne
  have q4 := quarter h1 h2 (a := 3 * π / 2) (b := 2 * π) (by linarith) fun u hu => by
    rw [← sin_sub_two_pi, ← cos_sub_two_pi]
    exact mul_ne_zero
      (sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1])).ne
      (cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne'
  obtain ⟨t1, t2, t3⟩ := tips
  rw [rad_zero, rad_quarter] at q1
  rw [rad_quarter, t1] at q2
  rw [t1, t2] at q3
  rw [t2, t3] at q4
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (i 0 (π / 2)) (i _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (i (π / 2) π) (i _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (i π (3 * π / 2)) (i _ _), q1, q2, q3, q4]
  norm_num [abs_of_pos, abs_of_neg]

omit h1 in
lemma normal (t : ℝ) : N (θ t) = (1 / v t) • (⟨-cos t, -2 * sin t⟩ : ℂ) := by
  rw [N, h2]
  apply Complex.ext
  · simp only [Complex.I_mul_re, T, Complex.smul_re, smul_eq_mul]; ring
  · simp only [Complex.I_mul_im, T, Complex.smul_im, smul_eq_mul]; ring

omit h1 in
lemma centre_eq (t : ℝ) :
    centre ell θ rad t = ell t + (v t ^ 2 / 2) • (⟨-cos t, -2 * sin t⟩ : ℂ) ∧
    centre ell θ rad t = ⟨3 / 2 * cos t ^ 3, -3 * sin t ^ 3⟩ := by
  have hv := (v_pos t).ne'
  have e : centre ell θ rad t = ell t + (v t ^ 2 / 2) • (⟨-cos t, -2 * sin t⟩ : ℂ) := by
    rw [centre, normal h2, smul_smul]
    congr 2
    unfold rad; field_simp
  refine ⟨e, ?_⟩
  rw [e]
  apply Complex.ext
  · simp only [ell, Complex.add_re, Complex.smul_re, smul_eq_mul, v_sq']; ring
  · simp only [ell, Complex.add_im, Complex.smul_im, smul_eq_mul, v_sq]; ring

/-- The velocity of the lane at the distance `d`. -/
lemma lane_vel (d t : ℝ) :
    HasDerivAt (lane ell θ d) ((v t - d * (2 / v t ^ 2)) • U (θ t)) t := by
  have := (vel h2 t).add ((hasDerivWithinAt_univ.1
    (N_deriv (h1 t).hasDerivWithinAt)).const_smul d)
  refine this.congr_deriv ?_
  rw [sub_smul, mul_smul, neg_smul, smul_neg]; abel

lemma lane_zero (d t : ℝ) : deriv (lane ell θ d) t = 0 ↔ rad t = d := by
  have hv := (v_pos t).ne'
  rw [(lane_vel h1 h2 d t).deriv, smul_eq_zero, or_iff_left (U_ne _), sub_eq_zero, rad]
  field_simp

omit h1 in
lemma way_inj : InjOn (centre ell θ rad) (Ico 0 (2 * π)) := by
  intro s hs t ht e
  rw [(centre_eq h2 s).2, (centre_eq h2 t).2, Complex.mk.injEq] at e
  have odd3 : Odd 3 := by decide
  have ec : cos s = cos t := (odd3.strictMono_pow (R := ℝ)).injective (by simpa using e.1)
  have es : sin s = sin t := (odd3.strictMono_pow (R := ℝ)).injective (by simpa using e.2)
  have : U s = U t := Complex.ext (by rw [U_re, U_re, ec]) (by rw [U_im, U_im, es])
  obtain ⟨m, hm⟩ := (U_eq _ _).1 this
  have hpi := pi_pos
  have a : -1 < m := by
    have : (-1 : ℝ) < m := by by_contra! l; nlinarith [hs.1, ht.2]
    exact_mod_cast this
  have b : m < 1 := by
    have : (m : ℝ) < 1 := by by_contra! l; nlinarith [hs.2, ht.1]
    exact_mod_cast this
  obtain rfl : m = 0 := by omega
  simpa using hm
end

/-- geo.roads.eg-ellipse-centres. For every angle `θ` of the direction of the ellipse with the
derivative `2/v²` (and there is one): the radius, the normal vector, the centres, the length of
the way of the centres, its four tips, and the lanes. -/
theorem ellipse :
    -- the speed, and the quotient that gives `dθ/dt`
    (∀ t, HasDerivAt ell ⟨-2 * sin t, cos t⟩ t ∧
      HasDerivAt (fun t => (⟨-2 * sin t, cos t⟩ : ℂ)) ⟨-2 * cos t, -sin t⟩ t ∧
      ‖(⟨-2 * sin t, cos t⟩ : ℂ)‖ = v t ∧ (-2 * sin t) * (-sin t) - cos t * (-2 * cos t) = 2) ∧
    (∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (2 / v t ^ 2) t) ∧
      ∀ t, HasDerivAt ell (v t • U (θ t)) t) ∧
    ∀ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (2 / v t ^ 2) t) → (∀ t, HasDerivAt ell (v t • U (θ t)) t) →
      -- the formulas
      (∀ t, rad t = v t / (2 / v t ^ 2) ∧
        N (θ t) = (1 / v t) • (⟨-cos t, -2 * sin t⟩ : ℂ) ∧
        centre ell θ rad t = ell t + (v t ^ 2 / 2) • (⟨-cos t, -2 * sin t⟩ : ℂ) ∧
        centre ell θ rad t = ⟨3 / 2 * cos t ^ 3, -3 * sin t ^ 3⟩) ∧
      -- the radius at the ends of the axes and between them
      (rad 0 = 1 / 2 ∧ rad π = 1 / 2 ∧ rad (π / 2) = 4 ∧ rad (3 * π / 2) = 4) ∧
      (StrictMonoOn rad (Icc 0 (π / 2)) ∧ StrictAntiOn rad (Icc (π / 2) π) ∧
        StrictMonoOn rad (Icc π (3 * π / 2)) ∧ StrictAntiOn rad (Icc (3 * π / 2) (2 * π))) ∧
      -- the length and the tips
      length (centre ell θ rad) 0 (2 * π) = 14 ∧
      (centre ell θ rad 0 = ⟨3 / 2, 0⟩ ∧ centre ell θ rad π = ⟨-(3 / 2), 0⟩ ∧
        centre ell θ rad (π / 2) = ⟨0, -3⟩ ∧ centre ell θ rad (3 * π / 2) = ⟨0, 3⟩) ∧
      (∀ t, deriv (centre ell θ rad) t = 0 ↔ sin t = 0 ∨ cos t = 0) ∧
      InjOn (centre ell θ rad) (Ico 0 (2 * π)) ∧
      -- the lanes
      (∀ d < 1 / 2, ∀ t, deriv (lane ell θ d) t ≠ 0) ∧
      ∀ d, 1 / 2 < d → d < 4 →
        {t ∈ Ico 0 (2 * π) | deriv (lane ell θ d) t = 0}.ncard = 4 ∧
        ∀ t, deriv (lane ell θ d) t = 0 → lane ell θ d t = centre ell θ rad t := by
  refine ⟨fun t => ⟨ell_deriv t, ell_deriv' t, ?_, ?_⟩, ?_, fun θ h1 h => ?_⟩
  · rw [Complex.norm_eq_sqrt_sq_add_sq, v]; congr 1; ring
  · linear_combination 2 * sin_sq_add_cos_sq t
  · obtain ⟨θ, h1, h2⟩ := exists_angle
    exact ⟨θ, h1, vel h2⟩
  have h2 (t) : U (θ t) = T t := by
    have e := (h t).unique (ell_deriv t)
    rw [vel_T] at e
    exact smul_right_injective ℂ (v_pos t).ne' e
  obtain ⟨t1, t2, -⟩ := tips
  have c := fun t => (centre_eq h2 t).2
  have s3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have c3 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have low (t : ℝ) : 1 / 2 ≤ rad t := by
    have : 1 ≤ v t := by
      by_contra! l
      nlinarith [v_sq t, v_pos t, sq_nonneg (sin t)]
    have := one_le_pow₀ (n := 3) this
    unfold rad; linarith
  refine ⟨fun t => ⟨?_, normal h2 t, centre_eq h2 t⟩, ⟨rad_zero, t1, rad_quarter, t2⟩,
    ⟨rises, falls, rises', falls'⟩, by rw [whole h1 h2]; norm_num, ⟨?_, ?_, ?_, ?_⟩,
    fun t => ?_, way_inj h2, fun d hd t e => ?_, fun d hd hd' => ⟨?_, fun t e => ?_⟩⟩
  · unfold rad; field_simp
  · rw [c]; simp
  · rw [c]; simp; norm_num
  · rw [c]; simp
  · rw [c, s3, c3]; norm_num
  · have hN : N (θ t) ≠ 0 := norm_ne_zero_iff.1 (by rw [N_norm]; exact one_ne_zero)
    rw [(way_deriv h1 h2 t).deriv, smul_eq_zero, or_iff_left hN, mul_eq_zero,
      or_iff_right (mul_pos (by norm_num) (v_pos t)).ne', mul_eq_zero]
  · rw [lane_zero h1 h2] at e; linarith [low t]
  · simp only [lane_zero h1 h2]; exact four_places hd hd'
  · rw [lane_zero h1 h2] at e; rw [← e]; rfl

end
end Arche.Lessons.Next.N10Roads.EllipseCentres
