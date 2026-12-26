import Arche.Lessons.Next.N10Roads.Centres
import Arche.Lessons.Curves.Cycloid

namespace Arche.Lessons.Next.N10Roads.Cheeks
open Set SharedA Centres Real Filter Topology
open Arche.Lessons.Curves.Curvature (U unit)
open Arche.Lessons.Curves.Cycloid (X Y)
noncomputable section

variable {r : ℝ}

/-- The arch of the cycloid of `geo.curves.cycloid`. -/
def arch (r φ : ℝ) : ℂ := ⟨X r φ, Y r φ⟩

def speed (r φ : ℝ) : ℝ := 2 * r * cos (φ / 2)

/-- The angle of the direction. -/
def half (φ : ℝ) : ℝ := φ / 2

/-- The quotient of the turn `1/2` and the speed. -/
def curvature (r φ : ℝ) : ℝ := (1 / 2) / speed r φ

def radius (r φ : ℝ) : ℝ := 1 / curvature r φ

/-- The centres of curvature. -/
def cheek (r : ℝ) : ℝ → ℂ := centre (arch r) half (radius r)

lemma double (φ : ℝ) : 1 + cos φ = 2 * cos (φ / 2) ^ 2 ∧ 1 - cos φ = 2 * sin (φ / 2) ^ 2 ∧
    sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by
  have a := cos_two_mul (φ / 2)
  have b := sin_two_mul (φ / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at a b
  exact ⟨by linarith, by nlinarith [sin_sq_add_cos_sq (φ / 2)], b⟩

/-- Step 1: the velocity by half angles. -/
lemma velocity (r φ : ℝ) : HasDerivAt (arch r) (speed r φ • U (half φ)) φ := by
  have hx : HasDerivAt (X r) (r * (1 + cos φ)) φ :=
    ((hasDerivAt_id' φ).add (hasDerivAt_sin φ)).const_mul r
  have hy : HasDerivAt (Y r) (r * sin φ) φ := by
    have := ((hasDerivAt_cos φ).const_sub 1).const_mul r
    rwa [neg_neg] at this
  refine (pair hx hy).congr_deriv ?_
  obtain ⟨a, -, b⟩ := double φ
  apply Complex.ext
  · simp only [Complex.smul_re, U_re, smul_eq_mul, speed, half, a]; ring
  · simp only [Complex.smul_im, U_im, smul_eq_mul, speed, half, b]; ring

lemma cos_half_pos {φ : ℝ} (h : φ ∈ Ioo (-π) π) : 0 < cos (φ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩

lemma radius_eq (r φ : ℝ) : radius r φ = 4 * r * cos (φ / 2) := by
  unfold radius curvature speed
  rw [one_div_div, div_div_eq_mul_div, div_one]; ring

lemma half_deriv (φ : ℝ) : HasDerivAt half (1 / 2) φ := (hasDerivAt_id' φ).div_const 2

lemma radius_deriv (r φ : ℝ) : HasDerivAt (radius r) (-(2 * r * sin (φ / 2))) φ := by
  rw [show radius r = fun φ => 4 * r * cos (φ / 2) from funext (radius_eq r)]
  refine ((half_deriv φ).cos.const_mul (4 * r)).congr_deriv ?_
  unfold half; ring

/-- Step 1: the formula for the centres. -/
lemma cheek_eq (r φ : ℝ) : cheek r φ = ⟨r * (φ - sin φ), r * (3 + cos φ)⟩ := by
  obtain ⟨a, -, b⟩ := double φ
  apply Complex.ext
  · simp only [cheek, centre, radius_eq, arch, X, Y, N, half, Complex.add_re, Complex.smul_re,
      Complex.I_mul_re, U_im, smul_eq_mul]
    linear_combination (2 * r) * b
  · simp only [cheek, centre, radius_eq, arch, X, Y, N, half, Complex.add_im, Complex.smul_im,
      Complex.I_mul_im, U_re, smul_eq_mul]
    linear_combination (-2 * r) * a

/-- `geo.roads.centres` (a): the direction of the way of the centres. -/
lemma cheek_deriv (r φ : ℝ) :
    HasDerivAt (cheek r) ((-(2 * r * sin (φ / 2))) • N (half φ)) φ := by
  refine hasDerivWithinAt_univ.1 (centre_deriv (v := speed r φ) (w := 1 / 2)
    (velocity r φ).hasDerivWithinAt (half_deriv φ).hasDerivWithinAt
    (radius_deriv r φ).hasDerivWithinAt ?_)
  rw [radius_eq, speed]; ring

/-- Step 3, by `geo.roads.centres` (c): the length of the part of the cheek between two
parameters, if `0` is not between them. -/
lemma cheek_length (hr : 0 < r) {s t : ℝ} (hst : s < t) (h : ∀ u ∈ Ioo s t, sin (u / 2) ≠ 0) :
    length (cheek r) s t = |radius r t - radius r s| :=
  way_length hst (fun u _ => (cheek_deriv r u).hasDerivWithinAt)
    (fun u _ => (radius_deriv r u).hasDerivWithinAt) (by fun_prop) fun u hu =>
      neg_ne_zero.2 (mul_ne_zero (by positivity) (h u hu))

lemma tangent (r u : ℝ) (hr : 0 < r) : ‖deriv (cheek r) u‖⁻¹ • deriv (cheek r) u =
    (|sin (u / 2)|⁻¹ * -sin (u / 2)) • N (half u) := by
  rw [(cheek_deriv r u).deriv, norm_smul, N_norm, mul_one, norm_eq_abs, smul_smul, abs_neg,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * r), mul_inv]
  congr 1
  field_simp

lemma N_cont : Continuous fun u => N (half u) := by
  unfold N half; exact continuous_const.mul (U_cont.comp (by fun_prop))

/-- The end of the thread, if the unit vector `e` is the direction of its free part. -/
def threadEnd (r φ lay : ℝ) (e : ℂ) : ℂ := cheek r φ + (4 * r - lay) • e

/-- geo.roads.cheeks.proof. The arch `(r(φ + sin φ), r(1 - cos φ))` for `-π < φ < π`. In (c) the
thread of the length `4r` lies along the way of the centres from `c(0)` to `c(φ)`; its free part
goes on in the direction `e`, the limit of the unit tangent vectors of the curve beyond `c(φ)`. -/
theorem cheeks (hr : 0 < r) :
    -- (a) the direction has the angle `φ/2`, and `κ` is the turn for each unit of length
    (∀ φ ∈ Ioo (-π) π, arch r φ = ⟨r * (φ + sin φ), r * (1 - cos φ)⟩ ∧
      HasDerivAt (arch r) (speed r φ • U (half φ)) φ ∧ 0 < speed r φ ∧
      HasDerivAt half (curvature r φ * speed r φ) φ ∧ 0 < curvature r φ ∧
      radius r φ = 1 / curvature r φ ∧ radius r φ = 4 * r * cos (φ / 2) ∧
      cheek r φ = arch r φ + radius r φ • N (half φ) ∧
      cheek r φ = ⟨r * (φ - sin φ), r * (3 + cos φ)⟩) ∧
    -- (b)
    ((∀ φ ∈ Ico 0 π, cheek r φ = arch r (φ - π) + ⟨π * r, 2 * r⟩) ∧
      ∀ φ ∈ Ioo (-π) π, cheek r (-φ) = ⟨-(cheek r φ).re, (cheek r φ).im⟩) ∧
    -- (c)
    (cheek r 0 = ⟨0, 4 * r⟩ ∧
      (∀ φ ∈ Ico 0 π, length (cheek r) 0 φ = 4 * r - radius r φ ∧
        ∃ e : ℂ, ‖e‖ = 1 ∧ Tendsto (fun u => ‖deriv (cheek r) u‖⁻¹ • deriv (cheek r) u)
          (𝓝[>] φ) (𝓝 e) ∧ threadEnd r φ (length (cheek r) 0 φ) e = arch r φ) ∧
      (∀ φ ∈ Ioc (-π) 0, length (cheek r) φ 0 = 4 * r - radius r φ ∧
        ∃ e : ℂ, ‖e‖ = 1 ∧ Tendsto (fun u => -(‖deriv (cheek r) u‖⁻¹ • deriv (cheek r) u))
          (𝓝[<] φ) (𝓝 e) ∧ threadEnd r φ (length (cheek r) φ 0) e = arch r φ)) := by
  have hpi := pi_pos
  have r0 : radius r 0 = 4 * r := by simp [radius_eq]
  have le4 (φ : ℝ) : radius r φ ≤ 4 * r := by
    rw [radius_eq]; exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have fin (φ : ℝ) {l : ℝ} (hl : l = 4 * r - radius r φ) :
      threadEnd r φ l (-N (half φ)) = arch r φ := by
    rw [threadEnd, hl, sub_sub_cancel, cheek, centre, smul_neg, add_neg_cancel_right]
  refine ⟨fun φ h => ?_, ⟨fun φ _ => ?_, fun φ _ => ?_⟩, ?_, fun φ h => ?_, fun φ h => ?_⟩
  · have hs : 0 < speed r φ := mul_pos (by positivity) (cos_half_pos h)
    exact ⟨rfl, velocity r φ, hs, by
      rw [curvature, div_mul_cancel₀ _ hs.ne']; exact half_deriv φ, by
      unfold curvature; positivity, rfl, radius_eq r φ, rfl, cheek_eq r φ⟩
  · rw [cheek_eq]
    apply Complex.ext
    · simp only [arch, X, Complex.add_re, sin_sub_pi]; ring
    · simp only [arch, Y, Complex.add_im, cos_sub_pi]; ring
  · rw [cheek_eq, cheek_eq]
    apply Complex.ext
    · simp only [sin_neg]; ring
    · simp only [cos_neg]
  · rw [cheek_eq]; simp; ring
  · have hl : length (cheek r) 0 φ = 4 * r - radius r φ := by
      rcases h.1.eq_or_lt with rfl | h0
      · simp [length, r0]
      · rw [cheek_length hr h0 fun u hu =>
          (sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, h.2])).ne', r0,
          abs_sub_comm, abs_of_nonneg (by linarith [le4 φ])]
    refine ⟨hl, -N (half φ), by rw [norm_neg, N_norm], ?_, fin φ hl⟩
    refine (N_cont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.2] with u hu
    have hs : 0 < sin (u / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hu.1, h.1]) (by linarith [hu.2])
    rw [tangent r u hr, abs_of_pos hs, mul_neg, inv_mul_cancel₀ hs.ne', neg_one_smul]
    rfl
  · have hl : length (cheek r) φ 0 = 4 * r - radius r φ := by
      rcases h.2.eq_or_lt with rfl | h0
      · simp [length, r0]
      · rw [cheek_length hr h0 fun u hu =>
          (sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1, h.1])).ne, r0,
          abs_of_nonneg (by linarith [le4 φ])]
    refine ⟨hl, -N (half φ), by rw [norm_neg, N_norm], ?_, fin φ hl⟩
    refine (N_cont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h.1] with u hu
    have hs : sin (u / 2) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2, h.2]) (by linarith [hu.1])
    rw [tangent r u hr, abs_of_neg hs, inv_mul_cancel₀ (neg_pos.2 hs).ne', one_smul]
    rfl

end
end Arche.Lessons.Next.N10Roads.Cheeks
