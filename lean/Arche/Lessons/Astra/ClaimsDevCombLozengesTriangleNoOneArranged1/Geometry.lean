import Mathlib

open Real Set

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Geometry

noncomputable section

def form (a b c : ℝ) : ℝ := 2 * (a*b + b*c + c*a) - a^2 - b^2 - c^2

private theorem heron (a b c : ℝ) :
    form (a^2) (b^2) (c^2) = (a+b+c) * (-a+b+c) * (a-b+c) * (a+b-c) := by
  unfold form
  ring

private theorem sign_equiv (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < form (a^2) (b^2) (c^2) ↔ a < b+c ∧ b < c+a ∧ c < a+b := by
  rw [heron]
  have front : 0 < a+b+c := by positivity
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      have m := mul_nonpos_of_nonneg_of_nonpos front.le (show -a+b+c ≤ 0 by linarith)
      have mm := mul_nonpos_of_nonpos_of_nonneg m (show 0 ≤ a-b+c by linarith)
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg mm (show 0 ≤ a+b-c by linarith))
    · by_contra hn
      have m := mul_nonneg front.le (show 0 ≤ -a+b+c by linarith)
      have mm := mul_nonpos_of_nonneg_of_nonpos m (show a-b+c ≤ 0 by linarith)
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg mm (show 0 ≤ a+b-c by linarith))
    · by_contra hn
      have m := mul_nonneg front.le (show 0 ≤ -a+b+c by linarith)
      have mm := mul_nonneg m (show 0 ≤ a-b+c by linarith)
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos mm (show a+b-c ≤ 0 by linarith))
  · rintro ⟨h₁, h₂, h₃⟩
    exact mul_pos (mul_pos (mul_pos front (by linarith)) (by linarith)) (by linarith)

private theorem cancel_fourth (z₁ z₂ z₃ : ℝ) (hz : z₁ + z₂ + z₃ = 0) :
    form (1 - z₁^2) (1 - z₂^2) (1 - z₃^2) = 3 - 2 * (z₁^2 + z₂^2 + z₃^2) := by
  rw [show z₃ = -(z₁ + z₂) by linarith]
  unfold form
  ring

private theorem theta_cos : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

def components (r φ : ℝ) : ℝ × ℝ × ℝ :=
  (r * cos φ, r * cos (φ + 2 * π / 3), r * cos (φ - 2 * π / 3))

private theorem frame (r φ : ℝ) :
    let z := components r φ
    z.1 + z.2.1 + z.2.2 = 0 ∧ z.1^2 + z.2.1^2 + z.2.2^2 = 3 * r^2 / 2 := by
  have hs := sin_sq_add_cos_sq (2 * π / 3)
  rw [theta_cos] at hs
  have hp := sin_sq_add_cos_sq φ
  dsimp [components]
  rw [cos_add, cos_sub, theta_cos]
  constructor
  · ring
  · linear_combination 2 * r^2 * sin φ^2 * hs + 3 / 2 * r^2 * hp

theorem breaks :
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (0 < form (a^2) (b^2) (c^2) ↔ a < b+c ∧ b < c+a ∧ c < a+b)) ∧
    (∀ z₁ z₂ z₃ : ℝ, z₁ + z₂ + z₃ = 0 →
      form (1 - z₁^2) (1 - z₂^2) (1 - z₃^2) = 3 - 2 * (z₁^2 + z₂^2 + z₃^2)) ∧
    (∀ r φ : ℝ, let z := components r φ
      z.1 + z.2.1 + z.2.2 = 0 ∧ z.1^2 + z.2.1^2 + z.2.2^2 = 3 * r^2 / 2) :=
  ⟨sign_equiv, cancel_fourth, frame⟩

theorem touches_once (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < b*c/(a+b) ∧ b*c/(a+b) < c ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ c →
      let u₂ := x * (a+c-x)
      let u₃ := (b+x) * (c-x)
      form 0 u₂ u₃ = -(u₂-u₃)^2 ∧ form 0 u₂ u₃ ≤ 0 ∧
        (form 0 u₂ u₃ = 0 ↔ x = b*c/(a+b)) := by
  have hp : 0 < a+b := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hp).mpr ?_, ?_⟩
  · nlinarith [mul_pos ha hc]
  · intro x _ _
    dsimp
    have e : form 0 (x * (a+c-x)) ((b+x) * (c-x)) =
        -(x * (a+c-x) - (b+x) * (c-x))^2 := by unfold form; ring
    have f : x * (a+c-x) - (b+x) * (c-x) = x * (a+b) - b*c := by ring
    rw [e, f]
    refine ⟨rfl, neg_nonpos.mpr (sq_nonneg _), ?_⟩
    rw [neg_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, eq_div_iff hp.ne']

def opposite (u v w : ℝ) : ℝ :=
  arccos (max (-1) (min 1 ((v+w-u) / (2 * sqrt (v*w)))))

private theorem arccos_clipped (x : ℝ) : arccos (max (-1) (min 1 x)) = arccos x := by
  by_cases h₁ : x ≤ -1
  · rw [min_eq_right (h₁.trans (by norm_num)), max_eq_left h₁, arccos_neg_one,
      arccos_of_le_neg_one h₁]
  by_cases h₂ : 1 ≤ x
  · rw [min_eq_left h₂, max_eq_right (by norm_num), arccos_one, arccos_of_one_le h₂]
  rw [min_eq_right (le_of_not_ge h₂), max_eq_right (le_of_not_ge h₁)]

private theorem opposite_sq (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    opposite (a^2) (b^2) (c^2) = arccos ((b^2+c^2-a^2)/(2*b*c)) := by
  rw [opposite, arccos_clipped, sqrt_mul (sq_nonneg b), sqrt_sq hb.le, sqrt_sq hc.le]
  congr 2
  ring

private theorem oversize (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbig : b+c ≤ a) :
    opposite (a^2) (b^2) (c^2) + opposite (b^2) (c^2) (a^2) +
      opposite (c^2) (a^2) (b^2) = π := by
  rw [opposite_sq a b c hb hc, opposite_sq b c a hc ha, opposite_sq c a b ha hb]
  have h₁ : (b^2+c^2-a^2)/(2*b*c) ≤ -1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ a+b+c by positivity)]
  have h₂ : 1 ≤ (c^2+a^2-b^2)/(2*c*a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ a-c+b by linarith)]
  have h₃ : 1 ≤ (a^2+b^2-c^2)/(2*a*b) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ a-b+c by linarith)]
  rw [arccos_of_le_neg_one h₁, arccos_of_one_le h₂, arccos_of_one_le h₃, add_zero, add_zero]

open scoped EuclideanGeometry

private theorem geometric_angle (p q r : ℂ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (e₁ : dist p r = a) (e₂ : dist p q = b) (e₃ : dist r q = c) :
    opposite (a^2) (b^2) (c^2) = ∠ p q r := by
  rw [opposite_sq a b c hb hc]
  have ley := EuclideanGeometry.law_cos p q r
  rw [e₁, e₂, e₃] at ley
  have eq : (b^2+c^2-a^2)/(2*b*c) = cos (∠ p q r) := by
    apply (div_eq_iff (by positivity : 2 * b * c ≠ 0)).2
    nlinarith [ley]
  rw [eq, arccos_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)]

private theorem nondegenerate_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a < b+c ∧ b < c+a ∧ c < a+b) :
    opposite (a^2) (b^2) (c^2) + opposite (b^2) (c^2) (a^2) +
      opposite (c^2) (a^2) (b^2) = π := by
  let x := (b^2+c^2-a^2)/(2*c)
  have he : 4*c^2 * (b^2-x^2) = form (a^2) (b^2) (c^2) := by
    dsimp [x, form]
    field_simp [hc.ne']
    ring
  have hz : 0 < b^2-x^2 := by
    have h := (sign_equiv a b c ha hb hc).2 hs
    rw [← he] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hx : 2*c*x = b^2+c^2-a^2 := by
    dsimp [x]
    field_simp [hc.ne']
  let r : ℂ := ⟨x, sqrt (b^2-x^2)⟩
  have dpq : dist (0 : ℂ) (c : ℂ) = c := by simp [abs_of_pos hc]
  have dpr : dist (0 : ℂ) r = b := by
    apply (sq_eq_sq₀ dist_nonneg hb.le).mp
    rw [dist_comm, dist_eq_norm, sub_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change x*x + sqrt (b^2-x^2) * sqrt (b^2-x^2) = b^2
    rw [Real.mul_self_sqrt hz.le]
    ring
  have dqr : dist (c : ℂ) r = a := by
    apply (sq_eq_sq₀ dist_nonneg ha.le).mp
    rw [dist_comm, dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [r, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [Real.mul_self_sqrt hz.le]
    nlinarith [hx]
  have drp : dist r (0 : ℂ) = b := by simpa [dist_comm] using dpr
  have drq : dist r (c : ℂ) = a := by simpa [dist_comm] using dqr
  have dqp : dist (c : ℂ) (0 : ℂ) = c := by simpa [dist_comm] using dpq
  have e₁ := geometric_angle (0 : ℂ) (c : ℂ) r b c a hc ha dpr dpq drq
  have e₂ := geometric_angle (c : ℂ) r (0 : ℂ) c a b ha hb dqp dqr dpr
  have e₃ := geometric_angle r (0 : ℂ) (c : ℂ) a b c hb hc drq drp dqp
  rw [e₁, e₂, e₃]
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi r hn]

private theorem angle_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    opposite (a^2) (b^2) (c^2) + opposite (b^2) (c^2) (a^2) +
      opposite (c^2) (a^2) (b^2) = π := by
  by_cases h₁ : b+c ≤ a
  · exact oversize a b c ha hb hc h₁
  by_cases h₂ : c+a ≤ b
  · linarith [oversize b c a hb hc ha h₂]
  by_cases h₃ : a+b ≤ c
  · linarith [oversize c a b hc ha hb h₃]
  exact nondegenerate_sum a b c ha hb hc ⟨lt_of_not_ge h₁, lt_of_not_ge h₂, lt_of_not_ge h₃⟩

theorem six_distances (s x : ℝ) :
    let β := (1+s-x)*(2-x)
    let η := x*(1-s+x)
    let u₁ := s*(2-s)
    let u₂ := x*(2-x)
    let u₃ := (1-s+x)*(1+s-x)
    β*η = u₂*u₃ ∧ 3-β-η = u₂+u₃-u₁ ∧
    (0 < u₁ → 0 < u₂ → 0 < u₃ →
      opposite u₁ u₂ u₃ + opposite u₂ u₃ u₁ + opposite u₃ u₁ u₂ = π) := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  intro ha hb hc
  have he := angle_sum _ _ _ (sqrt_pos.2 ha) (sqrt_pos.2 hb) (sqrt_pos.2 hc)
  rwa [sq_sqrt ha.le, sq_sqrt hb.le, sq_sqrt hc.le] at he

def cornerProducts (r : ℝ) : ℝ × ℝ × ℝ :=
  let z := components r (π / 2)
  (1-z.1^2, 1-z.2.1^2, 1-z.2.2^2)

def alongCorner (r : ℝ) : ℝ :=
  let u := cornerProducts r
  opposite u.1 u.2.1 u.2.2

private theorem corner_prod (r : ℝ) :
    cornerProducts r = (1, 1-3*r^2/4, 1-3*r^2/4) := by
  have h := sin_sq_add_cos_sq (2 * π / 3)
  rw [theta_cos] at h
  simp [cornerProducts, components, cos_add, cos_sub]
  linear_combination r^2 * h

private theorem argument_mem (r : ℝ) (hr : r ∈ Icc 0 1) :
    1 - 2 / (4 - 3*r^2) ∈ Icc (-1) 1 := by
  have hr₂ : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have hd : 0 < 4 - 3*r^2 := by linarith
  constructor
  · have hh : 2 / (4 - 3*r^2) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
    linarith
  · have hp : 0 ≤ 2 / (4 - 3*r^2) := by positivity
    linarith

private theorem angle_formula (r : ℝ) (hr : r ∈ Icc 0 1) :
    alongCorner r = arccos (1 - 2 / (4 - 3*r^2)) := by
  have hr₂ : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have hu : 0 < 1 - 3*r^2/4 := by linarith
  have hd : 0 < 4 - 3*r^2 := by linarith
  have he : (1 - 3*r^2/4) + (1 - 3*r^2/4) - 1 = 2 * (1 - 3*r^2/4) - 1 := by ring
  unfold alongCorner
  rw [corner_prod]
  simp only [opposite, he, ← sq, sqrt_sq hu.le]
  have hf : (2 * (1 - 3*r^2/4) - 1) / (2 * (1 - 3*r^2/4)) =
      1 - 2/(4 - 3*r^2) := by
    field_simp [hu.ne', hd.ne']
    ring
  rw [hf, min_eq_right (argument_mem r hr).2, max_eq_right (argument_mem r hr).1]

theorem corner_angle :
    (∀ r : ℝ, r ∈ Icc 0 1 → alongCorner r = arccos (1 - 2 / (4 - 3*r^2))) ∧
    StrictMonoOn alongCorner (Icc 0 1) ∧
    ContinuousOn alongCorner (Icc 0 1) ∧ alongCorner 0 = π / 3 ∧ alongCorner 1 = π := by
  refine ⟨angle_formula, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [angle_formula x hx, angle_formula y hy]
    apply arccos_lt_arccos (argument_mem y hy).1 _ (argument_mem x hx).2
    have pos : 0 < 4 - 3*y^2 := by
      have hy₂ : y^2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
      linarith
    have lt : 4 - 3*y^2 < 4 - 3*x^2 := by nlinarith [mul_pos (add_pos_of_nonneg_of_pos hx.1 (hx.1.trans_lt hxy)) (sub_pos.mpr hxy)]
    have hi := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) pos lt
    linarith
  · have hc : ContinuousOn (fun r : ℝ => arccos (1 - 2/(4 - 3*r^2))) (Icc 0 1) := by
      have hd : Continuous (fun r : ℝ => 4 - 3 * r^2) := by fun_prop
      have hq : ContinuousOn (fun r : ℝ => 2 / (4 - 3*r^2)) (Icc 0 1) := by
        refine continuousOn_const.div hd.continuousOn fun r hr => ?_
        have hr₂ : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
        exact ne_of_gt (by linarith : 0 < 4 - 3*r^2)
      exact continuous_arccos.comp_continuousOn (continuousOn_const.sub hq)
    exact hc.congr angle_formula
  · rw [angle_formula 0 (by norm_num), show 1 - 2/(4-3*(0:ℝ)^2) = cos (π/3) by norm_num [cos_pi_div_three],
      arccos_cos (by positivity) (by linarith [pi_pos])]
  · rw [angle_formula 1 (by norm_num), show 1 - 2/(4-3*(1:ℝ)^2) = -1 by norm_num, arccos_neg_one]

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Geometry
