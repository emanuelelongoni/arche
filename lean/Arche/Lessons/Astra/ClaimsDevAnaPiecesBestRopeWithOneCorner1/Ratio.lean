import Mathlib

open Set Filter intervalIntegral Real
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Ratio

set_option autoImplicit false

/-- Two affine pieces with endpoint values zero and midpoint value h.
The test function has midpoint value k. -/
def Galerkin (ε h : ℝ) : Prop := ∀ k : ℝ,
    (∫ x in (0:ℝ)..1/2, (ε*(2*h)*(2*k) + (2*h)*(2*k*x))) +
    (∫ x in (1/2:ℝ)..1, (ε*(-2*h)*(-2*k) + (-2*h)*(2*k*(1-x)))) =
    (∫ x in (0:ℝ)..1/2, 2*k*x) + (∫ x in (1/2:ℝ)..1, 2*k*(1-x))

theorem height {ε : ℝ} (he : 0 < ε) (h : ℝ) : Galerkin ε h ↔ h = 1/(8*ε) := by
  unfold Galerkin
  have eq : ∀ k : ℝ, ((∫ x in (0:ℝ)..1/2, (ε*(2*h)*(2*k) + (2*h)*(2*k*x))) +
      (∫ x in (1/2:ℝ)..1, (ε*(-2*h)*(-2*k) + (-2*h)*(2*k*(1-x)))) =
      (∫ x in (0:ℝ)..1/2, 2*k*x) + (∫ x in (1/2:ℝ)..1, 2*k*(1-x))) ↔
      4*ε*h*k = k/2 := by
    intro k
    rw [integral_add, integral_add]
    · have hL : (∫ x in (0:ℝ)..1/2, 2*k*x) = k/4 := by
        rw [integral_const_mul, integral_id]; ring
      have hR : (∫ x in (1/2:ℝ)..1, 2*k*(1-x)) = k/4 := by
        rw [integral_const_mul, integral_sub, integral_const, smul_eq_mul, integral_id]
        · ring
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      rw [integral_const_mul (r := 2*h), integral_const_mul (r := -2*h), hL, hR,
        integral_const, integral_const, smul_eq_mul, smul_eq_mul]
      ring_nf
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [eq]
  rw [eq_div_iff (by positivity : 8*ε ≠ 0)]
  constructor
  · intro H
    linarith [H 1]
  · intro H k
    linear_combination k / 2 * H

def u (ε x : ℝ) : ℝ := x - (exp (x/ε) - 1)/(exp (1/ε) - 1)
def d (ε x : ℝ) : ℝ := 1 - exp (x/ε)/(ε*(exp (1/ε) - 1))

lemma den {ε : ℝ} (he : 0 < ε) : 0 < exp (1/ε) - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))

lemma endpoints {ε : ℝ} (he : 0 < ε) : u ε 0 = 0 ∧ u ε 1 = 0 := by
  simp [u, div_self (den he).ne', -one_div]

lemma slope (ε x : ℝ) : HasDerivAt (u ε) (d ε x) x := by
  unfold u d
  convert (hasDerivAt_id' x).sub
    (((((hasDerivAt_id' x).div_const ε).exp).sub_const 1).div_const (exp (1/ε)-1)) using 1
  rw [div_mul_eq_div_div]
  ring

lemma equation {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    -ε * deriv (d ε) x + d ε x = 1 := by
  unfold d
  rw [((((hasDerivAt_id' x).div_const ε).exp.div_const
    (ε*(exp (1/ε)-1))).const_sub 1).deriv]
  have := den he
  field_simp
  ring

lemma cont (ε : ℝ) : Continuous (d ε) := by unfold d; fun_prop

def sq (ε h : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1/2, (d ε x - 2*h)^2) + (∫ x in (1/2:ℝ)..1, (d ε x - 2*(-h))^2)

def err (ε h : ℝ) : ℝ := √(sq ε h)

lemma positive {ε : ℝ} (he : 0 < ε) (h : ℝ) : 0 < sq ε h := by
  have hc := cont ε
  have hd : d ε (1/2) < d ε 0 := by
    unfold d
    exact sub_lt_sub_left (div_lt_div_of_pos_right
      (exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) he))
      (mul_pos he (den he))) _
  refine add_pos_of_pos_of_nonneg ?_ (integral_nonneg (by norm_num) (fun x _ => sq_nonneg _))
  have p := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := fun x => (d ε x - 2*h)^2)
    (by norm_num : (0:ℝ) < 1/2) continuousOn_const (by fun_prop)
    (fun x _ => sq_nonneg _) (by
      by_cases hh : d ε 0 = 2*h
      · exact ⟨1/2, by constructor <;> norm_num, sq_pos_of_ne_zero (by linarith)⟩
      · exact ⟨0, by constructor <;> norm_num, sq_pos_of_ne_zero (sub_ne_zero.mpr hh)⟩)
  simpa using p

lemma piece (ε h a b : ℝ) :
    (∫ x in a..b, (d ε x - 2*h)^2) =
    (∫ x in a..b, (d ε x)^2) - 4*h*(u ε b - u ε a) + 4*h^2*(b-a) := by
  have hc := cont ε
  simp_rw [show ∀ x, (d ε x - 2*h)^2 = (d ε x)^2 - 4*h*d ε x + 4*h^2 from
    fun _ => by ring]
  rw [integral_add, integral_sub, integral_const_mul, integral_const, smul_eq_mul,
    integral_eq_sub_of_hasDerivAt (fun x _ => slope ε x) (hc.intervalIntegrable _ _)]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma expand {ε : ℝ} (he : 0 < ε) (h : ℝ) : sq ε h =
    (∫ x in (0:ℝ)..1, (d ε x)^2) - 8*h*u ε (1/2) + 4*h^2 := by
  have hc := cont ε
  unfold sq
  rw [piece, piece, (endpoints he).1, (endpoints he).2,
    ← integral_add_adjacent_intervals (a := 0) (b := 1/2) (c := 1)]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma distance {ε : ℝ} (he : 0 < ε) (h : ℝ) :
    sq ε h = sq ε (u ε (1/2)) + 4*(h-u ε (1/2))^2 := by
  rw [expand he, expand he]
  ring

lemma least {ε : ℝ} (he : 0 < ε) : IsLeast (range (err ε)) (err ε (u ε (1/2))) := by
  refine ⟨mem_range_self _, ?_⟩
  rintro _ ⟨h, rfl⟩
  apply sqrt_le_sqrt
  linarith [distance he h, sq_nonneg (h-u ε (1/2))]

lemma upper {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) : sq ε (u ε (1/2)) ≤ 3/ε := by
  have hc := cont ε
  have hD := den he
  rw [expand he]
  have h : (∫ x in (0:ℝ)..1, (d ε x)^2) ≤
      (∫ x in (0:ℝ)..1, (1+2/ε) - 2/ε*d ε x) := by
    apply integral_mono_on (by norm_num)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro x hx
    have hpos : 0 < 1 - d ε x := by unfold d; rw [sub_sub_cancel]; positivity
    have hsmall : 1 - d ε x ≤ 2/ε := by
      unfold d
      rw [sub_sub_cancel, div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right he,
        div_le_iff₀ hD]
      have h2 : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
      linarith [add_one_le_exp (1/ε),
        exp_le_exp.mpr (div_le_div_of_nonneg_right hx.2 he.le)]
    nlinarith [mul_le_mul_of_nonneg_left hsmall hpos.le]
  rw [integral_sub, integral_const_mul, integral_const, smul_eq_mul,
    integral_eq_sub_of_hasDerivAt (fun x _ => slope ε x) (hc.intervalIntegrable _ _),
    (endpoints he).1, (endpoints he).2] at h
  · have h2 : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
    simp only [div_eq_mul_inv] at h h2 ⊢
    linarith [sq_nonneg (u ε (1/2))]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _


lemma lower {ε : ℝ} (he : 0 < ε) (h1 : ε < 1/16) :
    1/64 ≤ ε^2 * sq ε (1/(8*ε)) := by
  have hm : u ε (1/2) ≤ 1/2 :=
    sub_le_self _ (div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))) (den he).le)
  have hl : 1/16 ≤ ε * (1/(8*ε) - u ε (1/2)) := by
    rw [mul_sub, show ε * (1/(8*ε)) = 1/8 by field_simp]
    nlinarith
  rw [distance he]
  have hs : (1/16:ℝ)^2 ≤ (ε * (1/(8*ε) - u ε (1/2)))^2 :=
    pow_le_pow_left₀ (by norm_num) hl _
  linarith only [hs, mul_nonneg (sq_nonneg ε) (positive he (u ε (1/2))).le]

theorem diverges :
    Tendsto (fun ε : ℝ => err ε (1/(8*ε)) / err ε (u ε (1/2))) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun T => ?_
  have hδ : 0 < 1/(192*(T^2+1)) := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)]
    with ε he hsmall
  change 0 < ε at he
  change ε < 1/(192*(T^2+1)) at hsmall
  rw [lt_div_iff₀ (by positivity : 0 < 192*(T^2+1))] at hsmall
  have h1 : ε < 1/16 := by nlinarith [mul_nonneg he.le (sq_nonneg T)]
  have hu := upper he (by linarith)
  have hpos : 0 < err ε (u ε (1/2)) := sqrt_pos.2 (positive he _)
  rw [le_div_iff₀ hpos]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  unfold err
  rw [mul_pow, sq_sqrt (positive he _).le, sq_sqrt (positive he _).le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  rw [le_div_iff₀ he] at hu
  linarith only [lower he h1, hsmall, he, mul_le_mul_of_nonneg_left hu
    (mul_nonneg he.le (sq_nonneg T))]

theorem certificate :
    (∀ ε : ℝ, 0 < ε →
      (∀ h, Galerkin ε h ↔ h = 1/(8*ε)) ∧
      IsLeast (range (err ε)) (err ε (u ε (1/2))) ∧
      0 < err ε (u ε (1/2))) ∧
    Tendsto (fun ε : ℝ => err ε (1/(8*ε)) / err ε (u ε (1/2))) (𝓝[>] 0) atTop :=
  ⟨fun _ he => ⟨height he, least he, sqrt_pos.2 (positive he _)⟩, diverges⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Ratio

