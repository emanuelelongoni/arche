import Mathlib
import Arche.Lessons.Mechanics.Oscillators

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.Harmonic

open Real Arche.Lessons.Mechanics.Oscillators

/-- Position and velocity of a classical solution on the whole time line. -/
def Motion (ω : ℝ) (x v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-(ω^2 * x t)) t

def shadow (R ω φ t : ℝ) := R * cos (ω*t - φ)
def speed (R ω φ t : ℝ) := -(ω*R) * sin (ω*t - φ)

lemma wheel (R ω φ : ℝ) :
    Motion ω (shadow R ω φ) (speed R ω φ) ∧ shadow R ω φ 0 = R * cos φ ∧
      speed R ω φ 0 = ω*R*sin φ := by
  refine ⟨fun t => ?_, by simp [shadow], by simp [speed]⟩
  have d := ((hasDerivAt_id' t).const_mul ω).sub_const φ
  constructor
  · exact (d.cos.const_mul R).congr_deriv (by unfold speed; ring)
  · exact (d.sin.const_mul (-(ω*R))).congr_deriv (by unfold shadow; ring)

theorem m1 :
    (∀ R ω φ : ℝ, 0 < ω →
      Motion ω (shadow R ω φ) (speed R ω φ) ∧ shadow R ω φ 0 = R * cos φ ∧
        speed R ω φ 0 = ω*R*sin φ) ∧
    (∃ x v, Motion 2 x v ∧ x 0 = 3 ∧ v 0 = 8) ∧
    (∀ x v, Motion 2 x v → x 0 = 3 → v 0 = 8 →
      IsGreatest (Set.range fun t => |x t|) 5 ∧ 5 ∈ Set.range x ∧ -5 ∈ Set.range x) := by
  refine ⟨fun R ω φ _ => wheel R ω φ, ?_, ?_⟩
  · let φ := arctan (4/3)
    have h : √(1+(4/3 : ℝ)^2) = 5/3 := by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    obtain ⟨m,e,f⟩ := wheel 5 2 φ
    refine ⟨_,_,m,?_,?_⟩
    · rw [e,cos_arctan,h]; norm_num
    · rw [f,sin_arctan,h]; norm_num
  · intro x v m p u
    obtain ⟨A,φ,ha,h⟩ := harmonic (by norm_num : (0:ℝ) < 2)
      (fun t => (m t).1) (fun t => (m t).2)
    obtain ⟨e,f⟩ := h 0
    rw [p,mul_zero,zero_add] at e
    rw [u,mul_zero,zero_add] at f
    have hc : (A*cos φ)^2 = 9 := by rw [← e]; norm_num
    have hs : (A*sin φ)^2 = 16 := by rw [show A*sin φ = -4 by linarith]; norm_num
    have he : A^2 = 25 := by
      linear_combination hc + hs - A^2 * sin_sq_add_cos_sq φ
    have eq : A = 5 := by nlinarith
    subst A
    have hi : x (-φ/2) = 5 := by rw [(h _).1,show 2*(-φ/2)+φ = 0 by ring,cos_zero,mul_one]
    refine ⟨⟨⟨-φ/2, by norm_num [hi]⟩,?_⟩, ⟨_,hi⟩, ⟨(π-φ)/2,?_⟩⟩
    · rintro _ ⟨t,rfl⟩
      change |x t| ≤ 5
      rw [(h t).1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)]
      exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
    · rw [(h _).1,show 2*((π-φ)/2)+φ = π by ring,cos_pi]; ring

theorem m4 {ω : ℝ} (hω : 0 < ω) {x v : ℝ → ℝ} (m : Motion ω x v) :
    ∀ t, x (t + π/ω) = -x t := by
  obtain ⟨A,φ,_,h⟩ := harmonic hω (fun t => (m t).1) (fun t => (m t).2)
  intro t
  rw [(h _).1,(h t).1, mul_add, mul_div_cancel₀ _ hω.ne',
    add_right_comm,cos_add_pi,mul_neg]

def period (g d : ℝ) := 2 * π * √(d/g)

lemma period_bounds (d : ℝ) (hd : 0 < d) :
    4 * (3.1415:ℝ)^2 * (d/9.8) < (period 9.8 d)^2 ∧
      (period 9.8 d)^2 < 4 * (3.1416:ℝ)^2 * (d/9.8) := by
  rw [period,mul_pow,Real.sq_sqrt (by positivity),mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  constructor <;> gcongr
  · exact pi_gt_d4
  · exact pi_lt_d4

lemma least {ω : ℝ} (hω : 0 < ω) {x v : ℝ → ℝ} (m : Motion ω x v) (hx : x ≠ 0)
    {T : ℝ} (ht : 0 < T) (hp : Function.Periodic x T) : 2*π/ω ≤ T := by
  obtain ⟨A,φ,_,h⟩ := harmonic hω (fun t => (m t).1) (fun t => (m t).2)
  have ha : A ≠ 0 := by
    rintro rfl
    exact hx (funext fun t => by rw [(h t).1,zero_mul]; rfl)
  have e := hp (-φ / ω)
  rw [(h _).1,(h _).1,mul_add,mul_div_cancel₀ _ hω.ne',
    neg_add_cancel,cos_zero,mul_one,add_right_comm,neg_add_cancel,zero_add] at e
  have hc : cos (ω*T) = 1 := mul_left_cancel₀ ha (e.trans (mul_one A).symm)
  by_contra! hlt
  rw [lt_div_iff₀ hω,mul_comm] at hlt
  have pos := mul_pos hω ht
  exact pos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hlt).mp hc)

theorem m5 :
    (∀ g d : ℝ, 0 < g → 0 < d →
      (∀ y : ℝ, g - g*(d+y)/d = -(g/d)*y) ∧
      ∀ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (g - g*(d+x t)/d) t) →
        Motion (√(g/d)) x v ∧ Function.Periodic x (period g d) ∧
          (x ≠ 0 → IsLeast {T | 0 < T ∧ Function.Periodic x T} (period g d))) ∧
    period 9.8 0.25 ∈ Set.Ioo 1.00 1.01 ∧ period 9.8 0.2 ∈ Set.Ioo 0.89 0.90 := by
  refine ⟨?_,?_,?_⟩
  · intro g d hg hd
    have e (y : ℝ) : g - g*(d+y)/d = -(g/d)*y := by field_simp; ring
    refine ⟨e,?_⟩
    intro x v h
    have hw : 0 < √(g/d) := by positivity
    have m : Motion (√(g/d)) x v := by
      intro t
      rw [Real.sq_sqrt (by positivity),← neg_mul,← e]
      exact h t
    have hp : period g d = 2*π/√(g/d) := by
      rw [period,← inv_div,Real.sqrt_inv,← div_eq_mul_inv]
    have anti : Function.Antiperiodic x (π/√(g/d)) := m4 hw m
    have per : Function.Periodic x (period g d) := by
      rw [hp,mul_div_assoc]
      exact anti.periodic_two_mul
    refine ⟨m,per,fun hx => ⟨⟨by unfold period; positivity,per⟩,?_⟩⟩
    intro T ht
    rw [hp]
    exact least hw m hx ht.1 ht.2
  · obtain ⟨h₁,h₂⟩ := period_bounds 0.25 (by norm_num)
    have h : 0 < period 9.8 0.25 := by unfold period; positivity
    constructor <;> nlinarith
  · obtain ⟨h₁,h₂⟩ := period_bounds 0.2 (by norm_num)
    have h : 0 < period 9.8 0.2 := by unfold period; positivity
    constructor <;> nlinarith

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.Harmonic
