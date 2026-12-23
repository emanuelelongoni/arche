import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! The functions on the circle that vanish at one point. -/

namespace Arche.Lessons.Valuations.Circle
open MvPolynomial Real

/-- `R = ℝ[x, y] / (x² + y² - 1)`. -/
abbrev CircleRing : Type :=
  MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)}

/-- The class of the first variable. -/
noncomputable def x : CircleRing := Ideal.Quotient.mk _ (X 0)
/-- The class of the second variable. -/
noncomputable def y : CircleRing := Ideal.Quotient.mk _ (X 1)

lemma circle : x ^ 2 + y ^ 2 = 1 := by
  rw [← sub_eq_zero, x, y, ← map_pow, ← map_pow, ← map_add, ← map_one (Ideal.Quotient.mk _),
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- The ideal `P = (x - 1, y)`. -/
noncomputable def P : Ideal CircleRing := Ideal.span {x - 1, y}

/-- The function on the circle, at the angle `θ`. -/
noncomputable def ev (θ : ℝ) : CircleRing →+* ℝ :=
  Ideal.Quotient.lift _ (eval ![cos θ, sin θ]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp

@[simp] lemma ev_x (θ : ℝ) : ev θ x = cos θ := by simp [ev, x]
@[simp] lemma ev_y (θ : ℝ) : ev θ y = sin θ := by simp [ev, y]

lemma ev_mk (θ : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    ev θ (Ideal.Quotient.mk _ p) = eval ![cos θ, sin θ] p := rfl

lemma ev_diff (f : CircleRing) : Differentiable ℝ fun θ => ev θ f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  simp only [ev_mk]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine hp.mul ?_
    fin_cases i
    · exact differentiable_cos
    · exact differentiable_sin

lemma ev_periodic (θ : ℝ) (f : CircleRing) : ev (θ + 2 * π) f = ev θ f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  simp only [ev_mk, cos_add_two_pi, sin_add_two_pi]

/-- Step 1. `P² = (x - 1) (x - 1, y, x + 1)`, and the second ideal contains `2`. -/
lemma square : P ^ 2 = Ideal.span {x - 1} := by
  have gen : P ^ 2 = Ideal.span {x - 1} * Ideal.span {x - 1, y, x + 1} := by
    have hy : y * y = (x - 1) * -(x + 1) := by linear_combination circle
    rw [sq P, P, Ideal.span_pair_mul_span_pair, Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span ⟨_, rfl, _, by simp, rfl⟩
      · exact Ideal.subset_span ⟨_, rfl, y, by simp, rfl⟩
      · exact Ideal.subset_span ⟨_, rfl, y, by simp, mul_comm _ _⟩
      · rw [hy, show (x - 1) * -(x + 1) = -((x - 1) * (x + 1)) by ring]
        exact neg_mem (Ideal.subset_span ⟨_, rfl, x + 1, by simp, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨_, rfl, z, (rfl | rfl | rfl), rfl⟩
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : (x - 1) * (x + 1) = -(y * y) := by rw [hy]; ring
        change (x - 1) * (x + 1) ∈ _
        rw [this]
        exact neg_mem (Ideal.subset_span (by simp))
  have top : Ideal.span {x - 1, y, x + 1} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have two : (x + 1) - (x - 1) ∈ Ideal.span {x - 1, y, x + 1} :=
      sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have half : (algebraMap ℝ CircleRing (1 / 2)) * ((x + 1) - (x - 1)) = 1 := by
      have : (x + 1) - (x - 1) = algebraMap ℝ CircleRing 2 := by rw [map_ofNat]; ring
      rw [this, ← map_mul]; norm_num
    have := Ideal.mul_mem_left _ (algebraMap ℝ CircleRing (1 / 2)) two
    rwa [half] at this
  rw [gen, top, Ideal.mul_top]

/-- Step 2. A function with positive derivative at its zero `0` and period `2π` has a second zero:
it is positive soon after `0` and negative shortly before `2π`. -/
lemma second_zero (F : ℝ → ℝ) (hF : Differentiable ℝ F) (per : ∀ θ, F (θ + 2 * π) = F θ)
    (h0 : F 0 = 0) (h1 : 0 < deriv F 0) : ∃ θ, 0 < θ ∧ θ < 2 * π ∧ F θ = 0 := by
  have ev1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hF 0).hasDerivAt).eventually
    (lt_mem_nhds h1)
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at ev1
  obtain ⟨ε, hε, H'⟩ := Metric.mem_nhdsWithin_iff.mp ev1
  have H {y : ℝ} (h : dist y 0 < ε) (hy : y ≠ 0) : 0 < y⁻¹ * F y := H' ⟨h, hy⟩
  set δ := min (ε / 2) 1 with hδ
  have d0 : 0 < δ := lt_min (by linarith) one_pos
  have dε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have d1 : δ ≤ 1 := min_le_right _ _
  have pos : 0 < F δ := by
    have := H (y := δ) (by simpa [abs_of_pos d0] using dε) d0.ne'
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr d0)).mp this
  have neg : F (2 * π - δ) < 0 := by
    have := H (y := -δ) (by simpa [abs_of_pos d0] using dε) (neg_ne_zero.mpr d0.ne')
    rw [show 2 * π - δ = -δ + 2 * π by ring, per]
    rw [inv_neg, neg_mul, neg_pos] at this
    exact lt_of_not_ge fun h => (mul_nonneg (inv_pos.mpr d0).le h).not_gt this
  have pi := two_le_pi
  obtain ⟨θ, ⟨l, u⟩, h⟩ := intermediate_value_Icc' (by linarith : δ ≤ 2 * π - δ)
    hF.continuous.continuousOn ⟨neg.le, pos.le⟩
  exact ⟨θ, d0.trans_le l, by linarith, h⟩

/-- Step 2. `P` is not generated by one element. -/
lemma not_principal (f : CircleRing) : P ≠ Ideal.span {f} := by
  intro hP
  have mem {z} (hz : z ∈ P) : ∃ g, z = g * f := by
    rw [hP] at hz
    obtain ⟨g, e⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨g, e.symm⟩
  obtain ⟨g, hg⟩ := mem (z := y) (Ideal.subset_span (by simp))
  obtain ⟨h, hh⟩ := mem (z := x - 1) (Ideal.subset_span (by simp))
  -- `f` vanishes at `θ = 0`, as `f ∈ P`.
  have f0 : ev 0 f = 0 := by
    have le : P ≤ RingHom.ker (ev 0) := by
      rw [P, Ideal.span_le]
      rintro z (rfl | rfl) <;> simp [RingHom.mem_ker]
    exact le (hP ▸ Ideal.mem_span_singleton_self f)
  -- The derivative of `y = g f` at `θ = 0`.
  have d : ev 0 g * deriv (fun θ => ev θ f) 0 = 1 := by
    have e : sin = fun θ => ev θ g * ev θ f := by
      funext θ; rw [← map_mul, ← hg, ev_y]
    have h1 := ((ev_diff g 0).hasDerivAt.mul (ev_diff f 0).hasDerivAt).unique
      (show HasDerivAt (fun θ => ev θ g * ev θ f) 1 0 by
        rw [← e]; simpa using hasDerivAt_sin 0)
    rw [f0, mul_zero, zero_add] at h1
    exact h1
  have d0 : deriv (fun θ => ev θ f) 0 ≠ 0 := right_ne_zero_of_mul (d.trans_ne one_ne_zero)
  obtain ⟨θ, h0, h2, hθ⟩ : ∃ θ, 0 < θ ∧ θ < 2 * π ∧ ev θ f = 0 := by
    rcases d0.lt_or_gt with neg | pos
    · obtain ⟨θ, h0, h2, e⟩ := second_zero (fun θ => -ev θ f) (ev_diff f).neg
        (fun θ => by rw [ev_periodic]) (by simp [f0]) (by rw [deriv.fun_neg]; linarith)
      exact ⟨θ, h0, h2, neg_eq_zero.mp e⟩
    · exact second_zero _ (ev_diff f) (fun θ => ev_periodic θ f) f0 pos
  have cos1 : cos θ = 1 := by
    have := congrArg (ev θ) hh
    rw [map_mul, hθ, mul_zero, map_sub, map_one, ev_x] at this
    linarith
  exact h0.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) h2).mp cos1)

/-- `x.ring.valuations.circle.solution`: `P² = (x - 1)`, and `P` has no single generator. -/
theorem solution : P ^ 2 = Ideal.span {x - 1} ∧ ¬ ∃ f, P = Ideal.span {f} :=
  ⟨square, fun ⟨f, h⟩ => not_principal f h⟩

end Arche.Lessons.Valuations.Circle
