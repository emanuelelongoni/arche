import Mathlib

open Set Filter Metric Complex Real circleIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Residue

variable {c a : ℂ} {R : ℝ} {s : Finset ℂ}

def part (m : ℕ) (b : ℕ → ℂ) (a z : ℂ) :=
  ∑ k ∈ Finset.range (m+1), b k * (z-a) ^ (-(k : ℤ)-1)

lemma termDiff (b : ℂ) (n : ℤ) {z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (fun w => b * (w-a)^n) z :=
  (differentiableAt_const b).mul ((differentiableAt_id.sub_const a).zpow
    (.inl (sub_ne_zero.mpr h)))

lemma partDiff (m : ℕ) (b : ℕ → ℂ) {z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (part m b a) z :=
  DifferentiableAt.fun_sum fun _ _ => termDiff _ _ h

lemma away (ha : a ∈ ball c R) {z : ℂ} (hz : z ∈ sphere c R) : z ≠ a := by
  rintro rfl
  exact (mem_ball.mp ha).ne (mem_sphere.mp hz)

-- Fill each puncture by the value of its analytic remainder minus the other parts.
lemma remainder {f : ℂ → ℂ} {P H : ℂ → ℂ → ℂ}
    (hr : 0 ≤ R) (hs : ∀ a ∈ s, a ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ f z)
    (hp : ∀ a ∈ s, ∀ z, z ≠ a → DifferentiableAt ℂ (P a) z)
    (hh : ∀ a ∈ s, DifferentiableAt ℂ (H a) a ∧
      ∀ᶠ z in 𝓝[≠] a, f z = P a z + H a z) :
    (∮ z in C(c,R), f z - ∑ a ∈ s, P a z) = 0 := by
  classical
  let F := fun z => if z ∈ s then H z z - ∑ i ∈ s.erase z, P i z
    else f z - ∑ i ∈ s, P i z
  have off : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ F z := by
    intro z hz h
    apply ((hf z hz h).sub (DifferentiableAt.fun_sum (u := s)
        (A := P) fun i hi => hp i hi z (by rintro rfl; contradiction))).congr_of_eventuallyEq
    filter_upwards [s.finite_toSet.isClosed.isOpen_compl.mem_nhds h] with w hw
    exact ite_eq_right (show w ∉ s from hw)
  have hd : ∀ z ∈ closedBall c R, DifferentiableAt ℂ F z := by
    intro z hz
    by_cases h : z ∈ s
    · have punct : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ F w := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hs z h)),
          nhdsWithin_le_nhds ((s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
            (show z ∉ s.erase z by simp))] with w hn hw he
        exact off w (ball_subset_closedBall hw) fun h' => he (Finset.mem_erase.mpr ⟨hn,h'⟩)
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt punct ?_).differentiableAt
      have d : ContinuousAt (fun w => H z w - ∑ i ∈ s.erase z, P i w) z :=
        (hh z h).1.continuousAt.sub ((DifferentiableAt.fun_sum (𝕜 := ℂ) fun i hi =>
          hp i (Finset.mem_erase.mp hi).2 z (Finset.mem_erase.mp hi).1.symm).continuousAt)
      apply d.congr_of_eventuallyEq
      have e := eventually_nhdsWithin_iff.mp (hh z h).2
      filter_upwards [e, (s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (show z ∉ s.erase z by simp)] with w he hw
      by_cases hn : w = z
      · subst w
        simp [F, h]
      specialize he hn
      have hw' : w ∉ s := fun h' => hw (Finset.mem_erase.mpr ⟨hn,h'⟩)
      simp only [F, ite_eq_right hw', he, ← Finset.add_sum_erase s (fun i => P i w) h]
      ring
    · exact off z hz h
  rw [integral_congr (g := F) hr (by
    intro z hz
    exact (ite_eq_right (show z ∉ s from fun h => away (hs z h) hz rfl)).symm)]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ball_subset_closedBall hz.1))

lemma integratePart (ha : a ∈ ball c R) (m : ℕ) (b : ℕ → ℂ) :
    (∮ z in C(c,R), part m b a z) = 2 * π * I * b 0 := by
  have hr : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.mp ha)).le
  unfold part
  rw [integral_fun_sum (f := fun k z => b k * (z-a)^(-(k : ℤ)-1)) (by
    intro k _
    exact ContinuousOn.circleIntegrable hr fun z hz =>
      (termDiff _ _ (away ha hz)).continuousAt.continuousWithinAt)]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have one := (differentiableOn_const (c := (1 : ℂ))).circleIntegral_sub_inv_smul ha
    simp only [smul_eq_mul, mul_one] at one
    rw [integral_const_mul]
    simp [one]
    ring
  intro k _ hk
  let n : ℤ := -(k : ℤ)-1
  have hn : n ≠ -1 := by unfold n; omega
  rw [integral_const_mul]
  have zero : (∮ z in C(c,R), (z-a)^n) = 0 := by
    apply integral_eq_zero_of_hasDerivWithinAt' (f := fun z => (z-a)^(n+1) / (n+1 : ℂ))
    intro z hz
    rw [abs_of_nonneg hr] at hz
    have dn : (n+1 : ℂ) ≠ 0 := by
      exact_mod_cast (show n+1 ≠ 0 by omega)
    have d := ((hasDerivAt_zpow (n+1) (z-a) (.inl (sub_ne_zero.mpr (away ha hz)))).comp z
      ((hasDerivAt_id z).sub_const a)).div_const (n+1 : ℂ)
    simpa [Function.comp_def, mul_div_cancel_left₀ _ dn] using d.hasDerivWithinAt
  rw [zero, mul_zero]

/-- ana.complex.residue.proof. Index zero denotes the simple term. -/
theorem residue {f : ℂ → ℂ} (hr : 0 ≤ R) (hs : ∀ a ∈ s, a ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R, z ∉ s → DifferentiableAt ℂ f z)
    (m : ℂ → ℕ) (b : ℂ → ℕ → ℂ) (H : ℂ → ℂ → ℂ)
    (hh : ∀ a ∈ s, DifferentiableAt ℂ (H a) a ∧
      ∀ᶠ z in 𝓝[≠] a, f z = part (m a) (b a) a z + H a z) :
    (∮ z in C(c,R), f z) = 2 * π * I * ∑ a ∈ s, b a 0 := by
  let P := fun a => part (m a) (b a) a
  have rest := remainder (P := P) hr hs hf (fun _ _ _ h => partDiff _ _ h) hh
  have hi : ∀ a ∈ s, CircleIntegrable (P a) c R := fun a h =>
    ContinuousOn.circleIntegrable hr fun _ hz =>
      (partDiff _ _ (away (hs a h) hz)).continuousAt.continuousWithinAt
  have fi : CircleIntegrable f c R := ContinuousOn.circleIntegrable hr fun z hz =>
    (hf z (sphere_subset_closedBall hz) (fun h => away (hs z h) hz rfl)).continuousAt.continuousWithinAt
  have si := CircleIntegrable.sum s hi
  rw [show (∑ i ∈ s, P i) = fun z => ∑ i ∈ s, P i z by ext1; simp] at si
  rw [integral_sub fi si, sub_eq_zero, integral_fun_sum hi] at rest
  rw [rest, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a h => integratePart (hs a h) _ _


/-- ana.complex.eg-residue. Parametrise, separate the poles and integrate the simple part. -/
theorem cosineIntegral :
    (∫ t in (0 : ℝ)..2*π, 1 / (2 + Real.cos t)) = 2*π / Real.sqrt 3 := by
  let q := fun z : ℂ => 1 / (z^2 + 4*z + 1)
  have changeVar : Complex.ofReal (∫ t in (0 : ℝ)..2*π, 1 / (2 + Real.cos t)) =
      2 / I * ∮ z in C(0,1), q z := by
    rw [← intervalIntegral.integral_ofReal, circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap, smul_eq_mul, q, circleMap, ofReal_one, one_mul, zero_add,
      ofReal_div, ofReal_add, ofReal_ofNat, ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
    generalize h : Complex.exp (t * I) = z
    have hz : z ≠ 0 := h ▸ Complex.exp_ne_zero _
    rw [show 2 + (z + z⁻¹) / 2 = (z^2 + 4*z + 1)/(2*z) by field_simp; ring, div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring_nf
    simp [Complex.inv_I]
    ring_nf
    simp [Complex.I_sq]
  let r : ℂ := Real.sqrt 3
  let A := -2 + r
  let B := -2 - r
  have sq : r^2 = 3 := by unfold r; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have sr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have lr : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have ur : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have ha : A ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, show A = ((-2 + Real.sqrt 3 : ℝ) : ℂ) by simp [A,r],
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ B := by
    rintro z hz rfl
    rw [mem_closedBall, dist_zero_right, show B = ((-2 - Real.sqrt 3 : ℝ) : ℂ) by simp [B,r],
      Complex.norm_real, Real.norm_eq_abs, abs_le] at hz
    linarith [hz.1]
  have ab := sub_ne_zero.mpr (hb A (ball_subset_closedBall ha))
  have fac (z : ℂ) : z^2 + 4*z + 1 = (z-A)*(z-B) := by
    unfold A B
    linear_combination sq
  have poles := residue (f := q) (s := {A}) zero_le_one (by simpa) (by
    intro z hz hn
    simp only [Finset.mem_singleton] at hn
    simp only [q, fac]
    have := sub_ne_zero.mpr (hb z hz)
    have := mul_ne_zero (sub_ne_zero.mpr hn) this
    fun_prop (disch := assumption))
    (fun _ => 0) (fun _ _ => 1/(A-B)) (fun _ z => -(1/(A-B))/(z-B)) (by
      simp only [Finset.mem_singleton, forall_eq]
      refine ⟨by fun_prop (disch := assumption), ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds
        (show A ≠ B from sub_ne_zero.mp ab))] with z hn hz
      have za := sub_ne_zero.mpr (show z ≠ A from hn)
      have zb := sub_ne_zero.mpr (show z ≠ B from hz)
      simp [q, fac, part]
      field_simp
      ring)
  apply Complex.ofReal_injective
  rw [changeVar, poles]
  simp only [Finset.sum_singleton, ofReal_div, ofReal_mul, ofReal_ofNat,
    show A-B = 2*r by unfold A B; ring]
  change _ = 2 * (π : ℂ) / r
  have : r ≠ 0 := by intro h; simp [h] at sq
  field_simp

/-- ana.complex.eg-residue. The exact evaluation and the numerical checks, with
both decimal values interpreted as rounded to the nearest hundredth. -/
theorem cosineExample :
    (∫ t in (0 : ℝ)..2*π, 1 / (2 + Real.cos t)) = 2*π / Real.sqrt 3 ∧
    3.625 < 2*π / Real.sqrt 3 ∧ 2*π / Real.sqrt 3 < 3.635 ∧
    6.275 < 2*π ∧ 2*π < 6.285 ∧
    ∀ t : ℝ, 1/3 ≤ 1/(2 + Real.cos t) ∧ 1/(2 + Real.cos t) ≤ 1 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have pos : 0 < Real.sqrt 3 := by positivity
  have lb : 1.732 < Real.sqrt 3 := by nlinarith
  have ub : Real.sqrt 3 < 1.733 := by nlinarith
  refine ⟨cosineIntegral, (lt_div_iff₀ pos).mpr ?_, (div_lt_iff₀ pos).mpr ?_,
    by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4], ?_⟩
  · linarith [Real.pi_gt_d4]
  · linarith [Real.pi_lt_d4]
  intro t
  have h := Real.neg_one_le_cos t
  have d : 0 < 2 + Real.cos t := by linarith
  exact ⟨(le_div_iff₀ d).mpr (by linarith [Real.cos_le_one t]), (div_le_iff₀ d).mpr (by linarith)⟩
