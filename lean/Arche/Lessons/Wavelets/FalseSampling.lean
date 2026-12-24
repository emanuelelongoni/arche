import Mathlib

open MeasureTheory Set Filter
open scoped Real Topology

namespace Arche.Lessons.Wavelets.FalseSampling

noncomputable section
open Complex (I)

/-- The set `𝓑` of the claim. -/
def InB (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ M : ℝ, ∀ x y : ℝ, ‖f (x + y * I)‖ ≤ M * Real.exp (π * |y|)

/-- The claim to be refuted. For `f` in `𝓑` both suprema are finite. -/
def Claim : Prop :=
  ∃ C : ℝ, ∀ f, InB f → (⨆ x : ℝ, ‖f x‖) ≤ C * ⨆ n : ℤ, ‖f n‖

lemma InB.bdd {f : ℂ → ℂ} (h : InB f) : BddAbove (range fun x : ℝ => ‖f x‖) := by
  obtain ⟨M, hM⟩ := h.2
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using hM x 0

/-! ### A signal that the samples do not see -/

lemma sin_inB : InB fun z => Complex.sin (π * z) := by
  refine ⟨by fun_prop, 1, fun x y => ?_⟩
  have two : ‖Complex.sin (π * (x + y * I))‖ ≤ (Real.exp (π * |y|) + Real.exp (π * |y|)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : (-(π * (x + y * I)) * I : ℂ).re = π * y := by simp
      rw [this]; exact mul_le_mul_of_nonneg_left (le_abs_self y) Real.pi_pos.le
    · rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have : ((π * (x + y * I)) * I : ℂ).re = π * -y := by simp
      rw [this]; exact mul_le_mul_of_nonneg_left (neg_le_abs y) Real.pi_pos.le
  linarith

lemma sin_int (n : ℤ) : Complex.sin (π * (n : ℂ)) = 0 := by
  rw [mul_comm]; exact Complex.sin_int_mul_pi n

lemma sin_half : Complex.sin (π * ((1/2 : ℝ) : ℂ)) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, show π * (1/2) = π/2 by ring, Real.sin_pi_div_two,
    Complex.ofReal_one]

theorem refuted : ¬ Claim := by
  rintro ⟨C, h⟩
  have b := h _ sin_inB
  simp only [sin_int, norm_zero, ciSup_const, mul_zero] at b
  have l := le_ciSup sin_inB.bdd (1/2 : ℝ)
  simp only [sin_half, norm_one] at l
  linarith

/-! ### Square integrable signals -/

/-- The signal with the frequencies `g` in the band. -/
def signal (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ ξ in (-1/2 : ℝ)..1/2, g ξ * Complex.exp (2 * π * I * z * ξ)

/-- The transform of the band. -/
def s (z : ℂ) : ℂ := ∫ ξ in (-1/2 : ℝ)..1/2, Complex.exp (2 * π * I * z * ξ)

lemma s_zero : s 0 = 1 := by simp [s]; norm_num

lemma s_mul (z : ℂ) : s z * (π * z) = Complex.sin (π * z) := by
  by_cases h : z = 0
  · simp [h]
  have c : 2 * π * I * z ≠ 0 := by simp [h, Real.pi_ne_zero]
  rw [s, integral_exp_mul_complex c, Complex.sin]
  have p : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show 2 * π * I * z * ((1/2 : ℝ) : ℂ) = π * z * I by push_cast; ring,
    show 2 * π * I * z * ((-1/2 : ℝ) : ℂ) = -(π * z) * I by push_cast; ring]
  field_simp
  rw [Complex.I_sq]; ring

lemma s_int {n : ℤ} (h : n ≠ 0) : s n = 0 := by
  have := s_mul n
  rw [sin_int] at this
  refine (mul_eq_zero.mp this).resolve_right ?_
  simp [h, Real.pi_ne_zero]

lemma wave_norm (x y ξ : ℝ) :
    ‖Complex.exp (2 * π * I * (x + y * I) * ξ)‖ = Real.exp (-(2 * π * y * ξ)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show (2 * π * I * (x + y * I) * ξ : ℂ) = ((2 * π * y * ξ : ℝ) : ℂ) * (I * I) +
    ((2 * π * x * ξ : ℝ) : ℂ) * I by push_cast; ring, Complex.I_mul_I]
  simp

lemma s_bound (x y : ℝ) : ‖s (x + y * I)‖ ≤ Real.exp (π * |y|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1/2:ℝ)) (b := 1/2)
    (f := fun ξ : ℝ => Complex.exp (2 * π * I * (x + y * I) * ξ)) (C := Real.exp (π * |y|))
    (fun ξ hξ => by
      rw [uIoc_of_le (by norm_num)] at hξ
      rw [wave_norm]
      apply Real.exp_le_exp.mpr
      have a : |ξ| ≤ 1/2 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
      have b : -(y * ξ) ≤ |y| * (1/2) :=
        (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
      nlinarith [Real.pi_pos])
  rwa [show |(1/2:ℝ) - -1/2| = 1 by norm_num, mul_one] at h

lemma s_diff : Differentiable ℂ s := by
  intro z
  let F (w : ℂ) (ξ : ℝ) := Complex.exp (2 * π * I * w * ξ)
  let F' (w : ℂ) (ξ : ℝ) := Complex.exp (2 * π * I * w * ξ) * (2 * π * I * ξ)
  have cF (w : ℂ) : Continuous (F w) := by unfold F; fun_prop
  have cF' (w : ℂ) : Continuous (F' w) := by unfold F'; fun_prop
  have K := (isCompact_closedBall z 1).prod (isCompact_uIcc (a := (-1/2:ℝ)) (b := 1/2))
  obtain ⟨C, hC⟩ := K.exists_bound_of_continuousOn (f := fun p : ℂ × ℝ => F' p.1 p.2)
    (Continuous.continuousOn (by unfold F'; fun_prop))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ => C) (Metric.closedBall_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    ((cF z).intervalIntegrable _ _) (cF' z).aestronglyMeasurable
    (Eventually.of_forall fun ξ hξ w hw => hC (w, ξ) ⟨hw, uIoc_subset_uIcc hξ⟩)
    intervalIntegrable_const (Eventually.of_forall fun ξ _ w _ => ?_)).2.differentiableAt
  have d := (((hasDerivAt_id w).const_mul (2 * π * I : ℂ)).mul_const (ξ : ℂ)).cexp
  simpa [F, F'] using d

/-- The sign of `s(1/2-n)`. -/
def sgn (n : ℤ) : ℝ := Real.sign (s ((1/2 : ℝ) - n)).re

/-- The sum with the worst signs. -/
def f (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc (-N : ℤ) N, (sgn n : ℂ) * s (z - n)

lemma sgn_le (n : ℤ) : ‖(sgn n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, sgn]
  rcases Real.sign_apply_eq (s ((1/2 : ℝ) - n)).re with h | h | h <;> rw [h] <;> simp

lemma f_inB (N : ℕ) : InB (f N) := by
  refine ⟨?_, ((Finset.Icc (-N : ℤ) N).card : ℝ), fun x y => ?_⟩
  · unfold f
    exact Differentiable.fun_sum fun n _ =>
      (s_diff.comp (differentiable_id.sub_const (n:ℂ))).const_mul _
  · refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun n _ => ?_
    rw [norm_mul, show (x + y * I - n : ℂ) = ((x - n : ℝ) : ℂ) + y * I by push_cast; ring]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sgn_le n)).trans (s_bound _ _)

/-- `f_N` is a square integrable signal with frequencies in the band. -/
lemma f_signal (N : ℕ) : ∃ g : ℝ → ℂ, MemLp g 2 (volume.restrict (Icc (-1/2 : ℝ) (1/2))) ∧
    f N = signal g := by
  let g : ℝ → ℂ := fun ξ => ∑ n ∈ Finset.Icc (-N : ℤ) N, (sgn n : ℂ) * Complex.exp (-(2 * π * I * n * ξ))
  have cg : Continuous g := by unfold g; fun_prop
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
      cg.continuousOn
    refine MemLp.of_bound cg.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ h using hC ξ h
  · funext z
    simp only [f, signal, g, s, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum
      (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext ξ
    rw [mul_assoc (sgn n : ℂ), ← Complex.exp_add]
    congr 2; ring

/-- `|f_N(n)| ≤ 1` at the integers. -/
lemma f_int (N : ℕ) (k : ℤ) : ‖f N k‖ ≤ 1 := by
  have t (n : ℤ) : (sgn n : ℂ) * s (k - n) = if k = n then (sgn k : ℂ) else 0 := by
    by_cases h : k = n
    · subst h; simp [s_zero]
    · rw [ite_eq_right h, ← Int.cast_sub, s_int (sub_ne_zero.mpr h), mul_zero]
  simp only [f, t, Finset.sum_ite_eq]
  split
  · exact sgn_le k
  · simp

/-- The terms at `1/2`: here `|sin π(1/2-n)| = 1`. -/
lemma term_half (n : ℤ) :
    (sgn n : ℂ) * s (((1/2 : ℝ) : ℂ) - n) = ((1 / (π * |1/2 - (n:ℝ)|) : ℝ) : ℂ) := by
  have hn : (1/2 - (n:ℝ)) ≠ 0 := by
    intro h
    have : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega
  have p : π * (1/2 - (n:ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero hn
  let r : ℝ := Real.sin (π * (1/2 - n)) / (π * (1/2 - n))
  have hs : s (((1/2 : ℝ) : ℂ) - n) = (r : ℂ) := by
    have h := s_mul (((1/2 : ℝ) : ℂ) - n)
    have e : (π : ℂ) * (((1/2 : ℝ) : ℂ) - n) = ((π * (1/2 - n) : ℝ) : ℂ) := by push_cast; ring
    rw [e] at h
    rw [← Complex.ofReal_sin, ← eq_div_iff (Complex.ofReal_ne_zero.mpr p),
      ← Complex.ofReal_div] at h
    exact h
  have one : |Real.sin (π * (1/2 - n))| = 1 := by
    rw [show π * (1/2 - (n:ℝ)) = π/2 - n * π by ring, Real.sin_pi_div_two_sub]
    exact Real.abs_cos_int_mul_pi n
  have self : Real.sign r * r = |r| := by
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
  rw [sgn, hs, Complex.ofReal_re, ← Complex.ofReal_mul]
  congr 1
  rw [self, abs_div, one, abs_mul, abs_of_pos Real.pi_pos]

lemma f_half (N : ℕ) :
    f N ((1/2 : ℝ) : ℂ) = ((∑ n ∈ Finset.Icc (-N : ℤ) N, 1 / (π * |1/2 - (n:ℝ)|) : ℝ) : ℂ) := by
  simp only [f, term_half, Complex.ofReal_sum]

lemma harmonic_le (N : ℕ) : 1/π * ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ) ≤
    ∑ n ∈ Finset.Icc (-N : ℤ) N, 1 / (π * |1/2 - (n:ℝ)|) := by
  rw [Finset.mul_sum]
  have inj : Function.Injective (fun n : ℕ => (n : ℤ)) := Nat.cast_injective
  calc ∑ n ∈ Finset.Icc 1 N, 1/π * (1/(n:ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (π * |1/2 - (((n:ℕ):ℤ):ℝ)|) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [one_div_mul_one_div, Int.cast_natCast, abs_of_neg (by linarith)]
        apply one_div_le_one_div_of_le (mul_pos Real.pi_pos (by linarith))
        exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    _ = ∑ m ∈ (Finset.Icc 1 N).image (fun n : ℕ => (n:ℤ)), 1 / (π * |1/2 - (m:ℝ)|) :=
        (Finset.sum_image (f := fun m : ℤ => 1 / (π * |1/2 - (m:ℝ)|)) (s := Finset.Icc 1 N)
          (fun a _ b _ h => inj h)).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_Icc] at hn ⊢
        constructor <;> omega

/-- The values at `1/2` are not bounded. -/
lemma unbounded (C : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ C < 1/π * ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ) := by
  have t : Tendsto (fun N : ℕ => 1/π * ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    refine h.congr fun N => ?_
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]; simp
  exact ((eventually_ge_atTop 1).and (t.eventually_gt_atTop C)).exists

/-- ana.wavelets.false-sampling.witness. The sine wave refutes the claim; and the sums `f_N`
show that no constant works for the square integrable signals either. -/
theorem falseSampling :
    (InB (fun z => Complex.sin (π * z)) ∧ (∀ n : ℤ, Complex.sin (π * (n:ℂ)) = 0) ∧
      Complex.sin (π * ((1/2 : ℝ) : ℂ)) = 1) ∧ ¬ Claim ∧
    (∀ N : ℕ, 1 ≤ N → InB (f N) ∧
      (∃ g : ℝ → ℂ, MemLp g 2 (volume.restrict (Icc (-1/2 : ℝ) (1/2))) ∧ f N = signal g) ∧
      (∀ n : ℤ, ‖f N n‖ ≤ 1) ∧
      1/π * ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ) ≤ ‖f N ((1/2 : ℝ) : ℂ)‖) ∧
    ¬ ∃ C : ℝ, ∀ g : ℝ → ℂ, MemLp g 2 (volume.restrict (Icc (-1/2 : ℝ) (1/2))) →
      InB (signal g) → (⨆ x : ℝ, ‖signal g x‖) ≤ C * ⨆ n : ℤ, ‖signal g n‖ := by
  have big (N : ℕ) : 1/π * ∑ n ∈ Finset.Icc 1 N, 1/(n:ℝ) ≤ ‖f N ((1/2 : ℝ) : ℂ)‖ := by
    rw [f_half, Complex.norm_real]
    exact (harmonic_le N).trans (le_abs_self _)
  refine ⟨⟨sin_inB, sin_int, sin_half⟩, refuted,
    fun N _ => ⟨f_inB N, f_signal N, f_int N, big N⟩, ?_⟩
  rintro ⟨C, h⟩
  obtain ⟨N, _, hN⟩ := unbounded |C|
  obtain ⟨g, hg, e⟩ := f_signal N
  have b := h g hg (e ▸ f_inB N)
  rw [← e] at b
  have l := le_ciSup (f_inB N).bdd (1/2 : ℝ)
  have u : (⨆ n : ℤ, ‖f N n‖) ≤ 1 := ciSup_le (f_int N)
  have p : 0 ≤ ⨆ n : ℤ, ‖f N n‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have : C * (⨆ n : ℤ, ‖f N n‖) ≤ |C| := by
    calc _ ≤ |C| * (⨆ n : ℤ, ‖f N n‖) := mul_le_mul_of_nonneg_right (le_abs_self C) p
      _ ≤ |C| * 1 := by gcongr
      _ = _ := mul_one _
  linarith [big N]

end
end Arche.Lessons.Wavelets.FalseSampling
