import Arche.Lessons.ExplicitFormula.RiemannHypothesis

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Shift
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Symmetry Zeros
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000

open intervalIntegral
open Arche.Lessons.ExplicitFormula.Shared (rect rectZero)
variable {x a b T C ε : ℝ} {F : ℂ → ℂ}

lemma logInt (ht : 0 < T) :
    ∫ t in (-T)..T, 1 / (1 + |t|) = 2 * Real.log (1 + T) := by
  let g (t : ℝ) := 1 / (1 + |t|)
  have cg : Continuous g := by unfold g; fun_prop (disch := intros; positivity)
  have e : (∫ t in (0:ℝ)..T, g t) = Real.log (1+T) := by
    have d : ∀ t ∈ uIcc 0 T, HasDerivAt (fun u => Real.log (1 + u)) (g t) t := by
      intro t ht'
      rw [uIcc_of_le ht.le] at ht'
      have h := ht'.1
      simpa [g,abs_of_nonneg h] using (((hasDerivAt_id' t).const_add 1).log
        (by change 1 + t ≠ 0; positivity))
    simpa using integral_eq_sub_of_hasDerivAt d (cg.intervalIntegrable 0 T)
  have h := integral_comp_neg (a := 0) (b := T) g
  simp only [neg_zero,show (fun t => g (-t)) = g by ext; simp [g]] at h
  change (∫ t in (-T)..T, g t) = _
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable (-T) 0)
    (cg.intervalIntegrable 0 T),← h,e,two_mul]

def kernel (F : ℂ → ℂ) (x : ℝ) (s : ℂ) := F s * Perron.f x s

def Growth (F : ℂ → ℂ) (a C ε : ℝ) :=
  ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ C * (1+|s.im|)^ε

lemma vertical (hx : 0 < x) (ht : 0 < T) (ha : 1/2 ≤ a) (ha' : a ≤ 2) (hc : 0 < C)
    (he : 0 < ε) (bound : Growth F a C ε) :
    ‖∫ t in (-T)..T, kernel F x (a + t * I)‖ ≤
      C * (1+T)^ε * x^a * 3 * (2 * Real.log (1+T)) := by
  rw [← logInt ht,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (.of_forall fun t ht' => ?_)
    (Continuous.intervalIntegrable (by fun_prop (disch := intros; positivity)) _ _)
  let s : ℂ := a + t * I
  have re : s.re = a := by simp [s]
  have im : s.im = t := by simp [s]
  have h : ‖F s‖ ≤ C * (1+T)^ε := by
    refine (bound s re.ge (re.trans_le ha')).trans ?_
    rw [im]
    have at' : |t| ≤ T := abs_le.mpr ⟨ht'.1.le,ht'.2⟩
    gcongr
  have r : a ≤ ‖s‖ := re ▸ re_le_norm s
  have i : |t| ≤ ‖s‖ := im ▸ abs_im_le_norm s
  have d : 1/‖s‖ ≤ 3*(1/(1+|t|)) := by
    rw [← mul_div_assoc]
    have hn : 0 < ‖s‖ := by linarith
    field_simp
    linarith
  change ‖F s * Perron.f x s‖ ≤ _
  rw [norm_mul,Perron.fNorm hx,re,div_eq_mul_one_div,← mul_assoc,mul_assoc _ 3]
  gcongr

lemma horizontal (hx : 1 ≤ x) (ht : 0 < T) (ha : 1/2 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hc : 0 < C) (bound : Growth F a C ε) {t : ℝ} (et : |t| = T) :
    ‖∫ u in a..b, kernel F x (u + t * I)‖ ≤ C * (1+T)^ε * (x^b / T) * 2 := by
  have h0 := zero_lt_one.trans_le hx
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (1+T)^ε * (x^b / T)) ?_).trans ?_
  swap
  · rw [abs_of_pos (sub_pos.mpr hab)]
    gcongr
    linarith
  intro u hu
  rw [uIoc_of_le hab.le] at hu
  let s : ℂ := u + t * I
  have re : s.re = u := by simp [s]
  have im : |s.im| = T := by simpa [s] using et
  have h := bound s (hu.1.le.trans re.ge) (re.trans_le (hu.2.trans hb))
  rw [im] at h
  have hn : T ≤ ‖s‖ := im ▸ abs_im_le_norm s
  change ‖F s * Perron.f x s‖ ≤ _
  rw [norm_mul,Perron.fNorm h0,re]
  have le := hu.2
  gcongr

def side (F : ℂ → ℂ) (x b T : ℝ) : ℂ :=
  1 / (2 * π * I) * (I * ∫ t in (-T)..T, kernel F x (b + t * I))

lemma shift (hx : 1 ≤ x) (ht : 0 < T) (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 2)
    (hc : 0 < C) (he : 0 < ε) (bound : Growth F a C ε)
    (diff : ∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ F s) :
    ‖side F x b T‖ ≤ 4 * (C * (1+T)^ε * (x^b / T)) +
      C * (1+T)^ε * x^a * 3 * (2 * Real.log (1+T)) := by
  have x0 := zero_lt_one.trans_le hx
  have r := rectZero (f := kernel F x) hab (show -T < T by linarith) (by
    intro z hz
    have hz' := ha.trans_le hz.1.1
    exact (diff z hz').mul (Perron.fDiff x0 (by rintro rfl; simp at hz'; norm_num at hz')))
  unfold rect at r
  let H (t : ℝ) := ∫ u in a..b, kernel F x (u + t * I)
  let V (u : ℝ) := ∫ t in (-T)..T, kernel F x (u + t * I)
  change H (-T) - H T + I * V b - I * V a = 0 at r
  have eq : I * V b = H T - H (-T) + I * V a := by linear_combination r
  have n : ‖(1 / (2 * π * I) : ℂ)‖ ≤ 1 := by
    have hn : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by simp [abs_of_pos Real.pi_pos]
    rw [hn,div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  change ‖1 / (2 * π * I) * (I * V b)‖ ≤ _
  rw [eq,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) n).trans ((Perron.three _ _ _).trans ?_)
  have h := horizontal hx ht ha.le hab hb hc bound (t := T) (abs_of_pos ht)
  have k := horizontal hx ht ha.le hab hb hc bound (t := -T) (by rw [abs_neg,abs_of_pos ht])
  have v := vertical x0 ht ha.le (hab.le.trans hb) hc he bound
  unfold H V
  linarith only [h,k,v]

open FormulaSum (ab abBounds abPow)

theorem estimate (hc : 0 < C) (he : 0 < ε) (he' : ε ≤ 1/4)
    (bound : Growth F (1/2+ε) C ε)
    (diff : ∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ F s) (hx : 3 ≤ x) :
    ‖side F x (ab x) (x+1)‖ ≤ (36*C + 54*C/ε) * x^(1/2+3*ε) := by
  have x1 : 1 ≤ x := by linarith
  have x2 : 2 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have ht : 0 < x+1 := by linarith
  have log : 1 ≤ Real.log x := (Real.le_log_iff_exp_le x0).mpr (by linarith [Real.exp_one_lt_d9])
  have hb : ab x ≤ 2 := by
    unfold ab
    linarith [one_div_le_one_div_of_le zero_lt_one log]
  have h := shift x1 ht (by linarith : 1/2 < 1/2+ε) (by linarith [(abBounds x2).1])
    hb hc he bound diff
  have r : (1+(x+1))^ε ≤ 3*x^ε := by
    calc
      _ ≤ (3*x)^ε := by gcongr; linarith
      _ = (3:ℝ)^ε*x^ε := Real.mul_rpow (by norm_num) x0.le
      _ ≤ _ := by
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have l := (Real.log_le_rpow_div (by positivity : 0 ≤ 1+(x+1)) he).trans
    (div_le_div_of_nonneg_right r he.le)
  have d : x^ab x/(x+1) ≤ 3 := by
    rw [abPow x2,div_le_iff₀ ht]
    nlinarith [Real.exp_one_lt_d9]
  have p := Real.rpow_le_rpow_of_exponent_le x1 (show ε ≤ 1/2+3*ε by linarith)
  have lp : 0 ≤ Real.log (1+(x+1)) := Real.log_nonneg (by linarith)
  refine h.trans ?_
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ 4 * (C * (3*x^ε) * 3) := by gcongr
      _ = 36*C*x^ε := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ C*(3*x^ε)*x^(1/2+ε)*3*(2*(3*x^ε/ε)) := by gcongr
      _ = _ := by
        rw [show 1/2+3*ε = ε + (1/2+ε) + ε by ring,
          Real.rpow_add x0 (ε + (1/2+ε)) ε,Real.rpow_add x0 ε (1/2+ε)]
        ring


end
end Arche.Lessons.Astra.NtExplicit1.Shift
