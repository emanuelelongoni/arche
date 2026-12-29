import Arche.Lessons.Astra.AnaWavesCurves1.Parseval
import Arche.Developments.Treatises.Waves

namespace Arche.Lessons.Astra.AnaWavesCurves1.Absolute
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared
open Arche.Developments.Treatises
variable {f : ℝ → ℂ}

def series (b : ℕ → ℂ) (x : ℝ) := ∑' n : ℕ, b n * sine (n+1) x

lemma bound (n : ℕ) (x : ℝ) : ‖sine n x‖ ≤ 1 := by
  rw [sine,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

lemma term (b : ℕ → ℂ) (n : ℕ) (x : ℝ) : ‖b n * sine (n+1) x‖ ≤ ‖b n‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bound _ _)

lemma integral (n m : ℕ) :
    (∫ x in (0:ℝ)..1, sine (n+1) x * sine (m+1) x) =
      if n = m then (1:ℂ)/2 else 0 := by
  simp only [sine,← Complex.ofReal_mul,intervalIntegral.integral_ofReal,
    Waves.right_angles (Nat.succ_pos n) (Nat.succ_pos m)]
  simp only [Nat.succ.injEq]
  split <;> norm_num

/-- Multiply by a fixed sine and integrate term by term, with the
summable constant bound on the absolute values of the coefficients. -/
lemma coeff_series {b : ℕ → ℂ} (h : Summable (fun n => ‖b n‖)) (m : ℕ) :
    c (series b) (m+1) = b m := by
  have t := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 1) (μ := volume)
    (F := fun n x => b n * sine (n+1) x * sine (m+1) x)
    (f := fun x => series b x * sine (m+1) x) (fun n _ => ‖b n‖)
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bound _ _)).trans (term b n x))
    (Eventually.of_forall fun _ _ => h) intervalIntegrable_const
    (Eventually.of_forall fun x _ =>
      (Summable.of_norm_bounded h fun n => term b n x).hasSum.mul_right _)
  have e (n : ℕ) : (∫ x in (0:ℝ)..1, b n * sine (n+1) x * sine (m+1) x) =
      if n = m then b m / 2 else 0 := by
    simp only [mul_assoc (b n),intervalIntegral.integral_const_mul,integral]
    by_cases e : n = m
    · simp [e,div_eq_mul_inv]
    simp [e]
  simp only [e] at t
  rw [c,t.unique (hasSum_ite_eq m (b m / 2))]
  ring

lemma unique {h : ℝ → ℂ} (cf : ContinuousOn f (Icc 0 1)) (ch : ContinuousOn h (Icc 0 1))
    (eq : ∀ n : ℕ, c f (n+1) = c h (n+1)) : EqOn f h (Icc 0 1) := by
  have cd := cf.sub ch
  have p := Parseval.squares (cont_shape cd)
  have z (n : ℕ) : c (f-h) (n+1) = 0 := by
    simp only [c,Pi.sub_apply,sub_mul]
    rw [intervalIntegral.integral_sub
      ((cont_shape cf).int.mul_continuousOn (by fun_prop))
      ((cont_shape ch).int.mul_continuousOn (by fun_prop)),mul_sub]
    exact sub_eq_zero.mpr (eq n)
  simp only [z,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at p
  have e := p.unique hasSum_zero
  intro x hx
  by_contra ht
  have nz : (f-h) x ≠ 0 := sub_ne_zero.mpr ht
  have u : 0 < ∫ y in (0:ℝ)..1, ‖(f-h) y‖^2 :=
    intervalIntegral.integral_pos zero_lt_one (cd.norm.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x,hx,pow_pos (norm_pos_iff.mpr nz) _⟩
  linarith

/-- Step 3. Uniform convergence forces both endpoints to vanish. -/
theorem recover (cf : ContinuousOn f (Icc 0 1)) (h : Summable (fun n : ℕ => ‖c f (n+1)‖)) :
    TendstoUniformlyOn (s f) f atTop (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 := by
  let b (n : ℕ) := c f (n+1)
  have ch : Continuous (series b) := continuous_tsum (fun _ => by fun_prop) h (term b)
  have eq : EqOn f (series b) (Icc 0 1) := unique cf ch.continuousOn
    (fun n => (coeff_series h n).symm)
  have t : TendstoUniformly (s f) (series b) atTop := tendstoUniformly_tsum_nat h (term b)
  refine ⟨t.tendstoUniformlyOn.congr_right eq.symm,?_,?_⟩
  · rw [eq (by norm_num : (0:ℝ) ∈ Icc 0 1)]; simp [series]
  rw [eq (by norm_num : (1:ℝ) ∈ Icc 0 1)]; simp [series]
end
end Arche.Lessons.Astra.AnaWavesCurves1.Absolute

