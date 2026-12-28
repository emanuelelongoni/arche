import Arche.Lessons.Astra.NtExplicit1.Squares
import Arche.Lessons.Astra.NtExplicit1.Waves

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.ZeroWave
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Zeros
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000
open scoped Classical ArithmeticFunction.vonMangoldt Chebyshev
open Nonreal
open FormulaSum (psi0)

open Squares hiding band
variable {x η : ℝ} {s ρ : ℂ}

def band (η : ℝ) : Set ℂ := {s | 0 < s.re ∧ |s.im| < η}

def main (x : ℝ) : ℂ := x - psi0 x - Real.log (2 * π) -
    ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ)

def corr (x : ℝ) (ρ s : ℂ) : ℂ :=
  if ρ ∈ strip then (ord ρ : ℂ) * (x : ℂ)^ρ / (ρ * (ρ-s)) else 0

def truncSum (x T : ℝ) (s : ℂ) : ℂ :=
  ∑ ρ ∈ box T, (ord ρ : ℂ) * ((x : ℂ) ^ (ρ-s) / (ρ-s))

def full (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ)^(-s) * (main x + s * ∑' ρ, corr x ρ s)

lemma far (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) (hρ : ρ ∈ strip) (hs : |s.im| < η) :
    |ρ.im| / 2 ≤ ‖ρ-s‖ := by
  have t := abs_sub_abs_le_abs_sub ρ.im s.im
  have u := abs_im_le_norm (ρ-s)
  rw [sub_im] at u
  linarith [hg ρ hρ]

lemma nz (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) (hρ : ρ ∈ strip) (hs : |s.im| < η) :
    ρ-s ≠ 0 := norm_pos_iff.mp ((half_pos (abs_pos.mpr (nonreal hρ))).trans_le (far hg hρ hs))

lemma major (hx : 2 ≤ x) (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) (hs : |s.im| < η) (ρ : ℂ) :
    ‖corr x ρ s‖ ≤ (2*x) * wt ρ := by
  by_cases h : ρ ∈ strip
  · have g := abs_pos.mpr (nonreal h)
    have h0 : 0 < x := by linarith
    rw [corr, ite_eq_left h,wt,indicator_of_mem h,mass,norm_div,norm_mul,norm_mul,
      norm_natCast,norm_cpow_eq_rpow_re_of_pos h0]
    calc
      _ ≤ (ord ρ : ℝ)*x/(|ρ.im| * (|ρ.im|/2)) := by
        have h1 := abs_im_le_norm ρ
        have h2 := far hg h hs
        have h3 := Real.rpow_le_self_of_one_le (by linarith : 1 ≤ x) h.2.2.le
        gcongr
      _ = _ := by ring
  · simp [corr,h,wt]

lemma separate (hx : 2 ≤ x) (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) (hs : |s.im| < η)
    (T : ℝ) :
    truncSum x T s = (x:ℂ)^(-s) * ((∑ ρ ∈ box T, (ord ρ : ℂ)*((x:ℂ)^ρ/ρ)) +
      s * ∑ ρ ∈ box T, corr x ρ s) := by
  symm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have h := (memBox.mp hρ).1
  have p := nz hg h hs
  have q : ρ ≠ 0 := fun e => nonreal h (by rw [e];simp)
  have x0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  rw [corr,ite_eq_left h,sub_eq_add_neg ρ s,cpow_add _ _ x0,← sub_eq_add_neg]
  field_simp
  ring

lemma limit (hx : 2 ≤ x) (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) (hs : |s.im| < η) :
    Tendsto (fun T => truncSum x T s) atTop (𝓝 (full x s)) := by
  let f := fun T ρ => if ρ ∈ box T then corr x ρ s else 0
  have t : Tendsto (fun T => ∑' ρ, f T ρ) atTop (𝓝 (∑' ρ, corr x ρ s)) := by
    refine tendsto_tsum_of_dominated_convergence (Squares.finite.mul_left (2*x)) (fun ρ => ?_) ?_
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |ρ.im|] with T ht
      by_cases h : ρ ∈ strip <;> simp [f,memBox,h,ht,corr]
    · refine Eventually.of_forall fun T ρ => ?_
      unfold f
      split
      · exact major hx hg hs ρ
      · rw [norm_zero]
        exact mul_nonneg (by linarith) (positive ρ)
  have th := ((Formula.formula.2 x hx).add (t.const_mul s)).const_mul ((x:ℂ)^(-s))
  refine th.congr fun T => ?_
  rw [tsum_eq_sum (s := box T) (fun ρ h => by simp [f,h]),separate hx hg hs]
  rw [Finset.sum_congr (s₁ := box T) (s₂ := box T) (f := f T) (g := fun ρ => corr x ρ s)
    rfl (fun ρ h => by simp [f,h])]

lemma band_open (η : ℝ) : IsOpen (band η) :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter (isOpen_lt continuous_im.abs (continuous_const (y := η)))

lemma analytic (hx : 2 ≤ x) (hg : ∀ ρ ∈ strip, 2 * η ≤ |ρ.im|) :
    AnalyticOnNhd ℂ (full x) (band η) := by
  have d : DifferentiableOn ℂ (fun s => ∑' ρ, corr x ρ s) (band η) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := corr x) (Squares.finite.mul_left (2*x))
    · intro ρ s hs
      apply DifferentiableAt.differentiableWithinAt
      change DifferentiableAt ℂ (fun z => corr x ρ z) s
      by_cases h : ρ ∈ strip
      · simp only [corr,h,ite_true]
        have hp : ρ * (ρ-s) ≠ 0 := mul_ne_zero
          (fun e => nonreal h (by rw [e];simp)) (nz hg h hs.2)
        fun_prop (disch := assumption)
      · simp only [corr,h,ite_false]; exact (differentiableAt_const _)
    · exact band_open η
    · exact fun ρ _ hs => major hx hg hs.2 ρ
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  apply DifferentiableOn.analyticOnNhd _ (band_open η)
  intro s hs
  have ds := d.differentiableAt ((band_open η).mem_nhds hs)
  unfold full
  apply DifferentiableAt.differentiableWithinAt
  have hc : DifferentiableAt ℂ (fun z : ℂ => (x:ℂ)^(-z)) s :=
    (differentiableAt_id.neg.const_cpow (Or.inl hn))
  exact (hc.mul ((differentiableAt_const (main x)).add (differentiableAt_id.mul ds)))

lemma majorant (hx : 2 ≤ x) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ᶠ T in atTop, ∀ y : ℝ, 0 < y → ‖truncSum x T y‖ ≤ B y := by
  obtain ⟨η,hη,hg⟩ := Squares.gap
  let D := 2*x * ∑' ρ, wt ρ
  let C := ‖main x‖+1
  have l := Real.log_pos (by linarith : 1 < x)
  have i : IntegrableOn (fun y : ℝ => y * Real.exp (-Real.log x * y)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
      (by norm_num : (0:ℝ)<1) l
  have j := integrableOn_exp_mul_Ioi (neg_neg_of_pos l) 0
  refine ⟨fun y => Real.exp (-Real.log x*y)*C + y*Real.exp (-Real.log x*y)*D,
    (j.mul_const C).add (i.mul_const D),?_⟩
  have e := (Formula.formula.2 x hx).norm.eventually (gt_mem_nhds (show ‖main x‖ < C by unfold C; linarith))
  filter_upwards [e] with T ht
  intro y hy
  have hs : |(y:ℂ).im| < η := by simpa
  have bd : ‖∑ ρ ∈ box T, corr x ρ y‖ ≤ D := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun ρ _ => major hx hg hs ρ)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Squares.finite.sum_le_tsum _ (fun ρ _ => positive ρ)) (by linarith)
  have xp : 0 < x := by linarith
  rw [separate hx hg hs,norm_mul,norm_cpow_eq_rpow_re_of_pos xp,neg_re,ofReal_re,
    Real.rpow_def_of_pos xp,mul_neg,← neg_mul]
  have h := norm_add_le (∑ ρ ∈ box T, (ord ρ : ℂ)*((x:ℂ)^ρ/ρ)) ((y:ℂ)*∑ ρ ∈ box T, corr x ρ y)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hy.le] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add (le_of_lt ht)
    (mul_le_mul_of_nonneg_left bd hy.le))) (Real.exp_pos _).le).trans_eq ?_
  ring

theorem integrate (hx : 2 ≤ x) :
    IntegrableOn (fun y : ℝ => full x y) (Ioi 0) ∧
    Tendsto (fun T => ∑ ρ ∈ box T, (ord ρ : ℂ)*Waves.ell x ρ) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), full x y)) := by
  obtain ⟨η,hη,hg⟩ := Squares.gap
  obtain ⟨B,hB,bd⟩ := majorant hx
  let f (T y : ℝ) := truncSum x T y
  have int (T : ℝ) : IntegrableOn (f T) (Ioi 0) :=
    integrable_finsetSum _ fun ρ hρ =>
      (Waves.integrable hx (nonreal (memBox.mp hρ).1)).const_mul _
  have lt (y : ℝ) : Tendsto (fun T => f T y) atTop (𝓝 (full x y)) :=
    limit hx hg (by simpa using hη)
  have ae : ∀ᶠ T in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ‖f T y‖ ≤ B y := by
    filter_upwards [bd] with T ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using ht y hy
  constructor
  · have meas : AEStronglyMeasurable (fun y : ℝ => full x y) (volume.restrict (Ioi 0)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (f := f) (fun T => (int T).aestronglyMeasurable)
        (Eventually.of_forall lt)
    refine hB.mono' meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact le_of_tendsto (lt y).norm (bd.mono fun _ h => h y hy)
  · have h := tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall (fun T => (int T).aestronglyMeasurable)) ae hB (Eventually.of_forall lt)
    refine h.congr fun T => ?_
    unfold f truncSum
    rw [integral_finsetSum]
    · simp only [Waves.ell, integral_const_mul]
    exact fun ρ hρ => (Waves.integrable hx (nonreal (memBox.mp hρ).1)).const_mul _


end
end Arche.Lessons.Astra.NtExplicit1.ZeroWave
