import Arche.Lessons.FourierPointwise.FejerPolynomials
import Arche.Lessons.FourierSeries.Divergence
open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.FejerPolynomials
open scoped Real Topology
open MeasureTheory Filter Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.KernelNorm
open Arche.Lessons.FourierSeries

def mass (n : ℕ) := ∫ t in (-(1/2):ℝ)..(1/2), |D n t|

lemma same (n : ℕ) : mass n = Divergence.mass n := by
  unfold mass Divergence.mass
  rw [neg_div]
  apply intervalIntegral.integral_congr
  intro t _
  change |D n t| = |Divergence.D n t|
  rw [D, Divergence.coeD,Finset.mul_sum]
  apply congrArg (fun x : ℝ => |1+x|)
  exact Finset.sum_congr rfl fun k _ => by ring_nf

lemma atZero {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1) (n : ℕ) :
    S f n 0 = ∫ t in (-(1/2):ℝ)..(1/2), f (-t) * D n t := by
  have e := (per_cont hp hc).conv (Finset.Icc (-(n:ℤ)) n) (fun _ => 1) 0
  simpa only [S,one_mul, ← D_waves,zero_sub] using e

def sizes (n : ℕ) : Set ℝ := {v | ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
    (∀ x, ‖f x‖ ≤ 1) ∧ v = ‖S f n 0‖}

theorem sharp (n : ℕ) :
    IsLUB (sizes n) (mass n) ∧ 4/π^2 * H n ≤ mass n := by
  refine ⟨⟨?_,?_⟩,by rw [same]; exact Divergence.lower n⟩
  · rintro v ⟨f,hc,hp,hb,rfl⟩
    rw [atZero hc hp]
    unfold mass
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
    intro t _
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  · intro b hb
    rw [same]
    by_contra! h
    obtain ⟨g,hg,test⟩ := Divergence.test n (half_pos (sub_pos.mpr h))
    let f : ℝ → ℂ := fun t => g (t : Divergence.A)
    have hc : Continuous f := by unfold f; fun_prop
    have hp : Function.Periodic f 1 := fun t => by simp [f]
    have eq : S f n 0 = Divergence.S g n := by
      simp only [S, wave_at,mul_one,pair,Divergence.S]
      simp only [← bridge (fun x : Divergence.A => (g x : ℂ)), f]
      simp [add_comm]
    have mem : ‖S f n 0‖ ∈ sizes n := by
      refine ⟨f,hc,hp,fun x => ?_,rfl⟩
      rw [show f x = (g (x : Divergence.A) : ℂ) from rfl, Complex.norm_real]
      exact (g.norm_le zero_le_one).mp hg _
    have e := hb mem
    rw [eq,Divergence.representation,Complex.norm_real,Real.norm_eq_abs] at e
    linarith [le_abs_self (Divergence.L n g)]

lemma nearBound (n : ℕ) (t : ℝ) : |D n t| ≤ 2*n + 1 := by
  rw [D]
  have e : |∑ k ∈ Finset.range n, Real.cos (2*π*(k+1)*t)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
      Real.abs_cos_le_one (2*π*(k+1)*t)))
  rw [abs_le] at e ⊢
  constructor <;> linarith

lemma farBound (n : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    |D n t| ≤ (1/2)*(1/t) := by
  rw [D_quot n ht ht', abs_div, abs_of_pos (sin_pos ht ht')]
  calc
    _ ≤ 1/(2*t) := by
      exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) (two_t_le ht.le ht')
    _ = _ := by ring

lemma upper (n : ℕ) (hn : 1 ≤ n) : mass n ≤ 3 + Real.log n := by
  let a : ℝ := 1 / (2*n+1)
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := by unfold a; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  let G (t : ℝ) := |D n t|
  have cg : Continuous G := by unfold G; fun_prop
  have ev : (fun t => G (-t)) = G := by ext t; rw [show G (-t) = _ from congrArg abs (D_even n t)]
  have e := integral_comp_neg (a := 0) (b := 1/2) G
  rw [ev, neg_zero] at e
  have lo : (∫ t in (0:ℝ)..a, G t) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on ha.le (cg.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => nearBound n t)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact (div_mul_cancel₀ (1:ℝ) (by positivity : 2*n+1 ≠ (0:ℝ))).le
  have hi : (∫ t in a..(1/2), G t) ≤ 1/2 * Real.log ((1/2)/a) := by
    have ci : ContinuousOn (fun t : ℝ => (1/2)*(1/t)) (Icc a (1/2)) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun t ht =>
        (ha.trans_le ht.1).ne')
    refine (intervalIntegral.integral_mono_on ha' (cg.intervalIntegrable _ _)
      (ci.intervalIntegrable_of_Icc ha') (fun t ht => farBound n (ha.trans_le ht.1) ht.2)).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos ha (by norm_num)]
  have lh : Real.log ((1/2)/a) ≤ 1 + Real.log n := by
    have le : (1/2)/a ≤ (3/2)*n := by
      rw [div_le_iff₀ ha]; unfold a; field_simp; linarith
    apply (Real.log_le_log (by positivity) le).trans
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
  change (∫ t in (-(1/2):ℝ)..(1/2), G t) ≤ _
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable _ 0) (cg.intervalIntegrable _ _),
    ← e, ← integral_add_adjacent_intervals (cg.intervalIntegrable _ a) (cg.intervalIntegrable _ _)]
  linarith

lemma errorBound (f : ℝ → ℂ) (hc : Continuous f) (hp : Function.Periodic f 1)
    {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ n : ℕ, ‖S f n 0‖ ≤ C + ε*mass n := by
  let g (t : ℝ) := f (-t) - f 0
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x := 0)) ε he
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    cg.continuousOn
  let M := |B| * ((1/2)*(1/δ))
  have mp : 0 ≤ M := by unfold M; positivity
  refine ⟨‖f 0‖+M,fun n => ?_⟩
  have bound (t : ℝ) (ht : t ∈ Icc (-(1/2:ℝ)) (1/2)) :
      ‖g t * (D n t : ℂ)‖ ≤ M + ε * |D n t| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rcases lt_or_ge |t| δ with sm | bg
    · have e := hδ (show dist t 0 < δ by simpa [Real.dist_eq] using sm)
      rw [show g 0 = 0 by simp [g],dist_zero_right] at e
      exact (mul_le_mul_of_nonneg_right e.le (abs_nonneg _)).trans (le_add_of_nonneg_left mp)
    · have t1 : |t| ≤ 1/2 := abs_le.mpr ht
      have dt : D n |t| = D n t := by rcases le_total 0 t with a|a
                                      · rw [abs_of_nonneg a]
                                      · rw [abs_of_nonpos a,D_even]
      have e := farBound n (hd.trans_le bg) t1
      rw [dt] at e
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul ((hB t ht).trans (le_abs_self B))
        (e.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd bg) (by norm_num)))
        (abs_nonneg _) (abs_nonneg _)
  have eq : S f n 0 - f 0 = ∫ t in (-(1/2):ℝ)..(1/2), g t * D n t := by
    simp only [g,sub_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
      D_period,mul_one,atZero hc hp]
  have u : ‖S f n 0 - f 0‖ ≤ M + ε*mass n := by
    rw [eq]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      ((intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) bound).trans ?_)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul,mass]
    norm_num
  linarith [norm_le_norm_sub_add (S f n 0) (f 0)]

theorem slow :
    (∀ n : ℕ, 1 ≤ n → mass n ≤ 3 + Real.log n) ∧
    ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f 1 →
      Tendsto (fun n : ℕ => S f n 0 / (Real.log n : ℂ)) atTop (𝓝 0) := by
  refine ⟨upper,fun f hc hp => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨C,hC⟩ := errorBound f hc hp (half_pos he)
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lim.eventually (eventually_gt_atTop 0),
    lim.eventually (eventually_gt_atTop ((C+ε/2*3)/(ε/2)))] with n hn hn0 hn1
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn0,
    div_lt_iff₀ hn0]
  rw [div_lt_iff₀ (half_pos he)] at hn1
  nlinarith [hC n, upper n hn]

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.KernelNorm
