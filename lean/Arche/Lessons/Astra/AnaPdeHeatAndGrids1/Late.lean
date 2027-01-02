import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

theorem truncate (e : ¬ Odd n) (hb : 0 < B) (p : ∀ s, B < s → m s = 0)
    (h : B < r) : G n m r = raw B 0 (weight n m) r := by
  let f (s : ℝ) := s^(n-1) * m s / Real.sqrt (r^2-s^2)
  have cut : (∫ s in Icc (0:ℝ) B, f s) = ∫ s in Icc (0:ℝ) r, f s := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc_right h.le)
    intro s hs
    have d : B < s := lt_of_not_ge (fun z => hs.2 ⟨hs.1.1,z⟩)
    simp [f,p s d]
  rw [G,ite_eq_right e,intervalIntegral.integral_of_le (hb.trans h).le,← integral_Icc_eq_integral_Ioc]
  refine cut.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  simp only [f,weight,kernel,q,Nat.cast_zero,zero_add,Real.sqrt_eq_rpow,
    Real.rpow_neg (inside h hs).le,div_eq_mul_inv]

theorem lowered (e : ¬Odd n) (hb : 0 < B) (p : ∀ s, B < s → m s = 0)
    (s : Sm m) (k : ℕ) (h : B < r) :
    lower^[k] (G n m) r = factor k * raw B k (weight n m) r := by
  induction k generalizing r with
  | zero =>
    simp [truncate e hb p h,factor,df,Nat.doubleFactorial]
  | succ k ih =>
    rw [iterate_succ_apply',Shared.lower,factor_step]
    have eq : lower^[k] (G n m) =ᶠ[𝓝 r] fun y => factor k * raw B k (weight n m) y :=
      Eventually.mono (Ioi_mem_nhds h) fun _ d => ih d
    rw [eq.deriv_eq,((rawD k h (smWeight n s)).const_mul (factor k)).deriv]
    have := hb.trans h
    field_simp

theorem scale_ker (k : ℕ) (hb : 0 < B) (h : B < r) (hs : s ∈ Icc 0 B) :
    kernel k r s = (r⁻¹)^(2*k+1) * (1 / (1 - s^2 * (r⁻¹)^2)^(q k)) := by
  have hr := hb.trans h
  have key : r^2-s^2 = r^2 * (1 - s^2 * (r⁻¹)^2) := by field_simp
  have pos : 0 < 1 - s^2 * (r⁻¹)^2 :=
    pos_of_mul_pos_right (key ▸ inside h hs) (sq_nonneg r)
  have ex : (r^2)^(q k) = r^(2*k+1) := by
    conv_lhs => lhs;rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hr.le,← Real.rpow_natCast r (2*k+1)]
    congr 1;unfold q;push_cast;ring
  rw [kernel,Real.rpow_neg (inside h hs).le,key, Real.mul_rpow (sq_nonneg _) pos.le,
    ex,mul_inv,inv_pow r (2*k+1),one_div]

theorem scale_raw (k : ℕ) (m : ℝ → ℝ) (hb : 0 < B) (h : B < r) :
    raw B k m r = (r⁻¹)^(2*k+1) * profile B k m ((r⁻¹)^2) := by
  rw [raw,profile,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hi
  dsimp only
  rw [scale_ker k hb h hi]
  ring

variable {h : E n → ℝ} {x : E n} {R : ℝ}

theorem lateW (hn : 2 ≤ n) (e : ¬ Odd n) (hc : 0 < c) (hb : 0 < B) (cut : ‖x‖+R ≤ B)
    (s : ContDiff ℝ ∞ h) (p : Supported R h) (hr : B < c*t) :
    W c h x t = coeff c n * raw B (N n) (weight n (mean h x)) (c*t) := by
  have ht := pos_of_mul_pos_right (hb.trans hr) hc.le
  rw [formulaW hn hc s x ht,formula,lowered e hb
    (fun u hu => Off.mean_off p x (cut.trans_lt hu)) (sliceT (smMean s) x) _ hr,coeff]
  ring

theorem lateDt (hn : 2 ≤ n) (e : ¬ Odd n) (hc : 0 < c) (hb : 0 < B) (cut : ‖x‖+R ≤ B)
    (s : ContDiff ℝ ∞ h) (p : Supported R h) (hr : B < c*t) :
    dt (W c h) x t = coeff c n * (-(2*(N n:ℝ)+1) * (c*t) *
      raw B (N n+1) (weight n (mean h x)) (c*t)) * c := by
  have ev : W c h x =ᶠ[𝓝 t] fun u =>
      coeff c n * raw B (N n) (weight n (mean h x)) (c*u) := by
    filter_upwards [(show Continuous (fun t => c*t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds hr)] with y hy
    exact lateW hn e hc hb cut s p hy
  have d := (((rawD (N n) hr (smWeight n (sliceT (smMean s) x))).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul (coeff c n)).deriv
  rw [dt,ev.deriv_eq]
  rw [mul_one,← mul_assoc] at d
  exact d
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late

