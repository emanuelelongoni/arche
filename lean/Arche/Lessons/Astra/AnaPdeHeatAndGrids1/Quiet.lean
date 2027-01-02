import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet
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
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Late Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Off


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}
variable {x : E n} {R t₁ t₂ : ℝ} {f g : E n → ℝ}

def wt (h : E n → ℝ) (x : E n) := weight n (mean h x)

theorem wtC (h : ContDiff ℝ ∞ f) (x : E n) : Continuous (wt f x) :=
  (smWeight _ (sliceT (smMean h) x)).continuous

theorem combined (hn : 2 ≤ n) (e : ¬ Odd n) (hc : 0 < c) (hb : 0 < B) (cut : ‖x‖+R ≤ B)
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) (p : Supported R f) (d : Supported R g)
    (hr : B < c*t) :
    wave c f g x t = coeff c n * ((c*t)⁻¹)^(2 * N n + 1) *
      combo B c (N n) (wt f x) (wt g x) ((c*t)⁻¹) := by
  rw [wave,lateDt hn e hc hb cut u p hr, lateW hn e hc hb cut v d hr,
    scale_raw _ _ hb hr,scale_raw _ _ hb hr,combo,
    show 2*(N n+1)+1=(2*N n+1)+2 by omega,pow_add _ (2*N n+1) 2]
  unfold wt
  have hp := hb.trans hr
  generalize c*t = r at *
  have j : r * (r⁻¹)^2 = r⁻¹ := by field_simp
  linear_combination -coeff c n * (2*(N n:ℝ)+1) * ((r⁻¹)^(2*N n+1)) *
    profile B (N n+1) (weight n (mean f x)) ((r⁻¹)^2) * c * j

theorem lost (hn : 2 ≤ n) (e : ¬Odd n) (hc : 0 < c) (hb : 0 < B) (cut : ‖x‖+R ≤ B)
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) (p : Supported R f) (d : Supported R g)
    (ht : t₁ < t₂) (lo : B ≤ c*t₁) (silence : ∀ t ∈ Ioo t₁ t₂, wave c f g x t = 0) :
    (∀ j, moment B (wt f x) j = 0) ∧ (∀ j, moment B (wt g x) j = 0) := by
  obtain ⟨t,h₁,h₂⟩ := exists_between ht
  have lt := lo.trans_lt (mul_lt_mul_of_pos_left h₁ hc)
  let z := (c*t)⁻¹
  have pos : 0 < z := inv_pos.mpr (hb.trans lt)
  have hz : z ∈ ball (0:ℝ) (1/B) := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos pos,one_div]
    exact (inv_lt_inv₀ (hb.trans lt) hb).mpr lt
  apply Parity.cancel hb hc (N n) (wtC u x) (wtC v x) hz
  have fz : ContinuousAt (fun y : ℝ => y⁻¹/c) z := by fun_prop (disch := exact pos.ne')
  have pre : z⁻¹/c = t := by unfold z;rw [inv_inv,mul_div_cancel_left₀ _ hc.ne']
  filter_upwards [Ioi_mem_nhds pos, fz.eventually (Ioo_mem_nhds
    (show t₁ < z⁻¹/c by rwa [pre]) (show z⁻¹/c < t₂ by rwa [pre]))]
    with y (hy : 0 < y) (hy' : y⁻¹/c ∈ Ioo t₁ t₂)
  have w := silence _ hy'
  rw [combined hn e hc hb cut u v p d (lo.trans_lt (mul_lt_mul_of_pos_left hy'.1 hc)),
    mul_div_cancel₀ _ hc.ne',inv_inv] at w
  exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero (coeff_ne hc n) (pow_ne_zero _ hy.ne'))
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Quiet

