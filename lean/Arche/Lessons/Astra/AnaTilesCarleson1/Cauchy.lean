import Arche.Lessons.Astra.AnaTilesCarleson1.Ortho
import Arche.Lessons.Astra.AnaTilesCarleson1.Maximal

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Cauchy
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Decay
open Arche.Lessons.Astra.AnaTilesCarleson1.Norms
open Arche.Lessons.Astra.AnaTilesCarleson1.Bounds
open Arche.Lessons.Astra.AnaTilesCarleson1.Scale
open scoped Classical
open Arche.Lessons.Astra.AnaTilesCarleson1.Packets
open Arche.Lessons.Astra.AnaTilesCarleson1.ScaleEnergy Arche.Lessons.Astra.AnaTilesCarleson1.Lengths
open Arche.Lessons.Astra.AnaTilesCarleson1.Maximal


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem local_max (g : Wave) (I : D) :
    (∫ x in I.triple, H g x) ≤ Real.sqrt (3*I.len) * (K * Real.sqrt (∫ x, ‖g x‖^2)) := by
  let μ := volume.restrict I.triple
  have v : volume I.triple ≠ ∞ := measure_Ico_lt_top.ne
  have c : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) μ :=
    (memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet).mp
      (memLp_indicator_const _ measurableSet_Ico.nullMeasurableSet _ (Or.inr v))
  have p : MemLp (H g) (ENNReal.ofReal 2) μ := by
    norm_num;exact (Hmem g).restrict _
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall (Hnn g)) c p
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,μ,
    setIntegral_const,smul_eq_mul,mul_one,wide_vol] at cs
  have e : (∫ x in I.triple, (H g x)^2) ≤ ∫ x, (H g x)^2 :=
    setIntegral_le_integral (Hmem g).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
  exact cs.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt e).trans (strong g)) (Real.sqrt_nonneg _))

def Dmax (φ : Wave) := Real.sqrt 3 * K * Real.sqrt (energyC φ)
theorem Dnn (φ : Wave) : 0 ≤ Dmax φ :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) Knn) (Real.sqrt_nonneg _)

theorem maximal_tree (ok : Allowed φ) (p : Upper U t) (h : Size T a σ) (b : U ⊆ T) :
    (∫ x in t.I.triple, H (sumW φ a U) x) ≤ Dmax φ * σ * t.I.len := by
  have i := (Ortho.upper_energy ok p a).trans
    (mul_le_mul_of_nonneg_left (h.2 _ b _ p) (energy_nn _))
  refine (local_max _ t.I).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt i) Knn) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_mul (energy_nn _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.1,Dmax]
  have z := Real.sq_sqrt (pos t.I).le
  linear_combination Real.sqrt 3 * K * Real.sqrt (energyC φ) * σ * z
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Cauchy

