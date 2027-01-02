import Arche.Lessons.Astra.AnaTilesCarleson1.Packets
import Arche.Lessons.Astra.AnaTilesCarleson1.Scale
import Arche.Lessons.Astra.AnaTilesCarleson1.Bounds

namespace Arche.Lessons.Astra.AnaTilesCarleson1.ScaleEnergy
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


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def rate (a : Tile → ℂ) (s : Tile) := ‖a s‖^2 / s.I.len
def energyC (φ : Wave) := A φ ^ 2 * (4*B) * B

theorem energy_nn (φ : Wave) : 0 ≤ energyC φ := by
  have := Bnn;unfold energyC;positivity

theorem square_int (g : Wave) : Integrable (fun x => ‖g x‖^2) :=
  (g.memLp 2 (by simp)).norm.integrable_sq

theorem cs (φ : Wave) (a : Tile → ℂ) (T : Finset Tile) (x : ℝ) :
    ‖sumW φ a T x‖^2 ≤
      (∑ s ∈ T, A φ ^ 2 * (rate a s * bell s.I x)) * ∑ s ∈ T, bell s.I x := by
  let f (s : Tile) := ‖a s‖*(Real.sqrt s.I.len)⁻¹*A φ * Real.sqrt (bell s.I x)
  let g (s : Tile) := Real.sqrt (bell s.I x)
  have gs (s) : g s ^ 2 = bell s.I x := Real.sq_sqrt (bell_pos _ _).le
  have fs (s) : f s ^ 2 = A φ ^2 * (rate a s * bell s.I x) := by
    simp only [f,rate,mul_pow,inv_pow,Real.sq_sqrt (pos _).le,Real.sq_sqrt (bell_pos _ _).le]
    ring
  have u : ‖sumW φ a T x‖ ≤ ∑ s ∈ T, f s * g s := by
    rw [as_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [piece,norm_mul]
    refine (mul_le_mul_of_nonneg_left (normalized φ s x) (norm_nonneg _)).trans_eq ?_
    unfold f g
    rw [mul_assoc (‖a s‖ * _ * _),← sq,Real.sq_sqrt (bell_pos _ _).le];ring
  refine (pow_le_pow_left₀ (norm_nonneg _) u 2).trans ?_
  simpa only [fs,gs] using Finset.sum_mul_sq_le_sq_mul_sq T f g

theorem norm_sq_at (φ : Wave) (a : Tile → ℂ) (h : Tree T t)
    {l : ℝ} (p : ∀ s ∈ T, s.I.len = l) (x : ℝ) :
    ‖sumW φ a T x‖^2 ≤ ∑ s ∈ T, (A φ ^ 2 * (4*B) * rate a s) * bell s.I x := by
  have n : 0 ≤ ∑ s ∈ T, A φ ^ 2 * (rate a s * bell s.I x) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg (div_nonneg (sq_nonneg _) (pos _).le) (bell_pos _ _).le)
  refine (cs φ a T x).trans ((mul_le_mul_of_nonneg_left (one_scale h p x) n).trans_eq ?_)
  rw [Finset.sum_mul];exact Finset.sum_congr rfl fun _ _ => by ring

/-- Synthesis at a common scale, using packet decay and disjointness. -/
theorem scale_energy (φ : Wave) (a : Tile → ℂ) (h : Tree T t)
    {l : ℝ} (p : ∀ s ∈ T, s.I.len = l) :
    (∫ x, ‖sumW φ a T x‖^2) ≤ energyC φ * ∑ s ∈ T, ‖a s‖^2 := by
  have b (s) (_ : s ∈ T) := (bell_int s.I).const_mul (A φ ^ 2 * (4*B) * rate a s)
  refine (integral_mono (square_int _) (integrable_finsetSum _ b)
    (norm_sq_at φ a h p)).trans_eq ?_
  rw [integral_finsetSum T b,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul,integral_bell,energyC,rate]
  have z := pos s.I
  field_simp
end
end Arche.Lessons.Astra.AnaTilesCarleson1.ScaleEnergy

