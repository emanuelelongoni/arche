import Arche.Lessons.Astra.AnaTilesCarleson1.Basic
import Arche.Lessons.Astra.AnaTilesCarleson1.Distance
import Arche.Lessons.Astra.AnaTilesCarleson1.Lengths

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Short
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Distance Arche.Lessons.Astra.AnaTilesCarleson1.Scale Arche.Lessons.Astra.AnaTilesCarleson1.Lengths Arche.Lessons.Astra.AnaTilesCarleson1.Basic


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem scale_sum (h : Tree T t) (short : ∀ s ∈ T, s.I.len ≤ 2*J.len) (y : ℝ) :
    ∑ s ∈ T, s.I.len * bell s.I y ≤ 4 * B * (4 * J.len) := by
  rw [over_lengths]
  have z := Bnn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (short_lengths short) (show 0 ≤ 4*B by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hl
  let V := T.filter fun u => u.I.len = s.I.len
  have common : ∀ u ∈ V, u.I.len = s.I.len := fun _ p => (Finset.mem_filter.mp p).2
  have tree : Tree V t := fun u p => h u (Finset.mem_filter.mp p).1
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_scale tree common y) (pos s.I).le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun u p => by rw [common u p]

def shortC (φ : Wave) := A φ * 256 * B
theorem short_nn (φ : Wave) : 0 ≤ shortC φ := by
  have := Ann φ;have := Bnn;unfold shortC;positivity

theorem short_inner (φ : Wave) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (tr : Tree T t) (g : Good T J)
    (sub : U ⊆ T) (small : ∀ s ∈ U, s.I.len ≤ 2*J.len) (hy : y ∈ J.box) :
    (∫ x in J.box, ‖sel (packet φ) a E ξ U x‖) ≤
      shortC φ * σ * m * bell t.I y * J.len := by
  have b := h.1
  have c := q.1
  have d := Ann φ
  have e := bell_pos t.I y
  let F (s : Tile) := (active E ξ s).indicator (piece (packet φ) a s)
  have ws (s) (_ : s ∈ U) : IntegrableOn (fun x => ‖F s x‖) J.box :=
    (selected_int φ a he r s).norm.integrableOn
  calc
    _ ≤ ∫ x in J.box, ∑ s ∈ U, ‖F s x‖ :=
      integral_mono (sum_int φ a he r U).norm.integrableOn
        (integrable_finsetSum _ ws) (fun x => norm_sum_le _ _)
    _ ≤ ∑ s ∈ U, (σ*A φ*16*bell t.I y*m) * (s.I.len * bell s.I J.mid) := by
      rw [integral_finsetSum U ws]
      refine Finset.sum_le_sum fun s p => ?_
      have z := bell_pos s.I J.mid
      refine (Basic.one φ he r h q (sub p) measurableSet_Ico
        (w := 16 * bell s.I J.mid * bell t.I y) (by positivity)
        (fun _ hx => split_decay g tr (sub p) hx hy)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have tree : Tree U t := fun _ p => tr _ (sub p)
      refine (mul_le_mul_of_nonneg_left (scale_sum tree small J.mid) (by positivity)).trans_eq ?_
      unfold shortC;ring

theorem integrate (J : D) (b : ℝ) (F : ℝ → ℝ) (f : IntegrableOn F J.box)
    (h : ∀ᵐ y ∂volume.restrict J.box, b ≤ F y * J.len) : b ≤ ∫ y in J.box, F y := by
  have v := integral_mono_ae (integrableOn_const (show volume J.box ≠ ⊤ from measure_Ico_lt_top.ne)) (f.mul_const _) h
  rw [setIntegral_const,smul_eq_mul,vol,integral_mul_const,mul_comm J.len] at v
  exact le_of_mul_le_mul_right v (pos J)

/-- Step 4. The integral of the top bump pays for the whole family of
short tiles. In particular no cardinality assumption on the tree enters. -/
theorem short (φ : Wave) (he : MeasurableSet E) (r : Measurable ξ)
    (h : Size T a σ) (q : Mass T E ξ m) (tr : Tree T t) (g : Good T J)
    (sub : U ⊆ T) (small : ∀ s ∈ U, s.I.len ≤ 2*J.len) :
    (∫ x in J.box, ‖sel (packet φ) a E ξ U x‖) ≤
      ∫ y in J.box, shortC φ * σ * m * bell t.I y := by
  refine integrate _ _ _ ((bell_int _).const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy using
    short_inner φ he r h q tr g sub small hy
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Short

