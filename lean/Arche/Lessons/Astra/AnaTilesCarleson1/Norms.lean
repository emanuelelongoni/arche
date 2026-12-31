import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Norms
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def constant (φ : Wave) (k : ℕ) : ℝ :=
  2^k * ((Finset.Iic (k,0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) φ

theorem rapid (φ : Wave) (k : ℕ) (x : ℝ) :
    (1+|x|)^k * ‖φ x‖ ≤ constant φ k := by
  simpa only [constant,Real.norm_eq_abs,norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k,0)) le_rfl le_rfl φ x

theorem const_nn (φ : Wave) (k : ℕ) : 0 ≤ constant φ k :=
  by exact le_trans (by positivity) (rapid φ k 0)

def A (φ : Wave) := constant φ 20
theorem Ann (φ : Wave) : 0 ≤ A φ := const_nn φ _

theorem norm_cis (a x : ℝ) : ‖cis a x‖ = 1 := Circle.norm_coe _

theorem norm_packet (φ : Wave) (s : Tile) (x : ℝ) :
    ‖packet φ s x‖ = (Real.sqrt s.I.len)⁻¹ * ‖φ ((x-s.I.mid)/s.I.len)‖ := by
  rw [packet,norm_mul,norm_mul,norm_cis,mul_one,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Norms

