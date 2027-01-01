import Arche.Lessons.Astra.AnaTilesCarleson1.Basic

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Phase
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
open Arche.Lessons.Astra.AnaTilesCarleson1.Basic


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {f h : ℝ → ℂ}

def phase (z : ℂ) := if z = 0 then 1 else (‖z‖:ℂ)/z
theorem phase_mul (z : ℂ) : phase z * z = (‖z‖:ℂ) := by
  by_cases d : z = 0
  · simp [d]
  rw [phase,ite_eq_right d,div_mul_cancel₀ _ d]

theorem norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases d : z = 0
  · simp [phase,d]
  rw [phase,ite_eq_right d,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr d)]

def term (φ : Wave) (f h : Sig) (ξ : ℝ → ℝ) (s : Tile) :=
  coef φ f s * ∫ x in (ξ ⁻¹' s.ω.second.box), packet φ s x * conj (h x)

def aligned (φ : Wave) (f h : Sig) (ξ : ℝ → ℝ) (s : Tile) :=
  phase (term φ f h ξ s) * coef φ f s

theorem adjust (h₁ : Size T (coef φ f) σ) (h : Sig) (ξ : ℝ → ℝ) :
    Size T (aligned φ f h ξ) σ := by
  refine ⟨h₁.1,fun U b t p => ?_⟩
  simpa only [aligned,norm_mul,norm_phase,one_mul] using h₁.2 U b t p

theorem rotate (φ : Wave) (f : Sig) (r : Measurable ξ)
    (out : ∀ x ∉ E, h x = 0) (s : Tile) :
    (∫ x, (active E ξ s).indicator (piece (packet φ) (aligned φ f h ξ) s) x * conj (h x))
      = (‖term φ f h ξ s‖:ℂ) := by
  rw [← phase_mul]
  let a := aligned φ f h ξ s
  calc
    _ = ∫ x, (ξ ⁻¹' s.ω.second.box).indicator
        (fun x => a * (packet φ s x * conj (h x))) x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases e : x ∈ E
      · by_cases d : ξ x ∈ s.ω.second.box <;>
          simp [active,region,e,d,piece,a,mul_assoc]
      simp [out x e,indicator]
    _ = _ := by
      rw [integral_indicator (r (show MeasurableSet s.ω.second.box from measurableSet_Ico)),integral_const_mul]
      unfold a aligned
      rw [mul_assoc];rfl

theorem align (φ : Wave) (f : Sig) (he : MeasurableSet E) (r : Measurable ξ)
    (mh : Measurable h) (le : ∀ x ∈ E, ‖h x‖ ≤ 1) (out : ∀ x ∉ E, h x = 0)
    (T : Finset Tile) :
    model φ T f h ξ ≤ ∫ x, ‖sel (packet φ) (aligned φ f h ξ) E ξ T x‖ := by
  let a := aligned φ f h ξ
  let F (s) (x : ℝ) := (active E ξ s).indicator (piece (packet φ) a s) x * conj (h x)
  have hc : Measurable (fun x => conj (h x)) := by fun_prop
  have b (x) : ‖conj (h x)‖ ≤ 1 := by
    by_cases q : x ∈ E
    · simpa using le x q
    simp [out x q]
  have i (s) (_ : s ∈ T) : Integrable (F s) :=
    (selected_int φ a he r s).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall b)
  have z : (∫ x, ∑ s ∈ T, F s x) = (model φ T f h ξ : ℂ) := by
    rw [integral_finsetSum T i]
    change _ = (↑(∑ s ∈ T, ‖term φ f h ξ s‖) : ℂ)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => rotate φ f r out s
  have n : 0 ≤ model φ T f h ξ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [← Real.norm_of_nonneg n,← Complex.norm_real,← z]
  apply norm_integral_le_of_norm_le (sum_int φ a he r T).norm
  filter_upwards with x
  dsimp only [F,sel]
  rw [← Finset.sum_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (b x)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Phase

