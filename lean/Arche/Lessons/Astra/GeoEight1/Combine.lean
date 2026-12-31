import Arche.Lessons.Astra.GeoEight1.Functional
import Arche.Lessons.Astra.GeoEight1.Plus
import Arche.Lessons.Astra.GeoEight1.Minus

set_option autoImplicit false
noncomputable section

open MeasureTheory Complex
namespace Arche.Lessons.Astra.GeoEight1.Combine
open Shared Paths
open Level (phi psi)

def c : ℝ := 36 / Real.pi^2

def g (x : E 8) := function 1 phi x - (c : ℂ) * function (-1) psi x

/-- Each of the four path integrals is integrable over eight-space,
by the same absolute convergence estimate used for the Fourier exchange. -/
lemma integrable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ} (d : Data ε ρ C) :
    Integrable (function ε ρ) := by
  obtain ⟨parts,rest,_⟩ := Estimates.certificate d
  have edge (b : ℝ) (hb : |b| ≤ 1) := (Gaussian.swap U (seg b) (weight ε ρ b)
    measurableSet_Ioc (by unfold seg; fun_prop) (parts b hb).1
    (fun t ht => by rw [Estimates.seg_im]; exact ht.1) (parts b hb).2.1 0).1
  have side := (Gaussian.swap T ray (tail ρ) measurableSet_Ioi (by unfold ray; fun_prop)
    rest.1 (fun t ht => by rw [Estimates.ray_im]; exact zero_lt_one.trans ht) rest.2.1 0).1
  exact ((((edge (-1) (by norm_num)).add (edge 1 (by norm_num))).sub
    ((edge 0 (by norm_num)).const_mul 2)).add (side.const_mul 2)).const_mul I

lemma linear (a b : E 8 → ℂ) (ha : Integrable a) (hb : Integrable b) (y : E 8) :
    transform (fun x => a x - (c:ℂ) * b x) y = transform a y - (c:ℂ) * transform b y := by
  let L := Gaussian.osc y
  have int (v : E 8 → ℂ) (h : Integrable v) : Integrable (fun x => L x * v x) := by
    have hl : Continuous L := by unfold L Gaussian.osc; fun_prop
    exact h.bdd_mul hl.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x => (Gaussian.osc_norm y x).le)
  change (∫ x, L x * (a x - (c:ℂ) * b x)) = _
  have aux (x) : L x * (a x - (c:ℂ) * b x) = L x * a x - (c:ℂ) * (L x * b x) := by ring
  simp_rw [aux]
  rw [integral_sub (int a ha) ((int b hb).const_mul _),integral_const_mul]
  rfl

theorem fourier :
    Continuous g ∧
    (∀ x, transform g x = function 1 phi x + (c:ℂ) * function (-1) psi x) ∧
    ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * Real.exp (-Real.sqrt 2 * Real.pi * ‖x‖) ∧
      ‖transform g x‖ ≤ C * Real.exp (-Real.sqrt 2 * Real.pi * ‖x‖) := by
  obtain ⟨_,dp⟩ := Plus.solution.1
  obtain ⟨_,dm⟩ := Minus.solution.1
  obtain ⟨_,cp,⟨B,hB⟩,fp⟩ := Functional.certificate dp
  obtain ⟨_,cm,⟨D,hD⟩,fm⟩ := Functional.certificate dm
  have eq (x) : transform g x = function 1 phi x + (c:ℂ) * function (-1) psi x := by
    unfold g
    rw [linear _ _ (integrable dp) (integrable dm), fp, fm]
    ring
  refine ⟨cp.sub (continuous_const.mul cm), eq, B + ‖(c:ℂ)‖ * D, fun x => ?_⟩
  rw [eq, g, add_mul, mul_assoc ‖(c:ℂ)‖ D]
  have bd := add_le_add (hB x) (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg (c:ℂ)))
  rw [← norm_mul] at bd
  exact ⟨(norm_sub_le _ _).trans bd, (norm_add_le _ _).trans bd⟩

end Arche.Lessons.Astra.GeoEight1.Combine
