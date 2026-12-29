import Arche.Lessons.Astra.AnaTilesCarleson1.Maximal

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Rings
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Maximal


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}
variable {r : ℝ}

def shell (g : Wave) (z r y : ℝ) := r / (1 + r*|y-z|)^2 * ‖g y‖

theorem shell_bound (g : Wave) (h : 0 < r) (z y : ℝ) {a : ℝ}
    (b : 0 < a) (l : a ≤ 1 + r*|y-z|) : shell g z r y ≤ (r/a^2)*‖g y‖ :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.le (by positivity)
    (pow_le_pow_left₀ b.le l _)) (norm_nonneg _)

theorem shell_int (g : Wave) (z : ℝ) (h : 0 < r) : Integrable (shell g z r) := by
  have i : Integrable g := g.integrable
  have c : Continuous (fun y : ℝ => (1 + r*|y-z|)^2) := by fun_prop
  have f := c.inv₀ (by intro y;dsimp;positivity)
  have m : Continuous (shell g z r) := by
    unfold shell
    simp only [div_eq_mul_inv]
    exact (continuous_const.mul f).mul g.continuous.norm
  apply (i.norm.const_mul r).mono' m.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (by unfold shell;positivity)]
  simpa only [one_pow,div_one] using shell_bound g h z y one_pos
    (le_add_of_nonneg_right (by positivity))

theorem annulus (g : Wave) (z : ℝ) (h : 0 < r) {a : ℝ} (p : 0 < a) :
    (∫ y in ball z (2*a/r), shell g z r y) -
      (∫ y in ball z (a/r), shell g z r y) ≤ 4/a * H g z := by
  let R := ball z (2*a/r) \ ball z (a/r)
  have i := shell_int g z h
  have u : Integrable g := g.integrable
  have v := u.norm.const_mul (r/a^2)
  have sub : ball z (a/r) ⊆ ball z (2*a/r) :=
    ball_subset_ball (div_le_div_of_nonneg_right (by linarith) h.le)
  rw [← setIntegral_sdiff measurableSet_ball i.integrableOn sub]
  calc
    _ ≤ ∫ y in R, r/a^2 * ‖g y‖ := by
      apply setIntegral_mono_on i.integrableOn v.integrableOn
        (measurableSet_ball.diff measurableSet_ball)
      intro y hy
      have q := hy.2
      rw [mem_ball,Real.dist_eq,not_lt,div_le_iff₀ h] at q
      exact shell_bound g h z y p (by linarith)
    _ ≤ ∫ y in ball z (2*a/r), r/a^2 * ‖g y‖ :=
      setIntegral_mono_set v.integrableOn (Eventually.of_forall fun _ => by dsimp;positivity)
        (Eventually.of_forall (show R ⊆ ball z (2*a/r) from sdiff_subset))
    _ ≤ _ := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (average g z (show 0 < 2*a/r by positivity))
        (by positivity)).trans_eq ?_
      field_simp;ring

theorem partial_sum (g : Wave) (z : ℝ) (h : 0 < r) (i : ℕ) :
    (∫ y in ball z (2^i/r), shell g z r y) ≤ (10 - 8/(2:ℝ)^i) * H g z := by
  induction i with
  | zero =>
    rw [pow_zero]
    have u : Integrable g := g.integrable
    calc
      _ ≤ ∫ y in ball z (1/r), r * ‖g y‖ := by
        apply integral_mono (shell_int g z h).integrableOn (u.norm.const_mul _).integrableOn
        intro y
        simpa using shell_bound g h z y one_pos (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := by
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (average g z (show 0 < 1/r by positivity))
          h.le).trans_eq ?_
        field_simp;ring
  | succ i ih =>
    rw [pow_succ',show 8/(2*2^i:ℝ) = 4/2^i by ring]
    have d := annulus g z h (a := 2^i) (by positivity)
    linear_combination d + ih

theorem maximal (g : Wave) (z : ℝ) (h : 0 < r) :
    (∫ y, shell g z r y) ≤ 10 * H g z := by
  let S (i : ℕ) := ball z (2^i/r)
  have mono : Monotone S := fun _ _ e => ball_subset_ball
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) e) h.le)
  have all : (⋃ i, S i) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,p⟩ := pow_unbounded_of_one_lt (dist x z * r) (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨i,mem_ball.mpr ((lt_div_iff₀ h).mpr p)⟩
  have v := tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball) mono
    (shell_int g z h).integrableOn
  rw [all,setIntegral_univ] at v
  refine le_of_tendsto v (Eventually.of_forall fun i => (partial_sum g z h i).trans ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Hnn g z)
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Rings

