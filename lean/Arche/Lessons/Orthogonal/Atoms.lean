import Mathlib
import Arche.Lessons.Orthogonal.Christoffel
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.Atoms

open Recurrence Christoffel
variable (d : Data) (y : ℝ)
def bound (n : ℕ) := (eval y (K d n y))⁻¹
lemma formula (n : ℕ) : bound d y n =
    (∑ i ∈ Finset.range (n+1), eval y (d.p i)^2 / d.h i)⁻¹ := by
  simp only [bound, value, sq]
/-- x.ana.orthogonal.atoms.solution, singleton lower bound. -/
theorem mass (n : ℕ) : d.μ.real {y} ≤ bound d y n := by
  obtain ⟨f,_,hy,h⟩ := (minimum d n y).1
  have H := setIntegral_le_integral (s := {y}) (d.prod f f)
    (ae_of_all _ fun x => mul_self_nonneg _)
  rw [integral_singleton, hy, mul_one, smul_eq_mul, mul_one] at H
  exact H.trans_eq h
lemma decreasing : Antitone (bound d y) := by
  intro n m h
  obtain ⟨f,hf,hy,hz⟩ := (minimum d n y).1
  exact (minimum d m y).2 ⟨f,hf.trans (WithBot.coe_le_coe.mpr h),hy,hz⟩

def bump (R : ℝ) (m : ℕ) : ℝ[X] := (1 - (X-C y)^2 * C ((R^2)⁻¹))^m
lemma bumpEval (R x : ℝ) (m : ℕ) :
    eval x (bump y R m) = (1 - (x-y)^2/R^2)^m := by
  simp [bump, div_eq_mul_inv]

/-- x.ana.orthogonal.atoms.solution, bounded support expressed by a radius around y. -/
theorem limit {R : ℝ} (hr : 0 < R) (hs : ∀ᵐ x ∂d.μ, |x-y| < R) :
    Tendsto (bound d y) atTop (𝓝 (d.μ.real {y})) := by
  have hb : BddBelow (Set.range (bound d y)) := ⟨d.μ.real {y}, by
    rintro _ ⟨n,rfl⟩; exact mass d y n⟩
  have ht := tendsto_atTop_ciInf (decreasing d y) hb
  have lower := le_ciInf (mass d y)
  let F := fun m x => eval x (bump y R m) * eval x (bump y R m)
  have aux (x : ℝ) (hx : |x-y| < R) : 0 < 1-(x-y)^2/R^2 ∧ 1-(x-y)^2/R^2 ≤ 1 := by
    have H := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at H
    exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr H), sub_le_self _ (by positivity)⟩
  have lim : Tendsto (fun m => ∫ x, F m x ∂d.μ) atTop (𝓝 (d.μ.real {y})) := by
    have eq : d.μ.real {y} = ∫ x, Set.indicator {y} (fun _ : ℝ => (1:ℝ)) x ∂d.μ := by
      rw [integral_indicator (measurableSet_singleton y), integral_singleton]; simp
    rw [eq]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (d.prod _ _).aestronglyMeasurable) (by simpa using d.moments 0)
    · intro m
      filter_upwards [hs] with x hx
      obtain ⟨a,b⟩ := aux x hx
      simp only [bumpEval, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), ← pow_add]
      exact pow_le_one₀ a.le b
    filter_upwards [hs] with x hx
    by_cases h : x = y
    · subst x; simp [bumpEval]
    have lt : 1-(x-y)^2/R^2 < 1 := sub_lt_self _ (div_pos (sq_pos_of_ne_zero
      (sub_ne_zero.mpr h)) (by positivity))
    have L := tendsto_pow_atTop_nhds_zero_of_lt_one (aux x hx).1.le lt
    simpa [F, bumpEval, h] using L.mul L
  have upper : (⨅ i, bound d y i) ≤ d.μ.real {y} := by
    apply ge_of_tendsto lim
    filter_upwards with m
    exact (ciInf_le hb (bump y R m).natDegree).trans ((minimum d _ y).2
      ⟨bump y R m, degree_le_natDegree, by simp [bumpEval], rfl⟩)
  rwa [le_antisymm upper lower] at ht
