import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Symmetry

/-! Exclude the finite zero set for each positive degree and test the difference from a constant. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Most

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre


def exceptional (l : ℕ) := {c : ℝ | (Primitive.diff (l+1)).IsRoot c}

lemma each (l : ℕ) : (exceptional l).Finite := by
  apply finite_setOfPred_isRoot
  unfold Primitive.diff
  intro h
  have he := congrArg natDegree (sub_eq_zero.mp h)
  rw [(leading _).1, (leading _).1] at he
  omega

lemma factors {c : ℝ} (hd : c < 1) (h : c ∉ ⋃ l, exceptional l) :
    ∀ l, Shared.factor l c ≠ 0 := by
  intro l
  unfold Shared.factor
  apply div_ne_zero _ (sub_pos.mpr hd).ne'
  cases l with
  | zero =>
    have hp : P 0 = 1 := by simp [P]
    simpa [G, hp] using (sub_pos.mpr hd).ne'
  | succ l =>
    rw [Primitive.formula (by omega)]
    exact div_ne_zero (fun hz => h (mem_iUnion.mpr ⟨l,hz⟩)) (by positivity)

theorem certificate :
    ∃ B : Set ℝ, B.Countable ∧ B ⊆ Ioo 0 1 ∧
      ∀ c ∈ Ioo (0:ℝ) 1, c ∉ B → ∀ f : S → ℂ, Continuous f →
        (∀ x y, avg c f x = avg c f y) → ∃ k, ∀ x, f x = k := by
  refine ⟨(⋃ l, exceptional l) ∩ Ioo 0 1,
    (countable_iUnion (fun l => (each l).countable)).mono inter_subset_left,
    inter_subset_right, ?_⟩
  intro c hc h f hf he
  have hn := factors hc.2 (fun h' => h ⟨h',hc⟩)
  let a : S := ⟨Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices.north,
    mem_sphere_zero_iff_norm.mpr Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices.north_norm⟩
  let k := avg c f a
  have hc' : -1 ≤ c := by linarith [hc.1]
  have hz (x : S) : (∫ y in cap x c, f y - k ∂σ) = 0 := by
    have hpos := Surface.area_pos x hc' hc.2
    have hd : (σ.real (cap x c) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hval := (div_eq_iff hd).mp (show avg c f x = k from he x a)
    rw [integral_sub (Surface.finite hf).restrict (integrable_const k),
      setIntegral_const, hval, Complex.real_smul, mul_comm, sub_self]
  exact ⟨k, fun x => sub_eq_zero.mp (Symmetry.vanish (f := fun y => f y - k)
    (by fun_prop) hc.1 hc.2 hz hn x)⟩

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Most
