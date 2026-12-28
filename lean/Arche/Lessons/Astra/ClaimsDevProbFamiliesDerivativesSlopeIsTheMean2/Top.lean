import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Top

open Real Filter Set
open scoped Topology

noncomputable section

def heads (θ : ℝ) := θ^10
def calls (r : ℝ) := exp (-4*r)
def normal (μ : ℝ) := exp (-(μ^2)/2) / sqrt (2*π)
def lamp (m : ℝ) := exp (-5/m) / m

def best (D : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := x ∈ D ∧ ∀ y ∈ D, f y ≤ f x

lemma normal_strict {μ : ℝ} (h : μ ≠ 0) : normal μ < normal 0 := by
  apply div_lt_div_of_pos_right _ (by positivity : 0 < sqrt (2*π))
  rw [exp_lt_exp]
  nlinarith [sq_pos_of_ne_zero h]

lemma lamp_strict {m : ℝ} (hm : 0 < m) (h : m ≠ 5) : lamp m < lamp 5 := by
  have ne : 5 / m - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_iff hm.ne', one_mul]
    exact Ne.symm h
  have h1 : 5 / m < exp (5 / m - 1) := by linarith [add_one_lt_exp ne]
  have h2 := mul_lt_mul_of_pos_right h1 (exp_pos (-5 / m))
  rw [← exp_add, show 5/m - 1 + -5/m = -5 / 5 by ring] at h2
  unfold lamp
  rw [div_lt_div_iff₀ hm (by norm_num)]
  field_simp at h2 ⊢
  linarith

theorem where_no_top :
    ((∀ θ ∈ Ioo (0 : ℝ) 1, heads θ < 1) ∧ Tendsto heads (𝓝[<] 1) (𝓝 1) ∧
      ¬∃ θ, best (Ioo 0 1) heads θ) ∧
    ((∀ r ∈ Ioi (0 : ℝ), calls r < 1) ∧ Tendsto calls (𝓝[>] 0) (𝓝 1) ∧
      ¬∃ r, best (Ioi 0) calls r) ∧
    (∀ μ, best univ normal μ ↔ μ = 0) ∧
    (∀ m, best (Ioi 0) lamp m ↔ m = 5) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro θ h
    exact pow_lt_one₀ h.1.le h.2 (by decide)
  · simpa [heads] using ((show Continuous heads by unfold heads; fun_prop).continuousWithinAt
      (x := 1) (s := Iio 1)).tendsto
  · rintro ⟨θ, ⟨a,b⟩, h⟩
    exact (h ((θ+1)/2) ⟨by linarith, by linarith⟩).not_gt
      (pow_lt_pow_left₀ (by linarith) a.le (by decide))
  · intro r hr
    rw [calls, exp_lt_one_iff]
    change 0 < r at hr
    linarith
  · simpa [calls] using ((show Continuous calls by unfold calls; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  · rintro ⟨r, hr, h⟩
    change 0 < r at hr
    exact (h (r/2) (by exact half_pos hr)).not_gt (exp_lt_exp.mpr (by linarith))
  · intro μ
    constructor
    · rintro ⟨_, h⟩
      exact Classical.byContradiction fun hn => (h 0 (mem_univ _)).not_gt (normal_strict hn)
    · rintro rfl
      refine ⟨mem_univ _, fun y _ => ?_⟩
      by_cases h : y = 0
      · exact le_of_eq (congrArg normal h)
      exact (normal_strict h).le
  · intro m
    constructor
    · rintro ⟨hm, h⟩
      exact Classical.byContradiction fun hn => (h 5 (by norm_num)).not_gt (lamp_strict hm hn)
    · rintro rfl
      refine ⟨by norm_num, fun y hy => ?_⟩
      by_cases h : y = 5
      · exact le_of_eq (congrArg lamp h)
      exact (lamp_strict hy h).le

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Top
