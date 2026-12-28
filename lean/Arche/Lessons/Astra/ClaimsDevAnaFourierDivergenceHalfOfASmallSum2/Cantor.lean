import Arche.Lessons.FourierPointwise.Uniqueness

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Cantor
open Filter Topology
open scoped Real
open Arche.Lessons.FourierPointwise
open Shared (wave)
noncomputable section

def answer (n : ℤ) : ℂ := if n = 0 then 5 else if n = 2 ∨ n = -2 then 1 else 0

def target (x : ℝ) : ℂ := ↑(3 + 4 * Real.cos (2 * π * x) ^ 2 : ℝ)

lemma expansion (x : ℝ) : 5 + wave 2 x + wave (-2) x = target x := by
  rw [Shared.wave_trig,Shared.wave_trig,target]
  rw [show 2 * π * ((2:ℤ):ℝ) * x = 2 * (2 * π * x) by push_cast; ring,
    show 2 * π * ((-2:ℤ):ℝ) * x = -(2 * (2 * π * x)) by push_cast; ring,
    Real.cos_neg,Real.sin_neg,Real.cos_two_mul]
  push_cast
  ring

lemma realizes (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) N, answer n * wave n x)
      atTop (𝓝 (target x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have sub : ({0,2,-2} : Finset ℤ) ⊆ Finset.Icc (-(N:ℤ)) N := by
    intro n hn
    simp at hn ⊢
    omega
  rw [← Finset.sum_subset sub]
  · rw [← expansion]
    norm_num [answer,Finset.sum_insert]
    ring
  · intro n _ hn
    simp at hn
    simp [answer,hn.1,hn.2.1,hn.2.2]

theorem which_coefficients (c : ℤ → ℂ)
    (h : ∀ x : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) N, c n * wave n x)
      atTop (𝓝 (target x))) :
    c 0 = 5 ∧ c 1 = 0 ∧ c 2 = 1 ∧ ∀ n, c n = answer n := by
  have he := Uniqueness.uniqueness.2 c answer target h realizes
  refine ⟨?_,?_,?_,he⟩ <;> norm_num [he,answer]

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Cantor
