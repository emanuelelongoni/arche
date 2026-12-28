import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Long

open Real Finset
open scoped ContDiff
noncomputable section

variable {N : ℕ} [NeZero N]

def system : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun w j := w j - 1000 * (w (j+1) - 2*w j + w (j-1))
  map_add' u v := by ext j; simp; ring
  map_smul' c w := by ext j; simp; ring

lemma extremes (w : ZMod N → ℝ) (j : ZMod N) :
    (∃ i, w j ≤ system w i) ∧ (∃ i, system w i ≤ w j) := by
  obtain ⟨a, _, hm⟩ := exists_max_image univ w univ_nonempty
  obtain ⟨b, _, hn⟩ := exists_min_image univ w univ_nonempty
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · simp only [system, LinearMap.coe_mk, AddHom.coe_mk]
    linarith [hm j (mem_univ _), hm (a+1) (mem_univ _), hm (a-1) (mem_univ _)]
  · simp only [system, LinearMap.coe_mk, AddHom.coe_mk]
    linarith [hn j (mem_univ _), hn (b+1) (mem_univ _), hn (b-1) (mem_univ _)]

lemma unique (v : ZMod N → ℝ) : ∃! w, system w = v := by
  have inj : Function.Injective (system (N := N)) := by
    intro w u eq
    funext j
    have e : system (w-u) = 0 := by rw [map_sub, eq, sub_self]
    obtain ⟨⟨a,h⟩,⟨b,k⟩⟩ := extremes (w-u) j
    rw [e, Pi.zero_apply, Pi.sub_apply] at h k
    linarith
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp inj v
  exact ⟨w, hw, fun u hu => inj (hu.trans hw.symm)⟩

lemma conserved (w : ZMod N → ℝ) : ∑ j, system w j = ∑ j, w j := by
  have hp : ∑ j, w (j+1) = ∑ j, w j := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) w
  have hm : ∑ j, w (j-1) = ∑ j, w j := (Equiv.subRight (1 : ZMod N)).sum_comp w
  simp only [system, LinearMap.coe_mk, AddHom.coe_mk, sum_sub_distrib, ← mul_sum,
    sum_add_distrib, hp, hm]
  ring

/-- A smooth heat solution with one full oscillation between neighbouring samples. -/
def mode (A x t : ℝ) := A * exp (-((2*π)^2) * t) * cos (x * (2*π))

lemma heat (A x t : ℝ) :
    deriv (mode A x) t = deriv (deriv (fun y => mode A y t)) x := by
  have ht := (((hasDerivAt_id' t).const_mul (-((2*π)^2))).exp.const_mul A).mul_const
    (cos (x * (2*π)))
  have dx : deriv (fun y => mode A y t) = fun y =>
      A * exp (-((2*π)^2) * t) * (-sin (y * (2*π)) * (2*π)) := by
    funext y
    simp [mode]
  have hxx := (((((hasDerivAt_id' x).mul_const (2*π)).sin.neg).mul_const (2*π)).const_mul
    (A * exp (-((2*π)^2) * t))).deriv
  rw [dx]
  exact ht.deriv.trans (by refine Eq.trans ?_ hxx.symm; ring)

/-- The four choices for very-long-step. The grid spacing is one and the step
duration is 1000. The error can exceed any given bound at every site. -/
theorem certificate (N : ℕ) [NeZero N] :
    (∀ v : ZMod N → ℝ, ∃! w, system w = v) ∧
    (∀ v w : ZMod N → ℝ, system w = v →
      (∀ j, (∃ i, w j ≤ v i) ∧ (∃ i, v i ≤ w j)) ∧ ∑ j, w j = ∑ j, v j) ∧
    (∀ B : ℝ, ∃ (u : ℝ → ℝ → ℝ) (w : ZMod N → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) ∧
      (∀ x t, u (x+N) t = u x t) ∧
      (∀ x t, deriv (u x) t = deriv (deriv (fun y => u y t)) x) ∧
      system w = (fun j => u j.val 0) ∧
      ∀ j, B < |w j - u j.val 1000|) := by
  refine ⟨unique, ?_, ?_⟩
  · rintro _ w rfl
    exact ⟨extremes w, (conserved w).symm⟩
  intro B
  let d := 1 - exp (-((2*π)^2) * 1000)
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (by
    have : 0 < (2*π)^2 := by positivity
    linarith))
  let A := (B+1)/d
  refine ⟨mode A, fun _ => A, by unfold mode; fun_prop, ?_, heat A, ?_, ?_⟩
  · intro x t
    rw [mode, mode, add_mul, cos_add_nat_mul_two_pi]
  · funext j
    rw [mode, cos_nat_mul_two_pi]
    simp [system]
    ring
  · intro j
    rw [mode, cos_nat_mul_two_pi, mul_one]
    have e : A - A * exp (-((2*π)^2) * 1000) = B+1 := by
      calc
        _ = A * d := by unfold d; ring
        _ = B+1 := div_mul_cancel₀ _ hd.ne'
    rw [e]
    exact lt_of_lt_of_le (by linarith : B < B+1) (le_abs_self _)

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Long
