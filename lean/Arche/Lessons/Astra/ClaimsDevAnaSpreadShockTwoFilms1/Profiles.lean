import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Profiles

theorem ramp (x t : ℝ) (_ht : 0 ≤ t) (ht' : t < 1) (hx : t ≤ x) (hx' : x ≤ 1) :
    (∃! y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ y + t*(1-y) = x) ∧
    (∀ y : ℝ, y + t*(1-y) = x → 1-y = (1-x)/(1-t)) ∧
    (t < x → x < 1 → 0 < t →
      deriv (fun s => (1-x)/(1-s)) t +
        (1-x)/(1-t) * deriv (fun z => (1-z)/(1-t)) x = 0) := by
  have hp : 0 < 1-t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(x-t)/(1-t), ⟨⟨div_nonneg (by linarith) hp.le,
      (div_le_iff₀ hp).mpr (by linarith)⟩, ?_⟩, ?_⟩
    · field_simp
      ring
    · intro y hy
      apply (eq_div_iff hp.ne').mpr
      linarith [hy.2]
  · intro y hy
    apply (eq_div_iff hp.ne').mpr
    linarith
  · intro _ _ _
    rw [((hasDerivAt_const t (1-x)).fun_div ((hasDerivAt_id' t).const_sub 1) hp.ne').deriv,
        (((hasDerivAt_id' x).const_sub 1).div_const (1-t)).deriv]
    field_simp
    ring

theorem balance :
    (∀ s : ℝ, s/2 = 1/3 ↔ s = 2/3) ∧
    (1/3 - (1/2)/2 : ℝ) = 1/12 ∧
    ∀ a b s : ℝ, a > b → s = (a+b)/2 →
      (a^3-b^3)/3 - s*(a^2-b^2)/2 = (a-b)^3/12 := by
  refine ⟨fun s => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num, ?_⟩
  rintro a b s _ rfl
  ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Profiles
