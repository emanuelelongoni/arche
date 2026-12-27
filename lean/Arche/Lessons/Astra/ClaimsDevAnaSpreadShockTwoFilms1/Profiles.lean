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

theorem fan :
    (∀ x t : ℝ, 0 < t → deriv (fun s => x/s) t + (x/t)*deriv (fun z => z/t) x = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      if p.1 ≤ 0 then (0 : ℝ) else if p.1 ≤ p.2 then p.1/p.2 else 1)
      {p | 0 < p.2} := by
  constructor
  · intro x t ht
    rw [((hasDerivAt_const t x).fun_div (hasDerivAt_id' t) ht.ne').deriv,
        ((hasDerivAt_id' x).div_const t).deriv]
    field_simp
    ring
  · have hc : ContinuousOn (fun p : ℝ × ℝ => max 0 (min (p.1/p.2) 1)) {p | 0 < p.2} :=
      continuousOn_const.sup ((continuousOn_fst.div continuousOn_snd
        (fun _ hp => ne_of_gt hp)).inf continuousOn_const)
    apply hc.congr
    rintro ⟨x,t⟩ (ht : 0 < t)
    dsimp
    split_ifs with hx hxt
    · exact (max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg hx ht.le))).symm
    · rw [min_eq_left ((div_le_one ht).mpr hxt),
          max_eq_right (div_nonneg (le_of_not_ge hx) ht.le)]
    · rw [min_eq_right ((one_le_div ht).mpr (le_of_not_ge hxt)), max_eq_right zero_le_one]

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Profiles
