import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay2.Numbers

/-- The first friend's corrected reading at direction x, in degrees. -/
noncomputable def reading (x : ℝ) : ℝ :=
  x + if 45 ≤ x then 0 else if x ≤ -45 then 360 else 4*(45-x)

/-- The three answers and the reversal on the full intervening arc. -/
theorem new_numbers :
    reading (-30) = 270 ∧ reading 0 = 180 ∧ reading 30 = 90 ∧
    reading (-45) = 315 ∧ reading 45 = 45 ∧
    StrictAntiOn reading (Set.Icc (-45) 45) := by
  have formula (x : ℝ) (hx : x ∈ Set.Icc (-45 : ℝ) 45) : reading x = 180 - 3*x := by
    obtain ⟨hl,hu⟩ := hx
    unfold reading
    split_ifs <;> linarith
  refine ⟨by norm_num [reading], by norm_num [reading], by norm_num [reading],
    by norm_num [reading], by norm_num [reading], ?_⟩
  intro x hx y hy hxy
  rw [formula x hx, formula y hy]
  linarith

/-- Both weighted averages, their difference and the unique integer numerators
when the denominators are fixed to two and three. -/
theorem one_sixth :
    let s12 : ℚ := 5/6
    let g1 := -2*0 + 3*(-s12)
    let g2 := -2*s12 + 3*0
    g1 = -5/2 ∧ g2 = -5/3 ∧ g2 - g1 = s12 ∧
    ∀ a b : ℤ, (g1 = (a : ℚ)/2 ∧ g2 = (b : ℚ)/3) ↔ a = -5 ∧ b = -5 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b
  constructor
  · rintro ⟨ha,hb⟩
    have ha' : (a : ℚ) = -5 := by linarith
    have hb' : (b : ℚ) = -5 := by linarith
    exact ⟨by exact_mod_cast ha',by exact_mod_cast hb'⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay2.Numbers
