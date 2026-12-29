import Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Arcs

open Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Arcs

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Overlaps

local instance eight_pos : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance ten_pos : Fact (0 < (10 : ℝ)) := ⟨by norm_num⟩

theorem add_overlaps (p : Fin 4 → AddCircle (10 : ℝ)) :
    (packed p → pairs p = 4) ∧
    (∀ i j : Fin 4, i ≠ j → dist (p i) (p j) = 1/2 →
      (∀ a b, a ≠ b → (a,b) ≠ (i,j) → (a,b) ≠ (j,i) → 1 ≤ dist (p a) (p b)) →
      pairs p = 5) ∧
    ((∀ i j, p i = p j) → pairs p = 16) := by
  refine ⟨fun h => ((m1 p (by norm_num)).2.2.2 h).1, ?_, ?_⟩
  · intro i j hij hp h
    have d (a b : Fin 4) : tent (dist (p a) (p b)) =
        (if a=b then (1:ℝ) else 0) +
        (if a=i ∧ b=j then (1/2:ℝ) else 0) +
        (if a=j ∧ b=i then (1/2:ℝ) else 0) := by
      by_cases hab : a=b
      · subst b
        simp [tent, and_comm]
        grind
      by_cases h₁ : a=i ∧ b=j
      · rcases h₁ with ⟨rfl,rfl⟩
        norm_num [tent, hp, hij, Ne.symm hij]
      by_cases h₂ : a=j ∧ b=i
      · rcases h₂ with ⟨rfl,rfl⟩
        have hp' : dist (p a) (p b) = 1/2 := (dist_comm _ _).trans hp
        norm_num [tent, hp', hij, Ne.symm hij]
      · have hb := h a b hab (by simpa using h₁) (by simpa using h₂)
        simp [tent, hab, h₁, h₂, max_eq_left (sub_nonpos.mpr hb)]
    unfold pairs
    simp_rw [d, Finset.sum_add_distrib]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num
  · intro h
    have hh i j : dist (p i) (p j) = 0 := dist_eq_zero.mpr (h i j)
    norm_num [pairs, tent, hh]

theorem how_small (p : Fin 12 → AddCircle (8 : ℝ)) :
    pairs p = (∫ t, count p t ^ 2) ∧ 18 ≤ pairs p := by
  have h := m1 p (by norm_num)
  exact ⟨h.2.1, by norm_num at h; exact h.2.2.1⟩

end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Overlaps
