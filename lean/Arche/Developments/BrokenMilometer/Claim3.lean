import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim3

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m3` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "Too little and too much" (the function without an integral).
-/

/-- The claim `m3`. The values outside of `[0, 1]` do not matter. -/
theorem certificate :
    (∃ f : ℝ → ℝ, (∀ q : ℚ, f q = 1) ∧ ∀ x : ℝ, Irrational x → f x = 0) ∧
    ∀ f : ℝ → ℝ, (∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 → f q = 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) →
      -- every lower sum is 0 and every upper sum is 1
      (∀ p : Defs.Partition 0 1, lower f p = 0 ∧ upper f p = 1) ∧
      -- so the function, though bounded, is not integrable
      Bounded f 0 1 ∧ ¬ Integrable f 0 1 := by
  have rat : ∀ q : ℚ, Classes.dirichlet q = 1 := fun q => ite_eq_right fun h => h.ne_rat q rfl
  have irr : ∀ x : ℝ, Irrational x → Classes.dirichlet x = 0 := fun x h => ite_eq_left h
  refine ⟨⟨Classes.dirichlet, rat, irr⟩, fun f hq hi => ?_⟩
  have E : ∀ t ∈ Icc (0 : ℝ) 1, f t = Classes.dirichlet t := by
    intro t ht
    by_cases h : Irrational t
    · rw [hi t ht h, irr t h]
    · obtain ⟨q, rfl⟩ := not_not.1 h
      rw [hq q ht, rat]
  have S : ∀ p : Defs.Partition 0 1, lower f p = 0 ∧ upper f p = 1 := by
    intro p
    rw [(sums_congr p E).1, (sums_congr p E).2]
    exact Classes.witness.2.1 p
  refine ⟨S, ?_, fun h => ?_⟩
  · obtain ⟨M, H⟩ := Classes.witness.1
    exact ⟨M, fun t ht => by rw [E t ht]; exact H t ht⟩
  · obtain ⟨p, P⟩ := h.2 1 one_pos
    rw [(S p).1, (S p).2] at P
    norm_num at P

end Arche.Developments.BrokenMilometer.Claim3
