import Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional8
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Balls
open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Moves Exceptional8 Real

abbrev Point := Option (Arm arms) → ℤ
noncomputable def length (x : Point) := √(2 * (↑(form (starG arms) x) : ℝ))

theorem nearest :
    (∀ x : Point, x ≠ 0 → √2 ≤ length x) ∧
    Nat.card {x : Point // length x = √2} = 240 := by
  have bound (x : Point) (hx : x ≠ 0) : (1:ℝ) ≤ (↑(form (starG arms) x) : ℝ) := by
    exact_mod_cast Int.add_one_le_of_lt (good listed x hx)
  constructor
  · intro x hx
    apply Real.sqrt_le_sqrt
    linarith [bound x hx]
  · have eq : (fun x : Point => length x = √2) =
        (fun x => form (starG arms) x = 1) := by
      funext x
      apply propext
      by_cases hx : x = 0
      · subst x; norm_num [length,form]; exact ne_of_lt (by positivity)
      have h := bound x hx
      rw [length, Real.sqrt_inj (by linarith) (by norm_num)]
      rw [← Int.cast_inj (α := ℝ) (m := form (starG arms) x) (n := 1)]
      push_cast
      constructor <;> intro <;> linarith
    change Nat.card (Subtype (fun x : Point => length x = √2)) = 240
    rw [eq]
    exact Exceptional8.certificate.2
end Arche.Lessons.Astra.LevelsAboveTreatises.Balls

