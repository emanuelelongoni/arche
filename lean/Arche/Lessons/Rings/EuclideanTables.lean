import Arche.Lessons.Rings.EuclideanSteps

namespace Arche.Rings.EuclideanTables
open Arche.Lessons.Rings.Euclid Arche.Rings.EuclideanSteps

def absNorm (x : Nonzero ℤ) := x.val.natAbs
def first (k : ℕ) := ([2260,816,628,188,64,60,4] : List ℤ).getD k 0
def qFirst (k : ℕ) := ([0,2,1,3,2,1,15] : List ℤ).getD k 0
def second (k : ℕ) := ([57760857,20800,20057,743,739,4,3,1] : List ℤ).getD k 0
def qSecond (k : ℕ) := ([0,2776,1,26,1,184,1,3] : List ℤ).getD k 0

theorem small : IsPair absNorm ∧ Run absNorm first qFirst ∧ Stop first 6 ∧
    Greatest (816:ℤ) 2260 4 ∧
    (List.range 8).map (row qFirst) =
      [(1,0),(0,1),(1,-2),(-1,3),(4,-11),(-9,25),(13,-36),(-204,565)] ∧
    (4:ℤ) = 13*2260-36*816 := by
  have run : Run absNorm first qFirst := by
    intro k h
    rcases k with _|_|_|_|_|_|k
    all_goals first
      | exact ⟨by decide,Or.inl (by decide)⟩
      | exact ⟨by decide,Or.inr ⟨by decide,by unfold absNorm; simp only; decide⟩⟩
      | exact False.elim (h rfl)
  have stop : Stop first 6 := by
    refine ⟨?_,by decide⟩
    intro k hk
    interval_cases k <;> decide
  obtain ⟨l,r,g⟩ := last run stop
  refine ⟨integers,run,stop,⟨r,l,fun x u v => g x v u⟩,by decide,?_⟩
  have e := (coefficients run stop).2.2
  change (4:ℤ) = 13 * 2260 + -36*816 at e
  rw [sub_eq_add_neg, ← neg_mul]
  exact e

theorem large : IsPair absNorm ∧ Run absNorm second qSecond ∧ Stop second 7 ∧
    Greatest (20800:ℤ) 57760857 1 ∧
    ∀ x : ℤ, x ∣ 20800 → x ∣ 57760857 → IsUnit x := by
  have run : Run absNorm second qSecond := by
    intro k h
    rcases k with _|_|_|_|_|_|_|k
    all_goals first
      | exact ⟨by decide,Or.inl (by decide)⟩
      | exact ⟨by decide,Or.inr ⟨by decide,by unfold absNorm; simp only; decide⟩⟩
      | exact False.elim (h rfl)
  have stop : Stop second 7 := by
    refine ⟨?_,by decide⟩
    intro k hk
    interval_cases k <;> decide
  obtain ⟨l,r,g⟩ := last run stop
  exact ⟨integers,run,stop,⟨r,l,fun x u v => g x v u⟩,fun x u v =>
    isUnit_of_dvd_one (g x v u)⟩
end Arche.Rings.EuclideanTables
