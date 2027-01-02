import Arche.Lessons.Astra.CombCorridorsHardQuestions4.Census

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions4.Split

open Census

abbrev Job := Path × ℕ × ℕ

def jobs (t : Adjacency) : ℕ → ℕ → ℕ → List Job
  | 0, v, mask => [([], v, mask)]
  | depth + 1, v, mask =>
    (atVertex t v).flatMap fun x =>
      if mask.testBit x then
        (jobs t depth x (mask ^^^ (2 ^ x))).map fun (path, last, remaining) =>
          (x :: path, last, remaining)
      else []

def finishJob (t : Adjacency) (close : Option ℕ) (fuel : ℕ) (j : Job) : List Path :=
  (suffixes t close fuel j.2.1 j.2.2).map (j.1 ++ ·)

theorem split (t : Adjacency) (close : Option ℕ) (depth fuel v mask : ℕ) :
    suffixes t close (depth + fuel) v mask =
      (jobs t depth v mask).flatMap (finishJob t close fuel) := by
  induction depth generalizing v mask with
  | zero => simp [jobs, finishJob]
  | succ depth ih =>
    rw [Nat.succ_add]
    simp only [suffixes, jobs, List.flatMap_assoc]
    apply List.flatMap_congr
    intro x _
    by_cases h : mask.testBit x = true
    · simp only [h, ite_true, List.flatMap_map]
      rw [ih]
      simp only [List.map_flatMap]
      apply List.flatMap_congr
      intro j _
      rcases j with ⟨path, v', mask'⟩
      simp [finishJob, List.map_map, Function.comp_def]
    · simp [h]

end Arche.Lessons.Astra.CombCorridorsHardQuestions4.Split
