import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Rules
noncomputable section

/-- Labels 1,2,3 are encoded by 0,1,2, with subtraction cyclic in Fin 3. -/
def mass (θ x : Fin 3) : ℝ := if x = θ then 1/2 else 1/4

open scoped Classical in
def cover (C : Fin 3 → Set (Fin 3)) (θ : Fin 3) : ℝ :=
  ∑ x : Fin 3, if θ ∈ C x then mass θ x else 0

def level (C : Fin 3 → Set (Fin 3)) (p : ℝ) : Prop :=
  (∀ θ, cover C θ = p) ∧ IsLeast (Set.range (cover C)) p

private lemma of_constant {C : Fin 3 → Set (Fin 3)} {p : ℝ}
    (h : ∀ θ, cover C θ = p) : level C p :=
  ⟨h, ⟨0, h 0⟩, by rintro _ ⟨θ, rfl⟩; exact (h θ).ge⟩

theorem level_of_a_rule :
    (∀ θ, ∑ x, mass θ x = 1) ∧
    level (fun x => {x}) (1/2) ∧
    level (fun x => {x - 1}ᶜ) (3/4) ∧
    level (fun x => {x}ᶜ) (1/2) := by
  refine ⟨?_, of_constant ?_, of_constant ?_, of_constant ?_⟩
  all_goals
    intro θ
    fin_cases θ <;> norm_num [cover, mass, Fin.sum_univ_succ, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide]

abbrev Toss := Bool × Bool

def hear (θ : ℝ) (b : Bool) := if b then θ + 1 else θ - 1

def agree (θ : ℝ) : Set Toss := {w | hear θ w.1 = hear θ w.2}

def guess (x y : ℝ) := if x = y then x - 1 else (x + y) / 2

def right (θ : ℝ) : Set Toss := {w | guess (hear θ w.1) (hear θ w.2) = θ}

open scoped Classical in
def chance (E : Set Toss) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, if (b,c) ∈ E then (1/2 : ℝ) * (1/2) else 0

def given (E F : Set Toss) : ℝ := chance (E ∩ F) / chance F

theorem after_the_data (θ : ℝ) :
    chance (right θ) = 3/4 ∧
    chance (agree θ)ᶜ = 1/2 ∧ chance (agree θ) = 1/2 ∧
    given (right θ) (agree θ)ᶜ = 1 ∧
    given (right θ) (agree θ) ≠ 3/4 ∧
    given (right θ) (agree θ) = 1/2 := by
  have ht : θ + 1 ≠ θ - 1 := by linarith
  have mid : (θ + 1 + (θ - 1)) / 2 = θ := by ring
  have mid' : (θ - 1 + (θ + 1)) / 2 = θ := by ring
  have miss : θ - 1 - 1 ≠ θ := by linarith
  norm_num [given, chance, Fintype.sum_bool, right, agree, hear, guess,
    ht, Ne.symm ht, mid, mid', miss]

end
end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Rules
