import Arche.Lessons.Cooperation.Jury

open Finset
open Arche.Lessons.FiniteChance.Space
noncomputable section
namespace Arche.Lessons.Cooperation.Followers
open Jury

-- Step 1, from part (a) of the theorem on juries
lemma three : majority (3 / 5) 1 = 81 / 125 := by
  have a := step (3 / 5) 0
  rw [one_juror] at a
  norm_num at a
  linarith

lemma five : majority (3 / 5) 2 = 2133 / 3125 := by
  have a := step (3 / 5) 1
  rw [three] at a
  norm_num [Nat.choose] at a
  linarith

variable {Ω : Type} [Fintype Ω]

/-- The five jurors of part (b), numbered from 0: each is right with the probability 3/5, the
jurors 1 and 2 vote as juror 0 does, and the decisions of the jurors 0, 3 and 4 are independent. -/
structure Copying (μ : Law Ω) (X : Fin 5 → Ω → Bool) : Prop where
  right : ∀ i, P μ (fun ω => X i ω = true) = 3 / 5
  second : X 1 = X 0
  third : X 2 = X 0
  indep : Jurors μ (3 / 5) ![X 0, X 3, X 4]

-- Step 2. Three of five always agree, so the majority is right exactly if juror 0 is.
lemma leader {μ : Law Ω} {X : Fin 5 → Ω → Bool} (h : Copying μ X) (ω : Ω) :
    5 < 2 * #{i | X i ω = true} ↔ X 0 ω = true := by
  rw [card_filter, Fin.sum_univ_five, h.second, h.third]
  cases X 0 ω <;> cases X 3 ω <;> cases X 4 ω <;> simp

lemma dependent {μ : Law Ω} {X : Fin 5 → Ω → Bool} (h : Copying μ X) : ¬ Jurors μ (3 / 5) X := by
  intro j
  let s : Fin 5 → Bool := ![true, false, true, true, true]
  have none : P μ (fun ω => ∀ i, X i ω = s i) = 0 := by
    have no (ω : Ω) : ¬ ∀ i, X i ω = s i := fun a => by
      have b := a 0
      have c := a 1
      rw [h.second, b] at c
      simp [s] at c
    simp [P, E, no]
  rw [j.indep, prod_congr rfl fun i _ => j.single i (s i)] at none
  norm_num [Fin.prod_univ_five, s, weight] at none

/-- Such jurors exist. -/
lemma model : ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (X : Fin 5 → Ω → Bool), Copying μ X := by
  have j := outcomes_jurors (p := 3 / 5) (by norm_num) (by norm_num) (n := 3)
  refine ⟨_, _, outcomes (p := 3 / 5) (by norm_num) (by norm_num) 3,
    ![fun s => s 0, fun s => s 0, fun s => s 0, fun s => s 1, fun s => s 2], ?_, rfl, rfl, ?_⟩
  · intro i
    fin_cases i
    exacts [j.right 0, j.right 0, j.right 0, j.right 1, j.right 2]
  · convert j using 1
    ext i s
    fin_cases i <;> rfl

/-- x.comb.cooperation.followers.solution: (a) 2133/3125 for five and 81/125 for three independent
jurors; (b) 3/5 with two followers; (c) the five decisions are not independent, and already the
jurors 1 and 2 of the text are both right with the probability 3/5, not 9/25. -/
theorem solution :
    (∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (X : Fin 5 → Ω → Bool), Jurors μ (3 / 5) X →
      P μ (fun ω => 5 < 2 * #{i | X i ω = true}) = 2133 / 3125) ∧
    (∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (X : Fin 3 → Ω → Bool), Jurors μ (3 / 5) X →
      P μ (fun ω => 3 < 2 * #{i | X i ω = true}) = 81 / 125) ∧
    (∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (X : Fin 5 → Ω → Bool), Copying μ X →
      P μ (fun ω => 5 < 2 * #{i | X i ω = true}) = 3 / 5 ∧ ¬ Jurors μ (3 / 5) X ∧
      P μ (fun ω => X 0 ω = true ∧ X 1 ω = true) = 3 / 5 ∧
      P μ (fun ω => X 0 ω = true) * P μ (fun ω => X 1 ω = true) = 9 / 25) ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (X : Fin 5 → Ω → Bool), Copying μ X := by
  have c (m : ℕ) := (condorcet (p := 3 / 5) (by norm_num) (by norm_num)).1 m
  refine ⟨fun Ω _ μ X h => ((c 2).1 Ω μ X h).trans five, fun Ω _ μ X h => ((c 1).1 Ω μ X h).trans three,
    fun Ω _ μ X h => ⟨?_, dependent h, ?_, ?_⟩, model⟩
  · simp_rw [leader h]
    exact h.right 0
  · rw [h.second]
    simpa only [and_self] using h.right 0
  · rw [h.right, h.right]
    norm_num

end Arche.Lessons.Cooperation.Followers
