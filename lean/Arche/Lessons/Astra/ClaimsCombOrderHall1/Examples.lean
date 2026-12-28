import Mathlib

namespace Arche.Lessons.Astra.ClaimsCombOrderHall1.Examples
noncomputable section

open Finset
def Plan {n : ℕ} (N : Fin n → Finset ℕ) (f : Fin n → ℕ) :=
  Function.Injective f ∧ ∀ i, f i ∈ N i

def first : Fin 3 → Finset ℕ := ![{1,2},{2,3},{1,3}]
def second : Fin 4 → Finset ℕ := ![{1,2},{1,2},{1,2},{3,4,5}]
def third : Fin 4 → Finset ℕ := ![{1},{1,2},{1,2,3},{1,2,3,4}]
def fourth : Fin 5 → Finset ℕ := ![{1,2},{3,4},{1,3},{2,4},{1,4}]

lemma short {n : ℕ} (N : Fin n → Finset ℕ) (S : Finset (Fin n))
    (h : (S.biUnion N).card < S.card) : ¬ ∃ f, Plan N f := by
  rintro ⟨f,inj,mem⟩
  exact h.not_ge (card_le_card_of_injOn f
    (fun i hi => mem_biUnion.mpr ⟨i,hi,mem i⟩) inj.injOn)

theorem lists :
    Plan first ![1,2,3] ∧ (¬ ∃ f, Plan second f) ∧
    Plan third ![1,2,3,4] ∧ (¬ ∃ f, Plan fourth f) := by
  refine ⟨?_,short second {0,1,2} (by decide),?_,short fourth univ (by decide)⟩
  all_goals
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide

def wants : Fin 4 → Finset ℕ := ![{1},{1,2},{2,3},{3,4}]
def before : Fin 4 → Option ℕ := ![none,some 1,some 2,some 3]
def changed (f : Fin 4 → ℕ) :=
  (univ.filter fun i => (before i).isSome ∧ before i ≠ some (f i)).card

theorem chain :
    Plan wants ![1,2,3,4] ∧ ∀ f, Plan wants f → f = ![1,2,3,4] ∧ changed f = 3 := by
  constructor
  · constructor
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    intro i; fin_cases i <;> decide
  rintro f ⟨inj,mem⟩
  have p : f 0 = 1 := by simpa [wants] using mem 0
  have q : f 1 = 2 := by
    have ne : f 1 ≠ 1 := by simpa only [p] using inj.ne (by decide : (1 : Fin 4) ≠ 0)
    simpa [wants,ne] using mem 1
  have r : f 2 = 3 := by
    have ne : f 2 ≠ 2 := by simpa only [q] using inj.ne (by decide : (2 : Fin 4) ≠ 1)
    simpa [wants,ne] using mem 2
  have s : f 3 = 4 := by
    have ne : f 3 ≠ 3 := by simpa only [r] using inj.ne (by decide : (3 : Fin 4) ≠ 2)
    simpa [wants,ne] using mem 3
  have eq : f = ![1,2,3,4] := by funext i; fin_cases i <;> simp [p,q,r,s]
  exact ⟨eq,by rw [eq]; decide⟩
end
end Arche.Lessons.Astra.ClaimsCombOrderHall1.Examples
