import Arche.Developments.AllAround.Claim6

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessAxiomsAllAround1.Strip

open Arche.Developments.AllAround.Claim6
open Arche.Lessons.First.W4Topology.Neighbourhoods

def localFourth (S : ℤ → Set ℤ) (n : ℤ) (N : Set ℤ) : Prop :=
  ∃ M ∈ containing S n, ∀ m ∈ M, N ∈ containing S m

def paired (n : ℤ) : Set ℤ := if n % 2 = 0 then {n, n+1} else {n-1, n}
def forward (n : ℤ) : Set ℤ := {n, n+1}
def triple (n : ℤ) : Set ℤ := {n-1, n, n+1}

lemma samePair (n m : ℤ) (hm : m ∈ paired n) : paired m = paired n := by
  ext k
  unfold paired at *
  split_ifs at * <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at * <;> omega

lemma fails (S : ℤ → Set ℤ) (h1 : 1 ∈ S 0) (h2 : 2 ∈ S 1) (out : 2 ∉ S 0) :
    S 0 ∈ containing S 0 ∧ ¬ localFourth S 0 (S 0) := by
  refine ⟨self_containing _ _, ?_⟩
  rintro ⟨M, hM, h⟩
  exact out (h 1 (hM h1) h2)

theorem certificate :
    (∀ S : ℤ → Set ℤ, ∀ N n, localFourth S n N ↔
      {m | N ∈ containing S m} ∈ containing S n) ∧
    (ThreeRules (containing paired) ∧ FourthRule (containing paired)) ∧
    (forward 0 ∈ containing forward 0 ∧ ¬ localFourth forward 0 (forward 0)) ∧
    (triple 0 ∈ containing triple 0 ∧ ¬ localFourth triple 0 (triple 0)) := by
  refine ⟨?_, ⟨threeRules_containing ?_, (fourthRule_containing _).mpr ?_⟩,
    fails forward (by simp [forward]) (by simp [forward]) (by norm_num [forward]),
    fails triple (by simp [triple]) (by simp [triple]) (by norm_num [triple])⟩
  · intro S N n
    constructor
    · rintro ⟨M, hM, h⟩ m hm
      exact h m (hM hm)
    · exact fun h => ⟨_, h, fun _ hm => hm⟩
  · intro n
    unfold paired
    split <;> simp
  · exact fun n m hm => (samePair n m hm).subset

end Arche.Lessons.Astra.ClaimsDevTopNearnessAxiomsAllAround1.Strip
