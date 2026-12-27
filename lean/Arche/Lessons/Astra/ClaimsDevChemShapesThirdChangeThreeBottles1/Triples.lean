import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Triples

abbrev I := Fin 6
abbrev S := Finset I

def act (k : I) (m : Bool) (i : I) := if m then k-i else k+i

def same (s t : S) := ∃ k m, s.image (act k m) = t
instance (s t : S) : Decidable (same s t) := by unfold same; infer_instance

/-- Read corners in increasing order and include the return across zero. -/
def gaps (s : S) : List ℕ :=
  match (List.finRange 6).filter (· ∈ s) with
  | [i,j,k] => List.insertionSort (· ≤ ·) [j.val-i.val, k.val-j.val, 6+i.val-k.val]
  | _ => []

def rep : Fin 3 → S := ![{0,1,2},{0,1,3},{0,2,4}]

def gapList : Fin 3 → List ℕ := ![[1,1,4],[1,2,3],[2,2,2]]

/-- A distance d pair can be oriented so that a step of d goes from i to j.
The third vertex is the new substitution. -/
def fromPair (s : S) (d : I) := ∃ i : I, i ∈ s ∧ i+d ∈ s
instance (s : S) (d : I) : Decidable (fromPair s d) := by unfold fromPair; infer_instance

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

lemma table : ∀ s : S, s.card = 3 → ∀ i : Fin 3, same (rep i) s ↔ gaps s = gapList i := by
  decide +kernel

lemma extensions : ∀ s : S, s.card = 3 →
    (gaps s = [1,1,4] ∧ fromPair s 1 ∧ fromPair s 2 ∧ ¬ fromPair s 3) ∨
    (gaps s = [1,2,3] ∧ fromPair s 1 ∧ fromPair s 2 ∧ fromPair s 3) ∨
    (gaps s = [2,2,2] ∧ ¬ fromPair s 1 ∧ fromPair s 2 ∧ ¬ fromPair s 3) := by
  decide +kernel
