import Mathlib

namespace Arche.Lessons.Astra.ChemShapes3.Nitro
abbrev Site := Fin 6
abbrev Pattern := Finset Site

def move (g : Site × Bool) (i : Site) :=
  if g.2 then g.1 - i else g.1 + i

def stabilizer (x : Pattern) : Finset (Site × Bool) :=
  Finset.univ.filter fun g => x.image (move g) = x

def forms (x : Pattern) : Finset Pattern :=
  (Finset.univ \ x).image fun y => (stabilizer x).image fun g => move g y

def counts (a b c : Pattern) :=
  ((forms a).card, (forms b).card, (forms c).card)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem pairs : counts {1,2} {1,3} {1,4} = (2,3,1) := by decide

theorem triples : counts {1,2,3} {1,2,4} {1,3,5} = (2,3,1) := by decide

def orbit (x : Pattern) : Finset Pattern :=
  (Finset.univ : Finset (Site × Bool)).image fun g => x.image (move g)

def partitioned (n : ℕ) (a b c : Pattern) : Prop :=
  (Finset.univ.powersetCard n : Finset Pattern) = orbit a ∪ orbit b ∪ orbit c ∧
  orbit a ∩ orbit b = ∅ ∧ orbit a ∩ orbit c = ∅ ∧ orbit b ∩ orbit c = ∅

def total (a b c : Pattern) := (forms a).card + (forms b).card + (forms c).card

theorem nitro :
    partitioned 2 {1,2} {1,3} {1,4} ∧
    counts {1,2} {1,3} {1,4} = (2,3,1) ∧ total {1,2} {1,3} {1,4} = 6 ∧
    partitioned 3 {1,2,3} {1,2,4} {1,3,5} ∧
    counts {1,2,3} {1,2,4} {1,3,5} = (2,3,1) ∧ total {1,2,3} {1,2,4} {1,3,5} = 6 := by
  refine ⟨?_, pairs, ?_, ?_, triples, ?_⟩
  all_goals
    simp only [partitioned, total]
    decide

end Arche.Lessons.Astra.ChemShapes3.Nitro
