import Mathlib

namespace Arche.Lessons.Astra.ChemShapes1.ThirdChange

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

lemma orbits : ∀ s : S, s.card = 3 → ∀ t : S, t.card = 3 → (same s t ↔ gaps s = gaps t) := by
  decide +kernel

lemma insertions : ∀ i : I, ∀ d : I, 1 ≤ d → d ≤ 3 → ∀ j : Fin 3,
    (∃ k : I, k ≠ i ∧ k ≠ i+d ∧ gaps {i,i+d,k} = gapList j) ↔
      (j = 0 ∧ d ≠ 3) ∨ j = 1 ∨ (j = 2 ∧ d = 2) := by
  decide +kernel

def TripleClaim : Prop :=
    (∀ s : S, s.card = 3 → ∀ t : S, t.card = 3 → (same s t ↔ gaps s = gaps t)) ∧
    (∀ i : Fin 3, (rep i).card = 3 ∧ gaps (rep i) = gapList i) ∧
    (∀ s : S, s.card = 3 → ∃! i : Fin 3, same (rep i) s) ∧
    (∀ s : S, s.card = 3 →
      (gaps s = [1,1,4] ∧ fromPair s 1 ∧ fromPair s 2 ∧ ¬ fromPair s 3) ∨
      (gaps s = [1,2,3] ∧ fromPair s 1 ∧ fromPair s 2 ∧ fromPair s 3) ∨
      (gaps s = [2,2,2] ∧ ¬ fromPair s 1 ∧ fromPair s 2 ∧ ¬ fromPair s 3)) ∧
    (∀ i d : I, 1 ≤ d → d ≤ 3 → ∀ j : Fin 3,
      (∃ k : I, k ≠ i ∧ k ≠ i+d ∧ gaps {i,i+d,k} = gapList j) ↔
        (j = 0 ∧ d ≠ 3) ∨ j = 1 ∨ (j = 2 ∧ d = 2))

lemma triples : TripleClaim := by
  refine ⟨orbits,by decide,?_,extensions,insertions⟩
  intro s hs
  have hi : Function.Injective gapList := by
    exact fun i j => (by decide : ∀ i j, gapList i = gapList j → i = j) i j
  obtain ⟨i,h⟩ : ∃ i, gaps s = gapList i := by
    rcases extensions s hs with e|e|e
    · exact ⟨0,e.1⟩
    · exact ⟨1,e.1⟩
    · exact ⟨2,e.1⟩
  exact ⟨i,(table s hs i).mpr h,fun j hj => hi (((table s hs j).mp hj).symm.trans h)⟩


def move (g : I × Bool) (i : I) := act g.1 g.2 i

-- Represent each unordered pair just once, with the smaller index first.
def pairs := (Finset.univ : Finset (I × I)).filter fun p => p.1 < p.2

def gap (a b : I) := min (b-a).val (a-b).val

def related (a b c d : I) := ∃ g : I × Bool,
    (move g a = c ∧ move g b = d) ∨ (move g a = d ∧ move g b = c)

def PairClaim : Prop :=
    Fintype.card (I × Bool) = 12 ∧
    (∀ g h, (∀ i, move g i = move h i) → g = h) ∧
    (∀ g, ∀ i j, move g i = move g j → i = j) ∧
    pairs.card = 15 ∧
    pairs.image (fun p => gap p.1 p.2) = {1,2,3} ∧
    ∀ a b c d : I, a ≠ b → c ≠ d →
      (related a b c d ↔ gap a b = gap c d)

lemma pairProof : PairClaim := by
  unfold PairClaim related
  decide +kernel

/-- Numbering starts at zero, so the mirrors written as 3-i, 4-i, 5-i,
2-i in the reading are here 1-i, 2-i, 3-i, 0-i. -/
def stabilizer (a b : I) := Finset.univ.filter fun g : I × Bool =>
  ({a,b} : S).image (move g) = {a,b}

def Stabilizers : Prop :=
  stabilizer 0 1 = {(0,false),(1,true)} ∧
  stabilizer 0 2 = {(0,false),(2,true)} ∧
  stabilizer 0 3 = {(0,false),(3,false),(3,true),(0,true)} ∧
  move (1,true) 2 = 5 ∧ move (1,true) 3 = 4 ∧
  move (2,true) 1 = 1 ∧ move (2,true) 4 = 4 ∧ move (2,true) 3 = 5 ∧
  move (3,false) 1 = 4 ∧ move (3,true) 1 = 2 ∧ move (0,true) 1 = 5

lemma stabilizers : Stabilizers := by
  unfold Stabilizers
  decide +kernel

def free (a b : I) : S := ({a,b} : S)ᶜ

/-- With a distinct third label the original pair must be kept setwise. -/
def marked (a b x y : I) : Prop := ∃ g ∈ stabilizer a b, move g x = y
instance (a b x y : I) : Decidable (marked a b x y) := by unfold marked; infer_instance

def markedClass (a b x : I) : S := (stabilizer a b).image fun g => move g x

lemma classKey : ∀ a b : I, a ≠ b → ∀ x ∈ free a b, ∀ y ∈ free a b,
    (marked a b x y ↔ markedClass a b x = markedClass a b y) ∧
    (marked a b x y ↔ gaps {a,b,x} = gaps {a,b,y}) := by
  decide +kernel

def number (d : ℕ) := if d = 1 then 2 else if d = 2 then 3 else 1

def Counts : Prop := ∀ a b : I, a ≠ b →
  ((free a b).image (markedClass a b)).card = number (gap a b) ∧
  ((free a b).image (fun x => gaps {a,b,x})).card = number (gap a b) ∧
  ∀ x ∈ free a b, ∀ y ∈ free a b,
    (marked a b x y ↔ markedClass a b x = markedClass a b y) ∧
    (marked a b x y ↔ same {a,b,x} {a,b,y})

lemma counts : Counts := by
  have size : ∀ a b : I, a ≠ b →
      ((free a b).image (markedClass a b)).card = number (gap a b) ∧
      ((free a b).image (fun x => gaps {a,b,x})).card = number (gap a b) := by
    decide +kernel
  have three : ∀ a b : I, a ≠ b → ∀ x ∈ free a b, ({a,b,x} : S).card = 3 := by
    decide +kernel
  intro a b ne
  refine ⟨(size a b ne).1,(size a b ne).2,?_⟩
  intro x hx y hy
  rw [orbits _ (three a b ne x hx) _ (three a b ne y hy)]
  exact classKey a b ne x hx y hy

theorem certificate : PairClaim ∧ TripleClaim ∧ Stabilizers ∧ Counts :=
  ⟨pairProof,triples,stabilizers,counts⟩

end Arche.Lessons.Astra.ChemShapes1.ThirdChange
