import Arche.Lessons.Astra.ChemShapes1.Octahedron

namespace Arche.Lessons.Astra.ChemShapes1.Clamps
open Octahedron
abbrev Pairing := V → V

def matching (m : Pairing) : Prop := ∀ i, m i ≠ i ∧ m (m i) = i

/-- On both the octahedron and the hexagon, opposite indices are
three steps apart. Order by the partner of the first corner. -/
def eight : Fin 8 → Pairing :=
  ![![1,0,3,2,5,4], ![1,0,4,5,2,3], ![2,3,0,1,5,4], ![2,5,0,4,3,1],
    ![4,2,1,5,0,3], ![4,5,3,2,0,1], ![5,2,1,4,3,0], ![5,3,4,1,2,0]]

/-- In the prism, consecutive indices are side diagonals, and
opposite indices are joined vertically. -/
def four : Fin 4 → Pairing :=
  ![![3,4,5,0,1,2], ![3,5,4,0,2,1], ![2,4,0,5,1,3], ![4,3,5,1,0,2]]

def allowed (prism : Bool) (m : Pairing) : Prop :=
  matching m ∧ ∀ i, if prism then m i ≠ i+1 ∧ m i ≠ i-1 else m i ≠ i+3

set_option maxHeartbeats 2000000 in
private theorem exhaustive (m : Pairing) (h : matching m) :
    ((∀ i, m i ≠ i+3) → (∃ j, m = eight j)) ∧
    ((∀ i, m i ≠ i+1 ∧ m i ≠ i-1) → (∃ j, m = four j)) := by
  have mutual (i j : V) : m i = j ↔ m j = i := by
    constructor <;> rintro rfl <;> exact (h _).2
  have check :
      ∀ a : V, a ≠ 0 →
      ∀ b : V, b ≠ 1 → (b = 0 ↔ a = 1) →
      ∀ c : V, c ≠ 2 → (c = 0 ↔ a = 2) → (c = 1 ↔ b = 2) →
      ∀ d : V, d ≠ 3 → (d = 0 ↔ a = 3) → (d = 1 ↔ b = 3) → (d = 2 ↔ c = 3) →
      ∀ e : V, e ≠ 4 → (e = 0 ↔ a = 4) → (e = 1 ↔ b = 4) → (e = 2 ↔ c = 4) → (e = 3 ↔ d = 4) →
      ∀ f : V, f ≠ 5 → (f = 0 ↔ a = 5) → (f = 1 ↔ b = 5) → (f = 2 ↔ c = 5) → (f = 3 ↔ d = 5) → (f = 4 ↔ e = 5) →
      let q : V → V := ![a,b,c,d,e,f]
      ((∀ i, q i ≠ i+3) → (∃ j, ∀ i, q i = eight j i)) ∧
      ((∀ i, q i ≠ i+1 ∧ q i ≠ i-1) → (∃ j, ∀ i, q i = four j i)) := by decide
  have t := check
    (m 0) (h 0).1
    (m 1) (h 1).1 (mutual 1 0)
    (m 2) (h 2).1 (mutual 2 0) (mutual 2 1)
    (m 3) (h 3).1 (mutual 3 0) (mutual 3 1) (mutual 3 2)
    (m 4) (h 4).1 (mutual 4 0) (mutual 4 1) (mutual 4 2) (mutual 4 3)
    (m 5) (h 5).1 (mutual 5 0) (mutual 5 1) (mutual 5 2) (mutual 5 3) (mutual 5 4)
  have eq : ![m 0,m 1,m 2,m 3,m 4,m 5] = m := by funext i; fin_cases i <;> rfl
  rw [eq] at t
  constructor
  · intro ok
    obtain ⟨j,e⟩ := t.1 ok
    exact ⟨j,funext e⟩
  · intro ok
    obtain ⟨j,e⟩ := t.2 ok
    exact ⟨j,funext e⟩

/-- Transport of unordered clamps, expressed as conjugacy of the
partner functions. -/
abbrev moves (f : V → V) (m n : Pairing) := ∀ i, f (m i) = n (f i)

def third : G := (2,true,false,false)
def half : G := (3,true,true,false)
def fixes : V → G :=
  ![(0,true,true,true),(1,false,false,true),third,half,(4,false,false,false),(5,false,true,true)]

def hand : Fin 8 → Bool := ![false,true,true,false,false,true,true,false]

/-- Three-cycle and transposition of the clamps, generating all six
symmetries of the reference placement. -/
def Six : Prop :=
  (∀ i, act third i = ![2,3,4,5,0,1] i ∧ act half i = ![1,0,5,4,3,2] i) ∧
  (∀ i, act (fixes 1) i = act third (act third i) ∧
    act (fixes 4) i = act third (act third (act half i)) ∧
    act (fixes 5) i = act third (act half i)) ∧
  (∀ i, turn (fixes i) ∧ (fixes i).1 = i) ∧
  (∀ g, moves (act g) (eight 0) (eight 0) ↔ ∃ i, g = fixes i)

def OnOct : Prop :=
  Six ∧
  (∀ i j, (∀ v, eight i v = eight j v) → i = j) ∧
  (∀ i, ∃ g : G, moves (act g) (eight 0) (eight i)) ∧
  moves (act (0,true,true,false)) (eight 0) (eight 1) ∧
  (∀ i, ∃! b : Bool, ∃ g : G, turn g ∧
      moves (act g) (eight (if b then 1 else 0)) (eight i)) ∧
  (∀ i, ∀ g : G, moves (act g) (eight i) (eight i) → turn g)

set_option maxHeartbeats 3000000 in
private theorem oct : OnOct := by
  unfold OnOct Six
  simp only [ExistsUnique]
  decide

abbrev shift (k i : V) := k+i
abbrev flip (k i : V) := k-i

def OnHex : Prop :=
  (∀ i, ∃! b : Bool, ∃ k, moves (shift k) (eight (if b then 1 else 0)) (eight i) ∨
    moves (flip k) (eight (if b then 1 else 0)) (eight i)) ∧
  (∀ i, (∀ j, eight i j = j+1 ∨ eight i j = j-1) ↔
      ∃ k, moves (shift k) (eight 0) (eight i))

def OnPrism : Prop :=
  (∀ i j, (∀ v, four i v = four j v) → i = j) ∧
  (∀ i, ∃! b : Bool, ∃ k : V,
    (k.val % 2 = 0 ∧ moves (shift k) (four (if b then 1 else 0)) (four i)) ∨
    (k.val % 2 = 1 ∧ moves (flip k) (four (if b then 1 else 0)) (four i))) ∧
  (∀ i, ∃ j, four i j = j+3 ∧ moves (flip (j+j)) (four i) (four i) ∧
    (j+j).val % 2 = 0)

theorem certificate :
    (∀ m, allowed false m ↔ ∃ i, m = eight i) ∧
    (∀ m, allowed true m ↔ ∃ i, m = four i) ∧
    OnOct ∧ OnHex ∧ OnPrism := by
  refine ⟨?_,?_,oct,?_,?_⟩
  · intro m
    constructor
    · exact fun h => (exhaustive m h.1).1 h.2
    · rintro ⟨i,rfl⟩
      revert i
      unfold allowed matching
      decide
  · intro m
    constructor
    · exact fun h => (exhaustive m h.1).2 h.2
    · rintro ⟨i,rfl⟩
      revert i
      unfold allowed matching
      decide
  · unfold OnHex
    simp only [ExistsUnique]
    decide
  · unfold OnPrism
    simp only [ExistsUnique]
    decide

end Arche.Lessons.Astra.ChemShapes1.Clamps
