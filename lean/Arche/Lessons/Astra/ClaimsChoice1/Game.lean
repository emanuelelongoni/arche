import Mathlib
namespace Arche.Lessons.Astra.ClaimsChoice1.Game
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev Move := {l : List Bool // l ≠ []}
abbrev Row := ℕ → Bool
/-- A player's own previous replies are determined by the opponent's
moves (newest first). First also has an opening block. -/
abbrev Plan := List Move → Move

def bits (p : Plan) : List Move → List Bool
  | [] => []
  | a::l => bits p l ++ a.val ++ (p (a::l)).val

def Play (h : ℕ → List Move) := h 0 = [] ∧ ∀ n, ∃ a, h (n+1) = a :: h n

def Wins (lamp : Row → Bool) (goal : Bool) (s : List Bool) (p : Plan) :=
  ∀ h, Play h → ∀ row : Row, (∀ n i, ∀ hi : i < (s ++ bits p (h n)).length,
    row i = (s ++ bits p (h n))[i]) → lamp row = goal

structure Boards where
  left : List Move
  right : List Move
  next : Move

def beginPair (p : Plan) : Boards :=
  let a : Move := ⟨[true], by simp⟩
  let b : Move := ⟨false :: (p [a]).val, by simp⟩
  ⟨[a],[b],p [b]⟩

def advance (p : Plan) (b : Boards) : Boards :=
  let l := b.next :: b.left
  let r := p l :: b.right
  ⟨l,r,p r⟩

def boards (p : Plan) : ℕ → Boards
  | 0 => beginPair p
  | n+1 => advance p (boards p n)

lemma sync (p : Plan) (n : ℕ) :
    ∃ l, bits p (boards p n).left = true :: l ∧
      bits p (boards p n).right = false :: (l ++ (boards p n).next.val) := by
  induction n with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,a,b⟩ := ih
    refine ⟨l ++ (boards p n).next.val ++ (p ((boards p n).next :: (boards p n).left)).val,?_,?_⟩
    · simp [boards,advance,bits,a]
    · simp [boards,advance,bits,b]

def L (p : Plan) : ℕ → List Move
  | 0 => []
  | n+1 => (boards p n).left

def R (p : Plan) : ℕ → List Move
  | 0 => []
  | n+1 => (boards p n).right

lemma plays (p : Plan) : Play (L p) ∧ Play (R p) := by
  constructor
  · refine ⟨rfl,?_⟩
    rintro (_|n) <;> exact ⟨_,rfl⟩
  · refine ⟨rfl,?_⟩
    rintro (_|n) <;> exact ⟨_,rfl⟩

def word (s : List Bool) (p : Plan) (h : ℕ → List Move) (n : ℕ) := s ++ bits p (h n)

lemma bound (s : List Bool) (p : Plan) {h} (hh : Play h) (n) : n ≤ (word s p h n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨a,ha⟩ := hh.2 n
      have len := List.length_pos_iff.mpr a.property
      simp only [word,ha,bits,List.length_append] at *
      omega

lemma realizes (s : List Bool) (p : Plan) {h} (hh : Play h) :
    ∃ row : Row, ∀ n i, ∀ hi : i < (word s p h n).length, row i = (word s p h n)[i] := by
  have step (n : ℕ) : List.IsPrefix (word s p h n) (word s p h (n+1)) := by
    obtain ⟨a,ha⟩ := hh.2 n
    exact ⟨a.val ++ (p (a::h n)).val, by simp [word,ha,bits]⟩
  have extn {n m : ℕ} (le : n ≤ m) : List.IsPrefix (word s p h n) (word s p h m) := by
    induction m,le using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m _ ih => exact ih.trans (step m)
  refine ⟨fun i => (word s p h (i+1))[i]'(bound s p hh (i+1)),fun n i hi => ?_⟩
  rcases le_total (i+1) n with e|e
  · exact (extn e).getElem (bound s p hh (i+1))
  · exact ((extn e).getElem hi).symm

theorem certificate (lamp : Row → Bool)
    (flip : ∀ a b : Row, ∀ i, a i ≠ b i → (∀ j, j ≠ i → a j = b j) → lamp a ≠ lamp b) :
    (∀ s : Move, ∀ p, ¬ Wins lamp true s.val p) ∧ ∀ p, ¬ Wins lamp false [] p := by
  suffices loses : ∀ s p goal, ¬ Wins lamp goal s p from
    ⟨fun s p => loses s.val p true, fun p => loses [] p false⟩
  intro s p goal win
  obtain ⟨hl,hr⟩ := plays p
  obtain ⟨a,ha⟩ := realizes s p hl
  obtain ⟨b,hb⟩ := realizes s p hr
  have cmp (i : ℕ) : if i = s.length then a i ≠ b i else a i = b i := by
    obtain ⟨l,u,v⟩ := sync p i
    have wl : word s p (L p) (i+1) = s ++ true :: l := by rw [word,L,u]
    have wr : word s p (R p) (i+1) = s ++ false :: (l ++ (boards p i).next.val) := by rw [word,R,v]
    have hi : i < (word s p (L p) (i+1)).length := bound s p hl _
    have hj : i < (word s p (R p) (i+1)).length := bound s p hr _
    have e : (s ++ true :: l)[i]? = some (a i) := by
      rw [← wl,List.getElem?_eq_getElem hi,ha (i+1) i hi]
    have f : (s ++ false :: (l ++ (boards p i).next.val))[i]? = some (b i) := by
      rw [← wr,List.getElem?_eq_getElem hj,hb (i+1) i hj]
    rw [wl,List.length_append,List.length_cons] at hi
    by_cases h : i < s.length
    · rw [List.getElem?_append_left h] at e f
      rw [ite_eq_right h.ne]
      exact Option.some.inj (e.symm.trans f)
    rw [List.getElem?_append_right (le_of_not_gt h)] at e f
    split
    · next he =>
        rw [he,Nat.sub_self] at e f
        simp at e f
        simp [he,e,f]
    · next ne =>
        obtain ⟨k,hk⟩ : ∃ k, i - s.length = k+1 := ⟨i-s.length-1,by omega⟩
        rw [hk,List.getElem?_cons_succ] at e f
        rw [List.getElem?_append_left (show k < l.length by omega)] at f
        exact Option.some.inj (e.symm.trans f)
  apply flip a b s.length _ _ ((win _ hl a ha).trans (win _ hr b hb).symm)
  · simpa using cmp s.length
  · intro i hi
    simpa [hi] using cmp i

end
end Arche.Lessons.Astra.ClaimsChoice1.Game
