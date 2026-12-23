import Arche.Lessons.Games.Shared

namespace Arche.Lessons.Games.BanachMazur
open OpenGames Shared Set

variable {X : Type*} [TopologicalSpace X]

/-- The set in which the `n`-th move must lie: `X` for `n = 0`, and otherwise the move before. -/
def before (x : Play (Set X)) : ℕ → Set X
  | 0 => univ
  | n+1 => x n

/-- Each move is a nonempty open set inside the move before it. The moves number `0, 2, 4, …` are
`U₁, U₂, U₃, …`, and the moves number `1, 3, 5, …` are `V₁, V₂, V₃, …`. -/
def rule : Rule (Set X) := fun n x => IsOpen (x n) ∧ (x n).Nonempty ∧ x n ⊆ before x n

/-- The plays that the second player wins: `⋂ Vₙ` contains no point of `A`. -/
def secondWins (A : Set X) : Set (Play (Set X)) := {x | (⋂ n, x (2*n+1)) ∩ A = ∅}

/-- A countable union of sets whose closures contain no nonempty open set. -/
def Meagre (A : Set X) : Prop :=
  ∃ N : ℕ → Set X, (∀ n, ∀ U, IsOpen U → U ⊆ closure (N n) → U = ∅) ∧ A = ⋃ n, N n

omit [TopologicalSpace X] in
lemma before_hist (x : Play (Set X)) {n k : ℕ} (h : k ≤ n) :
    before (fill univ (hist x n)) k = before x k := by
  cases k with
  | zero => rfl
  | succ k => exact fill_hist _ x h

/-- The second player removes the closure of the `n`-th set from the last move. -/
def remove (N : ℕ → Set X) : Strategy (Set X) := fun n u =>
  before (fill univ u) n \ closure (N (n/2))

/-- Step 1. The strategy `Vₙ = Uₙ \ closure Aₙ` wins. -/
lemma step1 {N : ℕ → Set X} (hN : ∀ n, ∀ U, IsOpen U → U ⊆ closure (N n) → U = ∅) :
    Winning rule 1 (secondWins (⋃ n, N n)) (remove N) := by
  constructor
  · intro x n hn old f
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    obtain ⟨op,ne,-⟩ := old (2*k) (by omega)
    have e := f _ le_rfl hn
    rw [remove,before_hist x le_rfl,show (2*k+1)/2 = k by omega] at e
    refine ⟨?_,?_,?_⟩
    · rw [e]
      exact IsOpen.sdiff op isClosed_closure
    · rw [e]
      by_contra h
      exact ne.ne_empty (hN k _ op (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)))
    · rw [e]
      exact sdiff_subset
  intro x _ f
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hz,hA⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hA
  have h := mem_iInter.mp hz k
  rw [f (2*k+1) (Nat.zero_le _) (by omega),remove,show (2*k+1)/2 = k by omega] at h
  exact h.2 (subset_closure hk)

end Arche.Lessons.Games.BanachMazur
