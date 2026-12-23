import Arche.Lessons.Games.Shared

namespace Arche.Lessons.Games.IntervalGame
open OpenGames Shared Set Filter
open scoped Topology

/-- `a₀ = 0`, and `a₁, a₂, …` are the moves of the first player. -/
def lo (x : Play ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => x (2*k)

/-- `b₀ = 1`, and `b₁, b₂, …` are the moves of the second player. -/
def hi (x : Play ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => x (2*k+1)

/-- The first player chooses `a (k+1)` between `a k` and `b k`, the second one `b (k+1)` between
`a (k+1)` and `b k`. -/
def rule : Rule ℝ := fun n x =>
  if n%2 = 0 then lo x (n/2) < x n ∧ x n < hi x (n/2)
  else lo x (n/2+1) < x n ∧ x n < hi x (n/2)

/-- The plays that the first player wins: `lim aₙ ∈ A`. -/
def firstWins (A : Set ℝ) : Set (Play ℝ) := {x | ∃ l ∈ A, Tendsto (lo x) atTop (𝓝 l)}

lemma rules {x : Play ℝ} {n : ℕ} (h : ∀ k < 2*n, rule k x) {k : ℕ} (hk : k < n) :
    lo x k < lo x (k+1) ∧ lo x (k+1) < hi x (k+1) ∧ hi x (k+1) < hi x k := by
  have a := h (2*k) (by omega)
  have b := h (2*k+1) (by omega)
  simp only [rule,show 2*k%2 = 0 by omega,show 2*k/2 = k by omega,ite_true] at a
  simp only [rule,show (2*k+1)%2 = 1 by omega,show (2*k+1)/2 = k by omega,one_ne_zero,
    ite_false] at b
  exact ⟨a.1,b.1,b.2⟩

lemma gap {x : Play ℝ} {n : ℕ} (h : ∀ k < 2*n, rule k x) : lo x n < hi x n := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact (rules h (Nat.lt_succ_self n)).2.1

/-- In a play by the rules the limit of the `aₙ` exists and lies strictly between all bounds. -/
lemma limit {x : Play ℝ} (h : ∀ k, rule k x) :
    ∃ l, Tendsto (lo x) atTop (𝓝 l) ∧ ∀ n, lo x n < l ∧ l < hi x n := by
  have r (k : ℕ) := rules (n := k+1) (fun j _ => h j) (Nat.lt_succ_self k)
  have up : StrictMono (lo x) := strictMono_nat_of_lt_succ fun k => (r k).1
  have down : StrictAnti (hi x) := strictAnti_nat_of_succ_lt fun k => (r k).2.2
  have cross (i j : ℕ) : lo x i < hi x j :=
    (up.monotone (le_max_left i j)).trans_lt
      ((gap fun k _ => h k).trans_le (down.antitone (le_max_right i j)))
  have bdd : BddAbove (range (lo x)) := ⟨1,by rintro _ ⟨i,rfl⟩; exact (cross i 0).le⟩
  have t := tendsto_atTop_ciSup up.monotone bdd
  refine ⟨_,t,fun n => ⟨(up (Nat.lt_succ_self n)).trans_le (le_ciSup bdd _),?_⟩⟩
  exact (ciSup_le fun i => (cross i (n+1)).le).trans_lt (down (Nat.lt_succ_self n))

/-- The answer of the second player: the `n`-th number of the set, if this is allowed. -/
noncomputable def exclude (S : ℕ → ℝ) : Strategy ℝ := fun n u =>
  let a := lo (fill 0 u) (n/2+1)
  let b := hi (fill 0 u) (n/2)
  if a < S (n/2) ∧ S (n/2) < b then S (n/2) else (a+b)/2

lemma lo_fill (x : Play ℝ) {n k : ℕ} (h : 2*k < n+2) : lo (fill 0 (hist x n)) k = lo x k := by
  cases k with
  | zero => rfl
  | succ k => exact fill_hist 0 x (by omega)

lemma hi_fill (x : Play ℝ) {n k : ℕ} (h : 2*k < n+1) : hi (fill 0 (hist x n)) k = hi x k := by
  cases k with
  | zero => rfl
  | succ k => exact fill_hist 0 x (by omega)

lemma exclude_eq (S : ℕ → ℝ) (x : Play ℝ) (k : ℕ) : exclude S (2*k+1) (hist x (2*k+1)) =
    if lo x (k+1) < S k ∧ S k < hi x k then S k else (lo x (k+1) + hi x k)/2 := by
  simp only [exclude,show (2*k+1)/2 = k by omega]
  rw [lo_fill x (by omega),hi_fill x (by omega)]

/-- Step 1. The strategy wins against every set of terms of the sequence `S`. -/
lemma step1 (S : ℕ → ℝ) {A : Set ℝ} (hA : A ⊆ range S) :
    Winning rule 1 (firstWins A)ᶜ (exclude S) := by
  constructor
  · intro x n hn old f
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    have a := old (2*k) (by omega)
    simp only [rule,show 2*k%2 = 0 by omega,show 2*k/2 = k by omega,ite_true] at a
    have a : lo x (k+1) < hi x k := a.2
    simp only [rule,hn,show (2*k+1)/2 = k by omega,one_ne_zero,ite_false]
    rw [f _ le_rfl hn,exclude_eq]
    split_ifs with h
    · exact h
    · constructor <;> linarith
  rintro x ok f ⟨l,hl,t⟩
  obtain ⟨m,tm,between⟩ := limit ok
  obtain rfl := tendsto_nhds_unique t tm
  obtain ⟨k,rfl⟩ := hA hl
  have b : hi x (k+1) = _ := f (2*k+1) (Nat.zero_le _) (by omega)
  rw [exclude_eq,ite_eq_left ⟨(between (k+1)).1,(between k).2⟩] at b
  exact (between (k+1)).2.ne b.symm

/-- The first player may play the midpoint. -/
noncomputable def middle : Strategy ℝ := fun n u =>
  (lo (fill 0 u) (n/2) + hi (fill 0 u) (n/2))/2

/-- For `A = [0,1]` the first player always wins. -/
lemma always : Winning rule 0 (firstWins (Icc 0 1)) middle := by
  constructor
  · intro x n hn old f
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
    have g := gap old
    simp only [rule,hn,show 2*k/2 = k by omega,ite_true]
    rw [f _ le_rfl hn]
    simp only [middle,show 2*k/2 = k by omega]
    rw [lo_fill x (by omega),hi_fill x (by omega)]
    constructor <;> linarith
  intro x ok _
  obtain ⟨l,t,b⟩ := limit ok
  exact ⟨l,⟨(b 0).1.le,(b 0).2.le⟩,t⟩

/-- `x.logic.games.uncountable.solution`. In each play by the rules the limit exists and lies in
`[0,1]`; if `A ⊆ [0,1]` is countable, the second player has a winning strategy; and `[0,1]` is not
countable, since the first player always wins for `A = [0,1]`. -/
theorem uncountable :
    (∀ x, (∀ n, rule n x) → ∃ l ∈ Icc (0:ℝ) 1, Tendsto (lo x) atTop (𝓝 l)) ∧
    (∀ A ⊆ Icc (0:ℝ) 1, A.Countable → ∃ s, Winning rule 1 (firstWins A)ᶜ s) ∧
    ¬ (Icc (0:ℝ) 1).Countable := by
  have strategy (A : Set ℝ) (hc : A.Countable) : ∃ s, Winning rule 1 (firstWins A)ᶜ s := by
    obtain ⟨S,hS⟩ := countable_iff_exists_subset_range.mp hc
    exact ⟨exclude S,step1 S hS⟩
  refine ⟨fun x ok => ?_,fun A _ => strategy A,fun hc => ?_⟩
  · obtain ⟨l,t,b⟩ := limit ok
    exact ⟨l,⟨(b 0).1.le,(b 0).2.le⟩,t⟩
  obtain ⟨s,hs⟩ := strategy _ hc
  obtain ⟨x,_,win,lose⟩ := not_both always hs
  exact lose win

end Arche.Lessons.Games.IntervalGame
