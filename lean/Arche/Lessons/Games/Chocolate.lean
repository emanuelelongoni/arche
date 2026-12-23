import Mathlib

namespace Arche.Lessons.Games.Chocolate

-- Coordinates count internal grid lines, so both dimensions are positive.
abbrev Rect := ℕ × ℕ
abbrev Board := List Rect

def area (p : Rect) := (p.1+1)*(p.2+1)

inductive Cut : Rect → Rect → Rect → Prop
  | vertical (a b n : ℕ) : Cut (a+b+1,n) (a,n) (b,n)
  | horizontal (m a b : ℕ) : Cut (m,a+b+1) (m,a) (m,b)

inductive Move : Board → Board → Prop
  | here {p q r t} : Cut p q r → Move (q::r::t) (p::t)
  | later {p t s} : Move s t → Move (p::s) (p::t)

def pieces (B : Board) := (B.map area).sum

lemma count {B C : Board} (h : Move C B) :
    C.length = B.length+1 ∧ pieces C = pieces B := by
  induction h with
  | here c =>
    cases c <;> simp [pieces,area] <;> ring
  | later _ ih =>
    simp [pieces] at ih ⊢
    exact ih

lemma bound (B : Board) : B.length ≤ pieces B := by
  induction B with
  | nil => simp
  | cons p t ih =>
    have pos : 0 < area p := by unfold area; positivity
    change t.length + 1 ≤ area p + pieces t
    omega

lemma terminal (B : Board) (h : ¬ ∃ C, Move C B) : B.length = pieces B := by
  induction B with
  | nil => rfl
  | cons p t ih =>
    have rest := ih (fun ⟨C,c⟩ => h ⟨_,.later c⟩)
    rcases p with ⟨_|a,_|b⟩
    · change t.length+1 = 1 + pieces t
      omega
    · exact (h ⟨_,.here (.horizontal 0 b 0)⟩).elim
    · exact (h ⟨_,.here (.vertical a 0 0)⟩).elim
    · exact (h ⟨_,.here (.vertical a 0 (b+1))⟩).elim

def leftOver (B : Board) := pieces B - B.length

lemma decreases {B C : Board} (h : Move C B) : leftOver B = leftOver C + 1 := by
  obtain ⟨l,a⟩ := count h
  have := bound C
  unfold leftOver
  omega

lemma ends : WellFounded Move := by
  apply Subrelation.wf _ (measure leftOver).wf
  intro C B h
  change leftOver C < leftOver B
  rw [decreases h]
  omega

inductive Play : Board → ℕ → Prop
  | stop {B} : (¬ ∃ C, Move C B) → Play B 0
  | step {B C k} : Move C B → Play C k → Play B (k+1)

lemma duration {B k} (h : Play B k) : k = leftOver B := by
  induction h with
  | stop h => simp [leftOver,terminal _ h]
  | step m _ ih => rw [decreases m,ih]

lemma existsPlay (B : Board) : ∃ k, Play B k := by
  induction B using ends.induction with
  | h B ih =>
    by_cases c : ∃ C, Move C B
    · obtain ⟨C,m⟩ := c
      obtain ⟨k,p⟩ := ih C m
      exact ⟨_,.step m p⟩
    · exact ⟨_,.stop c⟩

-- The first player moves on odd turns, the second on even turns.
def start (m n : ℕ) : Board := [(m-1,n-1)]

/-- x.comb.games.chocolate.solution -/
theorem cert (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Play (start m n) (m*n-1) ∧ ∀ k, Play (start m n) k →
    k = m*n-1 ∧ (Odd k ↔ Even (m*n)) ∧ (Even k ↔ Odd (m*n)) := by
  have e : leftOver (start m n) = m*n-1 := by
    simp [leftOver,pieces,start,area,Nat.sub_add_cancel hm,Nat.sub_add_cancel hn]
  obtain ⟨k,p⟩ := existsPlay (start m n)
  refine ⟨(duration p |>.trans e) ▸ p,?_⟩
  intro j q
  have d := (duration q).trans e
  have := Nat.mul_pos hm hn
  simp only [Nat.odd_iff,Nat.even_iff]
  omega

end Arche.Lessons.Games.Chocolate
