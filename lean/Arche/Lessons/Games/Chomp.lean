import Mathlib

namespace Arche.Lessons.Games.Chomp

abbrev Board := Finset (ℕ × ℕ)

def eat (B : Board) (p : ℕ × ℕ) := B.filter fun q => ¬ p ≤ q

def move (C B : Board) := ∃ p ∈ B, C = eat B p

lemma ends : WellFounded move := by
  apply Subrelation.wf _ (measure Finset.card).wf
  rintro _ B ⟨p,h,rfl⟩
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun sub => by simpa [eat] using sub h⟩

-- Eating the poison leaves an empty board, won by the next player.
noncomputable def win : Board → Prop :=
  ends.fix fun B rec => B = ∅ ∨ ∃ C, ∃ h : move C B, ¬ rec C h

lemma rule (B : Board) : win B ↔ B = ∅ ∨ ∃ C, move C B ∧ ¬ win C := by
  unfold win
  rw [WellFounded.fix_eq]
  constructor <;> rintro (e|⟨C,h,n⟩)
  all_goals first | exact Or.inl e | exact Or.inr ⟨C,h,n⟩

def bar (m n : ℕ) := Finset.range m ×ˢ Finset.range n

lemma corner (m n : ℕ) (h : 2 ≤ m*n) :
    (m-1,n-1) ∈ bar m n ∧ (0,0) ∈ eat (bar m n) (m-1,n-1) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m*n)
  have hn : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < m*n)
  have d : m ≠ 1 ∨ n ≠ 1 := by
    by_contra! e
    simp [e] at h
  simp [bar,eat,Prod.le_def]
  omega

lemma same (m n : ℕ) (p) (hp : p ∈ bar m n) :
    eat (eat (bar m n) (m-1,n-1)) p = eat (bar m n) p := by
  have le : p ≤ (m-1,n-1) := by
    simp [bar] at hp
    exact ⟨by omega,by omega⟩
  ext q
  simp only [eat,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun e => h.2 (le.trans e)⟩,h.2⟩⟩

/-- comb.games.chomp.proof -/
theorem cert (m n : ℕ) (h : 2 ≤ m*n) : win (bar m n) := by
  obtain ⟨e,poison⟩ := corner m n h
  by_contra lose
  have reply : win (eat (bar m n) (m-1,n-1)) := by
    by_contra no
    exact lose ((rule _).mpr (.inr ⟨_,⟨_,e,rfl⟩,no⟩))
  rcases (rule _).mp reply with empty|⟨C,⟨p,hp,rfl⟩,good⟩
  · simp [empty] at poison
  have mem := (Finset.mem_filter.mp hp).1
  rw [same m n p mem] at good
  exact lose ((rule _).mpr (.inr ⟨_,⟨p,mem,rfl⟩,good⟩))

end Arche.Lessons.Games.Chomp
