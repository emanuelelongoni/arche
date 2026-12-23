import Mathlib

namespace Arche.Lessons.Games.Kayles

variable {X : Type*} {M : X → X → Prop}

-- Normal play: a winning strategy chooses a successor defeating every reply.
noncomputable def win (w : WellFounded M) : X → Prop :=
  w.fix fun x rec => ∃ y, ∃ h : M y x, ¬ rec y h

lemma rule (w : WellFounded M) (x : X) :
    win w x ↔ ∃ y, M y x ∧ ¬ win w y := by
  unfold win
  rw [WellFounded.fix_eq]
  constructor <;> rintro ⟨y,h,n⟩ <;> exact ⟨y,h,n⟩


-- Pin i has coordinate 2i-(n-1). Adjacent pins are two units apart.
abbrev Row := Finset ℤ

def block (D : Row) := D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, x ≤ y+2
def move (T S : Row) := ∃ D, block D ∧ D ⊆ S ∧ T = S \ D

lemma ends : WellFounded move := by
  apply Subrelation.wf _ (measure Finset.card).wf
  rintro T S ⟨D,⟨⟨x,h⟩,_⟩,s,rfl⟩
  apply Finset.card_lt_card
  exact ⟨Finset.sdiff_subset,fun t => (Finset.mem_sdiff.mp (t (s h))).2 h⟩

def paired (S : Row) :=
  (∀ x : ℤ, x ∈ S ↔ -x ∈ S) ∧ ∀ x ∈ S, x ≤ -2 ∨ 2 ≤ x

def row (n : ℕ) : Row := (Finset.range n).image (fun i : ℕ => 2*(i : ℤ)-(n-1 : ℤ))
def middle (n : ℕ) := (row n).filter (fun x => -1 ≤ x ∧ x ≤ 1)

def side (n : ℕ) := if n%2 = 1 then (n-1)/2 else (n-2)/2

-- Precisely the first and last 'side n' indices survive. The gap
-- contains one index for odd n and two indices for even n.
lemma lengths (n : ℕ) (h : 0 < n) :
    n = 2 * side n + (if n%2 = 1 then 1 else 2) ∧
    ∀ i : ℕ, i < n →
      (2*(i : ℤ)-(n-1 : ℤ) ∈ row n \ middle n ↔
        i < side n ∨ n - side n ≤ i) := by
  constructor
  · unfold side
    split <;> omega
  · intro i hi
    have mem : 2*(i : ℤ)-(n-1 : ℤ) ∈ row n :=
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
    simp only [Finset.mem_sdiff,middle,Finset.mem_filter,mem,true_and]
    unfold side
    split <;> omega

lemma opening (n : ℕ) (h : 0 < n) :
    move (row n \ middle n) (row n) ∧ paired (row n \ middle n) := by
  have sym (x : ℤ) (hx : x ∈ row n) : -x ∈ row n := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi
    exact Finset.mem_image.mpr ⟨n-1-i,Finset.mem_range.mpr (by omega),by omega⟩
  refine ⟨⟨middle n,⟨?_,?_⟩,Finset.filter_subset _ _,rfl⟩,?_,?_⟩
  · exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨n/2,Finset.mem_range.mpr (by omega),rfl⟩,by omega⟩⟩
  · intro x hx y hy
    simp [middle] at hx hy
    omega
  · intro x
    have e : x ∈ row n ↔ -x ∈ row n := ⟨sym x,fun h => by simpa using sym _ h⟩
    simp only [Finset.mem_sdiff,middle,Finset.mem_filter,← e]
    rw [show (-1 ≤ -x ∧ -x ≤ 1) ↔ (-1 ≤ x ∧ x ≤ 1) by omega]
  · intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
    by_contra! h
    exact b (Finset.mem_filter.mpr ⟨a,by omega⟩)

lemma copyMove (S T : Row) (p : paired S) (m : move T S) :
    ∃ U, move U T ∧ paired U := by
  obtain ⟨D,⟨⟨a,ha⟩,small⟩,sub,rfl⟩ := m
  let E := D.image Neg.neg
  have flip (x : ℤ) : x ∈ E ↔ -x ∈ D := by simp [E,neg_eq_iff_eq_neg]
  have legal : block E := by
    refine ⟨⟨-a,(flip _).mpr (by simpa)⟩,?_⟩
    intro x hx y hy
    have := small _ ((flip _).mp hy) _ ((flip _).mp hx)
    omega
  have free : E ⊆ S \ D := by
    intro x hx
    have h := (flip _).mp hx
    have a := (p.1 x).mpr (sub h)
    refine Finset.mem_sdiff.mpr ⟨a,fun b => ?_⟩
    have := p.2 x a
    have u := small _ h _ b
    have v := small _ b _ h
    omega
  refine ⟨_,⟨E,legal,free,rfl⟩,?_,?_⟩
  · intro x
    simp only [Finset.mem_sdiff,flip,neg_neg,← p.1 x]
    tauto
  · exact fun x h => p.2 x (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1

lemma fewer {S T} (m : move T S) : T.card < S.card := by
  obtain ⟨D,⟨⟨x,h⟩,_⟩,s,rfl⟩ := m
  apply Finset.card_lt_card
  exact ⟨Finset.sdiff_subset,fun t => (Finset.mem_sdiff.mp (t (s h))).2 h⟩

lemma losing (S : Row) (p : paired S) : ¬ win ends S := by
  induction S using (measure (fun B : Row => B.card)).wf.induction with
  | h S ih =>
    intro w
    obtain ⟨T,m,l⟩ := (rule ends S).mp w
    obtain ⟨U,u,q⟩ := copyMove S T p m
    -- Use induction over all strict decreases in pin count.
    exact l ((rule ends T).mpr ⟨U,u,ih U ((fewer u).trans (fewer m)) q⟩)

/-- x.comb.games.kayles.solution -/
theorem cert (n : ℕ) (h : 0 < n) : win ends (row n) := by
  obtain ⟨m,p⟩ := opening n h
  exact (rule ends _).mpr ⟨_,m,losing _ p⟩

end Arche.Lessons.Games.Kayles
