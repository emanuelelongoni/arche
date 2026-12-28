import Mathlib.Computability.DFA

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Reach

variable {Q : Type}

/-- Check the current note, then the two possible continuations. -/
def search (step : Q → Bool → Q) (accept : Q → Bool) : ℕ → Q → Bool
  | 0, q => accept q
  | k+1, q => accept q || search step accept k (step q false) ||
      search step accept k (step q true)

lemma bounded (step : Q → Bool → Q) (accept : Q → Bool) (k : ℕ) (q : Q) :
    search step accept k q = true ↔
      ∃ w : List Bool, w.length ≤ k ∧ accept (w.foldl step q) = true := by
  induction k generalizing q with
  | zero => simp [search]
  | succ k ih =>
    rw [search, Bool.or_eq_true, Bool.or_eq_true, ih, ih]
    constructor
    · rintro ((h | ⟨w,hw,h⟩) | ⟨w,hw,h⟩)
      · exact ⟨[], Nat.zero_le _, h⟩
      · exact ⟨false::w, Nat.succ_le_succ hw, h⟩
      · exact ⟨true::w, Nat.succ_le_succ hw, h⟩
    · rintro ⟨(_ | ⟨b,w⟩), hw, h⟩
      · exact Or.inl (Or.inl h)
      · cases b
        · exact Or.inl (Or.inr ⟨w, Nat.le_of_succ_le_succ hw, h⟩)
        · exact Or.inr ⟨w, Nat.le_of_succ_le_succ hw, h⟩

/-- Deleting a nonempty loop preserves the final note. -/
lemma shorten [Fintype Q] (step : Q → Bool → Q) (q : Q) (w : List Bool) :
    ∃ v : List Bool, v.length < Fintype.card Q ∧ v.foldl step q = w.foldl step q := by
  by_cases short : w.length < Fintype.card Q
  · exact ⟨w, short, rfl⟩
  let M : DFA Bool Q := ⟨step, q, ∅⟩
  obtain ⟨p,a,b,c,he,_,hb,ha,_,hc⟩ :=
    M.evalFrom_split (s := q) (Nat.le_of_not_gt short) rfl
  have smaller : (a ++ c).length < w.length := by
    rw [he, List.length_append, List.length_append, List.length_append]
    have := List.length_pos_iff.mpr hb
    omega
  obtain ⟨v,hv,eq⟩ := shorten step q (a ++ c)
  refine ⟨v,hv,eq.trans ?_⟩
  change M.evalFrom q (a ++ c) = M.evalFrom q w
  rw [DFA.evalFrom_of_append, ha, hc]
termination_by w.length
decreasing_by exact smaller

def reach [Fintype Q] (step : Q → Bool → Q) (accept : Q → Bool) (q : Q) : Bool :=
  search step accept (Fintype.card Q - 1) q

theorem correct [Fintype Q] (step : Q → Bool → Q) (accept : Q → Bool) (q : Q) :
    reach step accept q = true ↔ ∃ w : List Bool, accept (w.foldl step q) = true := by
  rw [reach, bounded]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    obtain ⟨v,hv,eq⟩ := shorten step q w
    exact ⟨v, by omega, eq.symm ▸ h⟩

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Reach
