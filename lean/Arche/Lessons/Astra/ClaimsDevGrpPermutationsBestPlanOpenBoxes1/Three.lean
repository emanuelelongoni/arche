import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Three

open Finset
abbrev N := Fin 3
abbrev Arrangement := Equiv.Perm N
abbrev Other (i : N) := {j : N // j ≠ i}

/-- A first box, then a different box for each of the two possible wrong slips. -/
abbrev Plan (p : N) := Σ b : N, Other p → Other b
abbrev Team := Plan 0 × Plan 1 × Plan 2

def finds (p : N) (a : Plan p) (s : Arrangement) : Bool :=
  if h : s a.1 = p then true else decide (s (a.2 ⟨s a.1, h⟩).val = p)

def closedWins (a : Team) (s : Arrangement) : Bool :=
  finds 0 a.1 s && finds 1 a.2.1 s && finds 2 a.2.2 s

def tally (w : Arrangement → Bool) : ℕ := #{s | w s}

/-- Record visible slips instead of visible boxes, since the arrangement is
bijective. If the person misses twice, both *other* slips are now visible,
and opening the sole remaining box makes all three visible. -/
def turn (p : N) (a : Plan p) (s : Arrangement) (old : Finset N) : Finset N :=
  if p ∈ old then old
  else if finds p a s then insert p (insert (s a.1) old) else univ

/-- Count only newly exposed slips, in increasing order of the players.
A player already visible has a turn of length zero. -/
def openWins (a : Team) (s : Arrangement) : Bool :=
  let v := turn 0 a.1 s ∅
  let w := turn 1 a.2.1 s v
  let u := turn 2 a.2.2 s w
  decide (v.card ≤ 2 ∧ (w \ v).card ≤ 2 ∧ (u \ w).card ≤ 2)

private lemma present (p : N) (a : Plan p) (s : Arrangement) (v : Finset N) :
    p ∈ turn p a s v := by
  unfold turn
  split_ifs <;> simp_all

private lemma short {v : Finset N} {p : N} (h : p ∈ v) (w : Finset N) :
    (w \ v).card ≤ 2 := by
  have sub : w \ v ⊆ (univ : Finset N).erase p := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact (mem_sdiff.mp hx).2 h
  exact (card_le_card sub).trans (by simp [N])

private lemma open_first (a : Team) (s : Arrangement) :
    openWins a s = finds 0 a.1 s := by
  let v := turn 0 a.1 s ∅
  let w := turn 1 a.2.1 s v
  have h₁ := short (present 0 a.1 s ∅) w
  have h₂ := short (present 1 a.2.1 s v) (turn 2 a.2.2 s w)
  change decide (v.card ≤ 2 ∧ (w \ v).card ≤ 2 ∧ (turn 2 a.2.2 s w \ w).card ≤ 2) = _
  change (w \ v).card ≤ 2 at h₁
  change (turn 2 a.2.2 s w \ w).card ≤ 2 at h₂
  simp only [h₁, h₂, and_true]
  cases h : finds 0 a.1 s with
  | false => simp [v, turn, h, N]
  | true =>
    apply decide_eq_true
    simp only [v, turn, notMem_empty, if_false, h, if_true]
    exact (card_insert_le _ _).trans (by simp)

private theorem twelve (p : N) : Fintype.card (Plan p) = 12 := by
  have two (x : N) : Fintype.card (Other x) = 2 := by
    fin_cases x <;> decide
  simp [Plan, Fintype.card_sigma, Fintype.card_fun, two, N]

set_option maxHeartbeats 600000 in
private theorem four : ∀ p : N, ∀ a : Plan p, tally (finds p a) = 4 := by decide +kernel

/-- Count plans with exactly the same successful arrangements as player zero. -/
private def partners (p : N) (a : Plan 0) : ℕ :=
  #{b : Plan p | ∀ s : Arrangement, finds 0 a s = finds p b s}

set_option maxHeartbeats 1500000 in
private theorem six : ∑ a : Plan 0, partners 1 a * partners 2 a = 6 := by decide +kernel
