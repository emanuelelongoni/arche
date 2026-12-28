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
    simp only [v, turn, notMem_empty, ite_false, h, ite_true]
    exact (card_insert_le _ _).trans (by simp)

private theorem twelve (p : N) : Fintype.card (Plan p) = 12 := by
  have two (x : N) : Fintype.card (Other x) = 2 := by
    fin_cases x <;> decide
  simp [Plan, Fintype.card_sigma, two, N]

set_option maxHeartbeats 600000 in
private theorem four : ∀ p : N, ∀ a : Plan p, tally (finds p a) = 4 := by decide +kernel

/-- Count plans with exactly the same successful arrangements as player zero. -/
private def partners (p : N) (a : Plan 0) : ℕ :=
  #{b : Plan p | ∀ s : Arrangement, finds 0 a s = finds p b s}

set_option maxHeartbeats 1500000 in
private theorem six : ∑ a : Plan 0, partners 1 a * partners 2 a = 6 := by decide +kernel

private theorem comparison (a : Team) :
    tally (closedWins a) ≤ 4 ∧
    (tally (closedWins a) = 4 ↔
      (∀ s, finds 0 a.1 s = finds 1 a.2.1 s) ∧
      (∀ s, finds 0 a.1 s = finds 2 a.2.2 s)) := by
  let wins (w : Arrangement → Bool) : Finset Arrangement := {s | w s}
  have sub (p : N) (b : Plan p) (h : ∀ s, closedWins a s → finds p b s) :
      wins (closedWins a) ⊆ wins (finds p b) := by
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _, h s (mem_filter.mp hs).2⟩
  have s₀ := sub 0 a.1 (by simp [closedWins, and_assoc] ; grind)
  have s₁ := sub 1 a.2.1 (by simp [closedWins, and_assoc] ; grind)
  have s₂ := sub 2 a.2.2 (by simp [closedWins, and_assoc])
  refine ⟨(card_le_card s₀).trans (four 0 a.1).le, ?_⟩
  constructor
  · intro h
    have eq (p : N) (b : Plan p) (sb : wins (closedWins a) ⊆ wins (finds p b)) :
        closedWins a = finds p b := by
      have hw := eq_of_subset_of_card_le sb (show tally (finds p b) ≤ tally (closedWins a) by
        rw [four, h])
      funext s
      have iff := Finset.ext_iff.mp hw s
      simp only [wins, mem_filter, mem_univ, true_and] at iff
      exact Bool.eq_iff_iff.mpr iff
    rw [← eq _ _ s₀, ← eq _ _ s₁, ← eq _ _ s₂]
    simp
  · rintro ⟨h₁, h₂⟩
    have eq : closedWins a = finds 0 a.1 := by
      funext s
      simp [closedWins, ← h₁ s, ← h₂ s]
    rw [eq, four]

private theorem optimal : #{a : Team | tally (closedWins a) = 4} = 6 := by
  rw [← six, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  unfold partners
  rw [card_filter, card_filter, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [comparison (a,b,c) |>.2]
  split_ifs <;> simp_all

theorem certificate :
    (∀ p : N, Fintype.card (Plan p) = 12) ∧ Fintype.card Team = 1728 ∧
    Fintype.card Arrangement = 6 ∧
    (∀ a : Team, tally (openWins a) = 4) ∧
    (∀ a : Team, tally (closedWins a) ≤ 4) ∧
    #{a : Team | tally (closedWins a) = 4} = 6 := by
  refine ⟨twelve, ?_, ?_, ?_, fun a => (comparison a).1, optimal⟩
  · rw [Fintype.card_prod, Fintype.card_prod, twelve, twelve, twelve]
  · rw [Fintype.card_perm, Fintype.card_fin]
    decide
  · intro a
    rw [show openWins a = finds 0 a.1 from funext (open_first a), four]

end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes1.Three
