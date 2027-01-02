import Arche.Lessons.Astra.ClaimsColouring1.Shared

namespace Arche.Lessons.Astra.ClaimsColouring1.Tickets

private lemma digit {i j q : ℕ} (h : i < j) (hj : j < 2^q) :
    ∃ d : Fin q, i.testBit d.val = false ∧ j.testBit d.val = true := by
  by_contra bad
  have eq : j &&& i = j := by
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.testBit_and]
    cases hh : j.testBit d with
    | false => simp
    | true =>
      have lt : d < q := by
        by_contra! he
        have le : (2:ℕ)^q ≤ 2^d := Nat.pow_le_pow_right (by decide) he
        simp [Nat.testBit_eq_false_of_lt (hj.trans_le le)] at hh
      cases hi : i.testBit d with
      | true => simp
      | false => exact (bad ⟨⟨d,lt⟩,hi,hh⟩).elim
  exact h.not_ge (eq ▸ (Nat.and_le_right (n := j) (m := i)))

abbrev Ticket (α : Type) [LT α] := {e : α × α // e.1 < e.2}

def Valid {α β : Type} [LT α] (c : Ticket α → β) :=
  ∀ a b, a.val.2 = b.val.1 → c a ≠ c b

theorem tickets (n q : ℕ) :
    (∃ c : Ticket (Fin n) → Fin q, Valid c) ↔ n ≤ 2^q := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨f,hf⟩ := Shared.arrows (fun i j : Fin n => i < j) c h
    have inj : Function.Injective f := by
      intro i j e
      exact le_antisymm (le_of_not_gt (fun h => hf j i h e.symm))
        (le_of_not_gt (fun h => hf i j h e))
    simpa using Fintype.card_le_of_injective f inj
  · intro h
    have H (a : Ticket (Fin n)) := digit (i := a.val.1.val) (j := a.val.2.val)
      (q := q) a.property (a.val.2.isLt.trans_le h)
    choose c hc using H
    refine ⟨c,?_⟩
    intro a b meet eq
    have ha := (hc a).2
    rw [meet,eq,(hc b).1] at ha
    contradiction

theorem everywhere :
    ∃ c : Ticket ℝ → ℕ, (∀ a, 0 < c a) ∧ Valid c := by
  have rat (a : Ticket ℝ) := exists_rat_btwn a.property
  choose r hr using rat
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ℚ
  refine ⟨fun a => f (r a) + 1,fun _ => Nat.succ_pos _,?_⟩
  intro a b meet eq
  have lt := (hr a).2
  rw [meet,hf (Nat.succ.inj eq)] at lt
  exact lt.not_ge (hr b).1.le
end Arche.Lessons.Astra.ClaimsColouring1.Tickets
