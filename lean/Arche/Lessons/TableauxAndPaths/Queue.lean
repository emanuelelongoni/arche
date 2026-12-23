import Mathlib

namespace Arche.Lessons.TableauxAndPaths.Queue

open Finset
-- Entry (i,c) is the time of candidate i's (c+1)st vote.
abbrev Times (n : ℕ) := Fin 3 × Fin n ≃ Fin (3*n)
variable {n : ℕ}

def Rows (p : Times n) := ∀ i, StrictMono fun c => p (i,c)
def Leads (p : Times n) :=
  ∀ (i j : Fin 3), i < j → ∀ t c, p (j,c) ≤ t → p (i,c) ≤ t
def Columns (p : Times n) :=
  ∀ (i j : Fin 3), i < j → ∀ c, p (i,c) < p (j,c)

lemma diagram (p : Times n) : Leads p ↔ Columns p := by
  constructor
  · intro h i j hij c
    exact lt_of_le_of_ne (h i j hij _ c le_rfl)
      (fun e => hij.ne (congrArg Prod.fst (p.injective e)))
  · intro h i j hij t c hc
    exact (h i j hij c).le.trans hc

def votes (p : Times n) (i : Fin 3) (t : Fin (3*n)) :=
  univ.filter fun c => p (i,c) ≤ t

def Ballot (p : Times n) := ∀ (i j : Fin 3), i < j →
  ∀ t, (votes p j t).card ≤ (votes p i t).card

lemma prefixCounts {p : Times n} (r : Rows p) : Ballot p ↔ Leads p := by
  constructor
  · intro h i j hij t c hc
    by_contra! late
    have sub : votes p i t ⊂ votes p j t := by
      constructor
      · intro x hx
        have early := (mem_filter.mp hx).2
        have lt : x < c := by
          by_contra! ge
          exact late.not_ge (((r i).monotone ge).trans early)
        exact mem_filter.mpr ⟨mem_univ _, (r j lt).le.trans hc⟩
      · intro back
        exact late.not_ge (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ c,hc⟩))).2
    exact (card_lt_card sub).not_ge (h i j hij t)
  · intro h i j hij t
    apply card_le_card
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _, h i j hij t c (mem_filter.mp hc).2⟩

abbrev Orders (n : ℕ) := {p : Times n // Rows p ∧ Ballot p}
abbrev Standard (n : ℕ) := {p : Times n // Rows p ∧ Columns p}

def fill (n : ℕ) : Orders n ≃ Standard n where
  toFun p := ⟨p.val,p.property.1,(diagram _).mp ((prefixCounts p.property.1).mp p.property.2)⟩
  invFun p := ⟨p.val,p.property.1,(prefixCounts p.property.1).mpr ((diagram _).mpr p.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Enumerate each row from the right, with d boxes below it.
def hooks (n d : ℕ) := ∏ j ∈ range n, (j+1+d)

lemma row (n d : ℕ) : hooks n d * d.factorial = (n+d).factorial := by
  induction n with
  | zero => simp [hooks]
  | succ n ih =>
    unfold hooks at *
    rw [prod_range_succ, mul_right_comm, ih, Nat.succ_add, Nat.factorial_succ]
    simp only [Nat.succ_eq_add_one]
    ring

/-- x.comb.tableaux.queue.solution. Apply the cited hook formula to the three-row rectangle. -/
theorem certificate (n : ℕ) (_hn : 1 ≤ n)
    (hook : Nat.card (Standard n) * (hooks n 0 * hooks n 1 * hooks n 2) =
      (3*n).factorial) :
    Nat.card (Orders n) = 2 * (3*n).factorial /
      (n.factorial * (n+1).factorial * (n+2).factorial) := by
  have count := Nat.card_congr (fill n)
  have bottom : hooks n 0 = n.factorial := by simpa using row n 0
  have middle : hooks n 1 = (n+1).factorial := by simpa using row n 1
  have top : hooks n 2 * 2 = (n+2).factorial := by simpa [Nat.factorial] using row n 2
  rw [count]
  apply Eq.symm
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← hook, ← bottom, ← middle, ← top]
  ring

end Arche.Lessons.TableauxAndPaths.Queue
