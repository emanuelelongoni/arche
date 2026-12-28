import Mathlib

/-! Try dinner. Each coin belongs to the pair excluding the person
in the corresponding position. Each announcement is true for "different". -/

namespace Arche.Lessons.Astra.ClaimsShareSecret1.GamesDinner

inductive Person
  | anna | ben | clara
  deriving DecidableEq, Fintype

open Person

abbrev Coins := Bool × Bool × Bool
abbrev Answers := Bool × Bool × Bool
abbrev View := (Bool × Bool) × Answers

def seen (i : Person) (c : Coins) : Bool × Bool :=
  match i with
  | anna => (c.2.1, c.2.2)
  | ben => (c.1, c.2.2)
  | clara => (c.1, c.2.1)

/-- None means the employer paid. A payer among the three reverses
exactly their own announcement. -/
def announce (payer : Option Person) (c : Coins) (i : Person) : Bool :=
  let pair := seen i c
  xor (xor pair.1 pair.2) (decide (payer = some i))

def heard (payer : Option Person) (c : Coins) : Answers :=
  (announce payer c anna, announce payer c ben, announce payer c clara)

def different (a : Answers) : ℕ := a.1.toNat + a.2.1.toNat + a.2.2.toNat

def view (i : Person) (payer : Option Person) (c : Coins) : View :=
  (seen i c, heard payer c)

/-- Reverse the coin hidden from i. -/
def flip (i : Person) (c : Coins) : Coins :=
  match i with
  | anna => (!c.1, c.2.1, c.2.2)
  | ben => (c.1, !c.2.1, c.2.2)
  | clara => (c.1, c.2.1, !c.2.2)

lemma twice (i : Person) : Function.Involutive (flip i) := by
  intro c
  cases i <;> simp [flip]

lemma parity (payer : Option Person) (c : Coins) :
    Odd (different (heard payer c)) ↔ payer ≠ none := by
  rw [Nat.odd_iff]
  rcases c with ⟨a, b, d⟩
  rcases payer with _|(_|_|_) <;> cases a <;> cases b <;> cases d <;> decide

lemma same_view (i p q : Person) (hp : p ≠ i) (hq : q ≠ i) (hne : p ≠ q) (c : Coins) :
    view i (some p) (flip i c) = view i (some q) c := by
  rcases c with ⟨a, b, d⟩
  cases i <;> cases p <;> cases q <;> first | contradiction | (cases a <;> cases b <;> cases d <;> decide)

open Classical in
/-- An arbitrary event in the observer’s view, under independent fair tosses. -/
noncomputable def chance (i p : Person) (E : Set View) : ℝ :=
  (∑ c : Coins, if view i (some p) c ∈ E then (1 : ℝ) else 0) / 8

/-- The parity of "different" detects payment by a friend. The entire
joint observation has the same distribution for either other payer. -/
theorem dinner :
    (∀ payer c, Odd (different (heard payer c)) ↔ payer ≠ none) ∧
    (∀ i p q : Person, p ≠ i → q ≠ i → ∀ E, chance i p E = chance i q E) := by
  classical
  refine ⟨parity, fun i p q hp hq E => ?_⟩
  by_cases h : p = q
  · rw [h]
  let e : Coins ≃ Coins := ⟨flip i, flip i, twice i, twice i⟩
  unfold chance
  rw [← e.sum_comp (fun c => if view i (some p) c ∈ E then (1 : ℝ) else 0)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by
    change (if view i (some p) (flip i c) ∈ E then (1 : ℝ) else 0) = _
    rw [same_view i p q hp hq h]

end Arche.Lessons.Astra.ClaimsShareSecret1.GamesDinner
