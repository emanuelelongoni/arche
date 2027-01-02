import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsHard1.Doors

/-- Each branch may choose the next door from the entire previous transcript. -/
inductive Test (α : Type) where
  | done (answer : Bool)
  | ask (door : α) (next : Bool → Test α)

variable {α : Type}

def run (f : α → Bool) : Test α → Bool × List α
  | .done b => (b, [])
  | .ask a k => let r := run f (k (f a)); (r.1, a :: r.2)

lemma same (f g : α → Bool) (p : Test α)
    (agree : ∀ i ∈ (run f p).2, f i = g i) : run f p = run g p := by
  induction p with
  | done => rfl
  | ask a k ih =>
    have ha := agree a (by simp [run])
    simp only [run, ← ha]
    rw [ih (f a) (fun i hi => agree i (by simp [run, hi]))]

abbrev Door (n : ℕ) := Fin n → Bool

theorem certificate (n : ℕ) (p : Test (Door n))
    (correct : ∀ f, (run f p).1 = true ↔ ∃ i, f i = true) :
    let trace := (run (fun _ => false) p).2
    (∀ i, i ∈ trace) ∧ trace.toFinset.card = 2^n ∧ 2^n ≤ trace.length := by
  classical
  intro trace
  have all (i : Door n) : i ∈ trace := by
    by_contra h
    let g := fun j => decide (j = i)
    have eq := same (fun _ => false) g p (by
      intro j hj
      have ne : j ≠ i := fun e => h (e ▸ hj)
      simp [g, ne])
    have yes := (correct g).mpr ⟨i, by simp [g]⟩
    rw [← eq, correct] at yes
    simp at yes
  have e : trace.toFinset = Finset.univ := by ext; simp [all]
  have size : trace.toFinset.card = 2^n := by simp [e, Door]
  exact ⟨all, size, size ▸ List.toFinset_card_le trace⟩

end Arche.Lessons.Astra.ClaimsHard1.Doors
