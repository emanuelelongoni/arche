import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsDependentEachItsOwn1.Sequences

def firstFive (s : ℕ → Bool) : Bool := decide (∃ i : Fin 5, s i = true)

def FinitelyDetermined (h : (ℕ → Bool) → Bool) : Prop :=
  ∀ s, ∃ I : Finset ℕ, ∀ t, (∀ i ∈ I, t i = s i) → h t = h s

theorem certificate :
    (∀ s, firstFive s = true ↔ ∃ i < 5, s i = true) ∧
    (∀ s t : ℕ → Bool, (∀ i < 5, s i = t i) → firstFive s = firstFive t) ∧
    (∃ s t : ℕ → Bool, (∀ i < 4, s i = t i) ∧ firstFive s ≠ firstFive t) ∧
    (¬ ∃ h : (ℕ → Bool) → Bool, FinitelyDetermined h ∧
      ∀ s, h s = true ↔ ∀ k : ℕ, ∃ i, k ≤ i ∧ s i = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    rw [firstFive, decide_eq_true_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  · intro s t ht
    exact decide_eq_decide.2 (exists_congr fun n => by rw [ht n n.isLt])
  · refine ⟨fun _ => false, fun i => decide (i = 4), ?_, ?_⟩
    · intro i hi
      exact (decide_eq_false (Nat.ne_of_lt hi)).symm
    · decide
  · rintro ⟨h, hh, correct⟩
    obtain ⟨I, hI⟩ := hh (fun _ => false)
    let t : ℕ → Bool := fun i => decide (i ∉ I)
    have ht : h t = h (fun _ => false) := hI t fun i hi => by simp [t, hi]
    have ht' : h t = true := by
      apply (correct t).2
      intro k
      let i := max k (I.sup id + 1)
      refine ⟨i, le_max_left _ _, decide_eq_true ?_⟩
      intro hi
      have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
      exact (Nat.not_succ_le_self (I.sup id)) ((le_max_right k _).trans hle)
    obtain ⟨i, -, hi⟩ := (correct _).1 (ht.symm.trans ht') 0
    exact Bool.false_ne_true hi

end Arche.Lessons.Astra.ClaimsDevLogicObjectsDependentEachItsOwn1.Sequences
