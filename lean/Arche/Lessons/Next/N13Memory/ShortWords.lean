import Arche.Lessons.Automata.Pumping

namespace Arche.Lessons.Next.N13Memory.ShortWords

open Arche.Lessons.Automata.Pumping (copies)

variable {A Q : Type} [Fintype Q]

lemma copies_length (y : List A) (k : ℕ) : (copies y k).length = k * y.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, List.length_append, ih]; ring

/-- The pumping lemma with the loop left out: `xz ∈ L`, shorter by at least 1 and at most `n`. -/
lemma cut (D : DFA A Q) (w : List A) (hw : w ∈ D.accepts) (len : Fintype.card Q ≤ w.length) :
    ∃ v ∈ D.accepts, v.length < w.length ∧ w.length ≤ v.length + Fintype.card Q := by
  obtain ⟨x, y, z, rfl, xy, ne, all⟩ := Arche.Lessons.Automata.Pumping.cert D w hw len
  have pos := List.length_pos_of_ne_nil ne
  refine ⟨x ++ z, by simpa [copies] using all 0, ?_, ?_⟩ <;>
    simp only [List.length_append] at * <;> omega

/-- A nonempty set of words has a shortest word. -/
lemma shortest (S : Set (List A)) (h : S.Nonempty) : ∃ w ∈ S, ∀ v ∈ S, w.length ≤ v.length := by
  obtain ⟨w, hw, least⟩ := (measure (List.length (α := A))).wf.has_min S h
  exact ⟨w, hw, fun v hv => not_lt.1 (least v hv)⟩

/-- Step 1. A shortest word of `L` has length less than `n`. -/
lemma step1 (D : DFA A Q) (w : List A) (hw : w ∈ D.accepts)
    (least : ∀ v ∈ D.accepts, w.length ≤ v.length) : w.length < Fintype.card Q := by
  by_contra! long
  obtain ⟨v, hv, short, -⟩ := cut D w hw long
  exact absurd (least v hv) (not_le.2 short)

/-- Step 2. A word of length at least `n` in `L` makes `L` infinite. -/
lemma step2 (D : DFA A Q) (w : List A) (hw : w ∈ D.accepts) (len : Fintype.card Q ≤ w.length) :
    (D.accepts : Set (List A)).Infinite := by
  obtain ⟨x, y, z, -, -, ne, all⟩ := Arche.Lessons.Automata.Pumping.cert D w hw len
  have pos := List.length_pos_of_ne_nil ne
  refine Set.infinite_of_injective_forall_mem (f := fun k => x ++ copies y k ++ z) ?_ all
  intro j k e
  have := congrArg List.length e
  simp only [List.length_append, copies_length] at this
  exact Nat.eq_of_mul_eq_mul_right pos (by omega)

/-- Step 3. If `L` is infinite, it has a word `w` with `n ≤ |w| < 2n`. -/
lemma step3 [Finite A] (D : DFA A Q) (inf : (D.accepts : Set (List A)).Infinite) :
    ∃ w ∈ D.accepts, Fintype.card Q ≤ w.length ∧ w.length < 2 * Fintype.card Q := by
  have some : {w | w ∈ D.accepts ∧ Fintype.card Q ≤ w.length}.Nonempty := by
    by_contra none
    refine inf ((List.finite_length_lt A (Fintype.card Q)).subset fun w hw => ?_)
    by_contra long
    exact none ⟨w, hw, not_lt.1 long⟩
  obtain ⟨w, ⟨hw, len⟩, least⟩ := shortest _ some
  refine ⟨w, hw, len, ?_⟩
  by_contra! long
  obtain ⟨v, hv, short, near⟩ := cut D w hw len
  exact absurd (least v ⟨hv, by omega⟩) (not_le.2 short)

/-- Certifies `logic.finite.short-words.proof`: parts (a) and (b). -/
theorem short_words [Finite A] (D : DFA A Q) :
    ((D.accepts : Set (List A)).Nonempty ↔ ∃ w ∈ D.accepts, w.length < Fintype.card Q) ∧
    ((D.accepts : Set (List A)).Infinite ↔
      ∃ w ∈ D.accepts, Fintype.card Q ≤ w.length ∧ w.length < 2 * Fintype.card Q) := by
  refine ⟨⟨fun h => ?_, fun ⟨w, hw, _⟩ => ⟨w, hw⟩⟩, step3 D, fun ⟨w, hw, len, _⟩ => step2 D w hw len⟩
  obtain ⟨w, hw, least⟩ := shortest _ h
  exact ⟨w, hw, step1 D w hw least⟩

end Arche.Lessons.Next.N13Memory.ShortWords
