import Arche.Lessons.Next.N13Procedures.Reducible

namespace Arche.Lessons.Next.N13Procedures.Exceptions
open Arche.Lessons.Undecidable.Halting Reducible

/-- The numbers that belong to exactly one of the two sets. -/
def exceptions (S S' : Set ℕ) : Set ℕ := {x | (x ∈ S ∧ x ∉ S') ∨ (x ∈ S' ∧ x ∉ S)}

/-- Step 1, one exception: a program can test whether `x = m`, and then change the answer. -/
theorem change_one {S S' : Set ℕ} (m : ℕ) (h : DecSet S) (hm : m ∈ S' ↔ m ∉ S)
    (hne : ∀ x, x ≠ m → (x ∈ S' ↔ x ∈ S)) : DecSet S' := by
  obtain ⟨c, hc, H⟩ := decSet_iff.mp h
  refine decSet_iff.mpr ⟨fun x => cond (decide (x = m)) (!(c m)) (c x),
    Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const m))
      (Computable.const _) hc, fun x => ?_⟩
  by_cases hx : x = m
  · subst hx
    simp [hm, H]
  · simp [hx, hne x hx, H]

/-- Step 1, part (a), by induction on the set of the exceptions. -/
theorem finitely_many {S S' : Set ℕ} (h : DecSet S) (hf : (exceptions S S').Finite) :
    DecSet S' := by
  suffices ∀ E : Set ℕ, E.Finite → ∀ S' : Set ℕ, exceptions S S' = E → DecSet S' from
    this _ hf S' rfl
  intro E hE
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    intro S' he
    have : S' = S := by
      ext x
      have hx : x ∉ exceptions S S' := by rw [he]; exact Set.notMem_empty x
      simp only [exceptions, Set.mem_ofPred_eq] at hx
      tauto
    exact this ▸ h
  | @insert m E hm _ ih =>
    intro S' he
    -- `T` agrees with `S'` except at `m`, so it has one exception less.
    let T : Set ℕ := {x | (x = m ∧ x ∉ S') ∨ (x ≠ m ∧ x ∈ S')}
    have hT : exceptions S T = E := by
      ext x
      have hx : x ∈ exceptions S S' ↔ x = m ∨ x ∈ E := by rw [he]; exact Set.mem_insert_iff
      simp only [exceptions, Set.mem_ofPred_eq, T] at hx ⊢
      by_cases e : x = m
      · subst e; tauto
      · tauto
    refine change_one m (ih T hT) ?_ fun x hx => ?_
    · simp [T]
    · simp [T, hx]

theorem decSet_empty : DecSet ∅ :=
  decSet_iff.mpr ⟨fun _ => false, Computable.const false, fun x => by simp⟩

/-- The special case of part (a): a finite set differs from the empty set at finitely many
numbers. -/
theorem finite_set {S : Set ℕ} (h : S.Finite) : DecSet S :=
  finitely_many decSet_empty (h.subset fun x hx => by simpa [exceptions] using hx)

theorem decSet_univ : DecSet Set.univ :=
  decSet_iff.mpr ⟨fun _ => true, Computable.const true, fun x => by simp⟩

/-- A number outside a set that is closed downwards bounds the set. -/
theorem none_above {S : Set ℕ} (h : ∀ n, n + 1 ∈ S → n ∈ S) {m : ℕ} (hm : m ∉ S) :
    ∀ k, m ≤ k → k ∉ S := fun k hk =>
  Nat.le_induction hm (fun k _ ih hk => ih (h k hk)) k hk

/-- Step 2, part (b): a set that is closed downwards is everything or finite. -/
theorem closed_downwards {S : Set ℕ} (h : ∀ n, n + 1 ∈ S → n ∈ S) : DecSet S := by
  by_cases hS : S = Set.univ
  · rw [hS]; exact decSet_univ
  · obtain ⟨m, hm⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS
    have hfin : S.Finite := (Set.finite_Iio m).subset fun k hk =>
      not_le.mp fun hle => none_above h hm k hle hk
    exact finite_set hfin

/-- logic.procedures.exceptions.proof. Parts (a), with its special case, and (b). -/
theorem exceptions_theorem :
    (∀ S S' : Set ℕ, DecSet S →
      {x | (x ∈ S ∧ x ∉ S') ∨ (x ∈ S' ∧ x ∉ S)}.Finite → DecSet S') ∧
    (∀ S : Set ℕ, S.Finite → DecSet S) ∧
    (∀ S : Set ℕ, (∀ n, n + 1 ∈ S → n ∈ S) → DecSet S) :=
  ⟨fun _ _ => finitely_many, fun _ => finite_set, fun _ => closed_downwards⟩

end Arche.Lessons.Next.N13Procedures.Exceptions
