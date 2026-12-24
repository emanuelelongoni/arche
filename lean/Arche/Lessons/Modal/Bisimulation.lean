import Arche.Lessons.Modal.Basic

/-! Bisimilar states satisfy the same formulas, and the converse for finite sets of successors. -/

namespace Arche.Lessons.Modal.Bisimulation
open Basic Fm

universe u v x
variable {α : Type u} {W : Type v} {W' : Type x}

/-- `Z` is a bisimulation between the models `(W, R, V)` and `(W', R', V')`. -/
structure IsBisimulation (R : W → W → Prop) (V : α → Set W) (R' : W' → W' → Prop)
    (V' : α → Set W') (Z : W → W' → Prop) : Prop where
  atom : ∀ {w w'}, Z w w' → ∀ p, w ∈ V p ↔ w' ∈ V' p
  forth : ∀ {w w'}, Z w w' → ∀ v, R w v → ∃ v', R' w' v' ∧ Z v v'
  back : ∀ {w w'}, Z w w' → ∀ v', R' w' v' → ∃ v, R w v ∧ Z v v'

/-- `w` and `w'` are bisimilar. -/
def Bisimilar (R : W → W → Prop) (V : α → Set W) (R' : W' → W' → Prop) (V' : α → Set W')
    (w : W) (w' : W') : Prop := ∃ Z, IsBisimulation R V R' V' Z ∧ Z w w'

variable {R : W → W → Prop} {V : α → Set W} {R' : W' → W' → Prop} {V' : α → Set W'}

/-- Step 1, part (a), by induction on the formula. -/
lemma same_truth {Z : W → W' → Prop} (h : IsBisimulation R V R' V' Z) (A : Fm α) {w : W} {w' : W'}
    (z : Z w w') : Truth R V w A ↔ Truth R' V' w' A := by
  induction A generalizing w w' with
  | var p => exact h.atom z p
  | bot => rfl
  | imp A B i j => simp only [truth_imp, i z, j z]
  | box A i =>
    constructor
    · intro k v' r'
      obtain ⟨v, r, y⟩ := h.back z v' r'
      exact (i y).mp (k v r)
    · intro k v r
      obtain ⟨v', r', y⟩ := h.forth z v r
      exact (i y).mpr (k v' r')

/-- Step 2: a step from `w` is imitated from `w'`, if the same formulas are true at both and `w'`
sees only finitely many states. -/
lemma imitate {w : W} {w' : W'} (fin : {v' | R' w' v'}.Finite)
    (same : ∀ A : Fm α, Truth R V w A ↔ Truth R' V' w' A) {v : W} (r : R w v) :
    ∃ v', R' w' v' ∧ ∀ A : Fm α, Truth R V v A ↔ Truth R' V' v' A := by
  by_contra n
  -- a separating formula for each candidate, true at `v` and false at the candidate
  have sep : ∀ v', ∃ A : Fm α, R' w' v' → Truth R V v A ∧ ¬ Truth R' V' v' A := by
    intro v'
    by_cases r' : R' w' v'
    · obtain ⟨A, hA⟩ : ∃ A : Fm α, ¬ (Truth R V v A ↔ Truth R' V' v' A) := by
        by_contra m
        exact n ⟨v', r', fun A => by_contra fun k => m ⟨A, k⟩⟩
      by_cases t : Truth R V v A
      · exact ⟨A, fun _ => ⟨t, fun t' => hA ⟨fun _ => t', fun _ => t⟩⟩⟩
      · refine ⟨neg A, fun _ => ⟨t, fun t' => hA ⟨fun s => absurd s t, fun s => absurd s t'⟩⟩⟩
    · exact ⟨top, fun s => absurd s r'⟩
  choose A hA using sep
  let C : Fm α := conj (fin.toFinset.toList.map A)
  have t : Truth R V w (dia C) := by
    refine (truth_dia R V w C).mpr ⟨v, r, (truth_conj R V v _).mpr fun B m => ?_⟩
    obtain ⟨v', k, rfl⟩ := List.mem_map.mp m
    exact (hA v' (by simpa using k)).1
  obtain ⟨v', r', k⟩ := (truth_dia R' V' w' C).mp ((same _).mp t)
  exact (hA v' r').2 ((truth_conj R' V' v' _).mp k _
    (List.mem_map_of_mem (by simpa using r')))

/-- Step 2: to make the same formulas true is a bisimulation. -/
lemma agreement (fin : ∀ w, {v | R w v}.Finite) (fin' : ∀ w', {v' | R' w' v'}.Finite) :
    IsBisimulation R V R' V' fun w w' => ∀ A : Fm α, Truth R V w A ↔ Truth R' V' w' A where
  atom z p := z (var p)
  forth z _ r := imitate (fin' _) z r
  back z v' r' := by
    obtain ⟨v, r, k⟩ := imitate (fin _) (fun A => (z A).symm) r'
    exact ⟨v, r, fun A => (k A).symm⟩

/-- `logic.modal.bisimulation.proof`: part (a), and part (b) (Hennessy, Milner). -/
theorem bisimulation (R : W → W → Prop) (V : α → Set W) (R' : W' → W' → Prop) (V' : α → Set W') :
    (∀ w w', Bisimilar R V R' V' w w' → ∀ A : Fm α, Truth R V w A ↔ Truth R' V' w' A) ∧
    ((∀ w, {v | R w v}.Finite) → (∀ w', {v' | R' w' v'}.Finite) →
      ∀ w w', (∀ A : Fm α, Truth R V w A ↔ Truth R' V' w' A) → Bisimilar R V R' V' w w') :=
  ⟨fun _ _ ⟨_, h, z⟩ A => same_truth h A z, fun f f' _ _ s => ⟨_, agreement f f', s⟩⟩

end Arche.Lessons.Modal.Bisimulation
