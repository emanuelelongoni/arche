import Arche.Lessons.Modal.Substitution

/-! The formulas that describe reflexive, transitive, symmetric frames and Löb's formula. -/

namespace Arche.Lessons.Modal.Correspondence
open Basic Fm Substitution

variable {α : Type*} {W : Type*}

/-- `□A → A` -/
def fT (A : Fm α) : Fm α := imp (box A) A
/-- `□A → □□A` -/
def f4 (A : Fm α) : Fm α := imp (box A) (box (box A))
/-- `A → □◇A` -/
def fB (A : Fm α) : Fm α := imp A (box (dia A))
/-- `□(□A → A) → □A` -/
def fL (A : Fm α) : Fm α := imp (box (imp (box A) A)) (box A)

/-- There is no infinite sequence `w₀ R w₁ R w₂ R …`. -/
def NoWalk (R : W → W → Prop) : Prop := ¬ ∃ w : ℕ → W, ∀ i, R (w i) (w (i + 1))

variable (R : W → W → Prop) (p : α)

/-- Step 1. The valuation is `V(p) = {v : w R v}`. -/
lemma reflexive : Valid R (fT (var p)) ↔ ∀ w, R w w := by
  constructor
  · intro h w
    exact h (fun _ => {v | R w v}) w fun v r => r
  · intro h V w k
    exact k w (h w)

/-- Step 2. Again `V(p) = {v : w R v}`. -/
lemma transitive : Valid R (f4 (var p)) ↔ ∀ w u v, R w u → R u v → R w v := by
  constructor
  · intro h w u v r s
    exact h (fun _ => {v | R w v}) w (fun v r => r) u r v s
  · intro h V w k u r v s
    exact k v (h w u v r s)

/-- Step 3. The valuation is `V(p) = {w}`. -/
lemma symmetric : Valid R (fB (var p)) ↔ ∀ w v, R w v → R v w := by
  constructor
  · intro h w v r
    obtain ⟨x, s, e⟩ := (truth_dia R _ v _).mp (h (fun _ => {w}) w rfl v r)
    obtain rfl : x = w := e
    exact s
  · intro h V w k v r
    exact (truth_dia R V v _).mpr ⟨w, h w v r, k⟩

/-- Step 4, first half. -/
lemma loeb_valid (tr : ∀ w u v, R w u → R u v → R w v) (nw : NoWalk R) :
    Valid R (fL (var p)) := by
  intro V w k
  by_contra n
  -- the states that `w` sees and at which `p` is false
  let B := {x : W // R w x ∧ x ∉ V p}
  have next : ∀ x : B, ∃ y : B, R x.1 y.1 := by
    rintro ⟨x, r, f⟩
    have nb : ¬ Truth R V x (box (var p)) := fun b => f (k x r b)
    simp only [truth_box, truth_var, not_forall] at nb
    obtain ⟨y, s, g⟩ := nb
    exact ⟨⟨y, tr _ _ _ r s, g⟩, s⟩
  simp only [truth_box, truth_var, not_forall] at n
  obtain ⟨w₁, r, f⟩ := n
  choose g hg using next
  refine nw ⟨fun i => (g^[i] ⟨w₁, r, f⟩).1, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hg _

/-- Step 4, second half, transitivity. The valuation is `V(p) = W ∖ {u, v}`. -/
lemma loeb_transitive (h : Valid R (fL (var p))) : ∀ w u v, R w u → R u v → R w v := by
  intro w u v r s
  by_contra n
  let V : α → Set W := fun _ => {x | x ≠ u ∧ x ≠ v}
  have key : Truth R V w (box (imp (box (var p)) (var p))) := by
    intro x t b
    have xv : x ≠ v := by rintro rfl; exact n t
    by_cases xu : x = u
    · subst xu; exact absurd rfl (b v s).2
    · exact ⟨xu, xv⟩
  exact (h V w key u r).1 rfl

/-- Step 4, second half, no infinite walk. The valuation is `V(p) = W ∖ {w₀, w₁, …}`. -/
lemma loeb_noWalk (h : Valid R (fL (var p))) : NoWalk R := by
  rintro ⟨w, hw⟩
  let V : α → Set W := fun _ => {x | ∀ i, x ≠ w i}
  have key : Truth R V (w 0) (box (imp (box (var p)) (var p))) := by
    rintro x - b i rfl
    exact b (w (i + 1)) (hw i) (i + 1) rfl
  exact h V (w 0) key (w 1) (hw 0) 1 rfl

/-- Step 5. If a formula is valid, so is each formula with `A` in place of its variables. -/
lemma instance_valid {β : Type*} {F : Fm β} (h : Valid R F) (A : Fm α) : Valid R (inst (fun _ => A) F) :=
  fun V w => (truth_inst R V _ F w).mpr (h _ w)

/-- `logic.modal.correspondence.proof`: parts (a) to (d) and the last sentence. -/
theorem correspondence :
    (Valid R (fT (var p)) ↔ ∀ w, R w w) ∧
    (Valid R (f4 (var p)) ↔ ∀ w u v, R w u → R u v → R w v) ∧
    (Valid R (fB (var p)) ↔ ∀ w v, R w v → R v w) ∧
    (Valid R (fL (var p)) ↔ (∀ w u v, R w u → R u v → R w v) ∧
      ¬ ∃ w : ℕ → W, ∀ i, R (w i) (w (i + 1))) ∧
    (Valid R (fT (var p)) → ∀ A : Fm α, Valid R (fT A)) ∧
    (Valid R (f4 (var p)) → ∀ A : Fm α, Valid R (f4 A)) ∧
    (Valid R (fB (var p)) → ∀ A : Fm α, Valid R (fB A)) ∧
    (Valid R (fL (var p)) → ∀ A : Fm α, Valid R (fL A)) :=
  ⟨reflexive R p, transitive R p, symmetric R p,
    ⟨fun h => ⟨loeb_transitive R p h, loeb_noWalk R p h⟩, fun h => loeb_valid R p h.1 h.2⟩,
    instance_valid R, instance_valid R, instance_valid R, instance_valid R⟩

end Arche.Lessons.Modal.Correspondence
