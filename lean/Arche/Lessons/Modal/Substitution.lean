import Arche.Lessons.Modal.Basic

/-!
Formulas in place of variables, the variables of a formula, and the places in a frame on which the
truth of a formula depends. Used by the certificates on correspondence and on fixed points.
-/

namespace Arche.Lessons.Modal.Substitution
open Basic Fm

universe u v x
variable {α : Type u} {β : Type v} {γ : Type x} {W : Type*}

/-- Put the formulas `s q` in place of the variables `q`. -/
def inst (s : α → Fm β) : Fm α → Fm β
  | var q => s q
  | bot => bot
  | imp A B => imp (inst s A) (inst s B)
  | box A => box (inst s A)

/-- `A(F)`: put `F` in place of `p` and leave the other variables. -/
def sub [DecidableEq α] (p : α) (F : Fm α) : Fm α → Fm α := inst (Function.update var p F)

/-- `q` occurs in the formula. -/
def Occurs (q : α) : Fm α → Prop
  | var r => r = q
  | bot => False
  | imp A B => Occurs q A ∨ Occurs q B
  | box A => Occurs q A

/-- Every occurrence of `p` lies inside a part `box B`. -/
def Guarded (p : α) : Fm α → Prop
  | var r => r ≠ p
  | bot => True
  | imp A B => Guarded p A ∧ Guarded p B
  | box _ => True

lemma inst_inst (s : α → Fm β) (t : β → Fm γ) (A : Fm α) :
    inst t (inst s A) = inst (fun q => inst t (s q)) A := by
  induction A <;> simp_all [inst]

lemma inst_congr {s t : α → Fm β} {A : Fm α} (h : ∀ q, Occurs q A → s q = t q) :
    inst s A = inst t A := by
  induction A <;> simp_all [inst, Occurs]

lemma occurs_inst {s : α → Fm β} {r : β} {A : Fm α} :
    Occurs r (inst s A) ↔ ∃ q, Occurs q A ∧ Occurs r (s q) := by
  induction A with
  | var => simp [inst, Occurs]
  | bot => simp [inst, Occurs]
  | imp A B i j => simp only [inst, Occurs, i, j, or_and_right, exists_or]
  | box A i => simpa [inst, Occurs] using i

/-- The truth of a formula with `s q` in place of `q` is the truth of the formula itself for the
valuation that makes `q` true where `s q` is true. -/
lemma truth_inst (R : W → W → Prop) (V : β → Set W) (s : α → Fm β) (A : Fm α) (w : W) :
    Truth R V w (inst s A) ↔ Truth R (fun q => {v | Truth R V v (s q)}) w A := by
  induction A generalizing w with
  | var | bot => rfl
  | imp A B i j => simp only [inst, truth_imp, i, j]
  | box A i => simp only [inst, truth_box, i]

section
variable [DecidableEq α]
lemma truth_sub (R : W → W → Prop) (V : α → Set W) (p : α) (F A : Fm α) (w : W) :
    Truth R V w (sub p F A) ↔ Truth R (Function.update V p {v | Truth R V v F}) w A := by
  rw [sub, truth_inst]
  suffices h : (fun q => {v | Truth R V v (Function.update var p F q)}) =
      Function.update V p {v | Truth R V v F} by rw [h]
  funext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]
end

/-- In a transitive frame the truth at `w` depends only on the values of the variables of the
formula at `w` and at the states that `w` sees. -/
lemma truth_local {R : W → W → Prop} (tr : ∀ a b c, R a b → R b c → R a c) {V V' : α → Set W}
    {A : Fm α} {w : W}
    (h : ∀ q, Occurs q A → ∀ v, v = w ∨ R w v → (v ∈ V q ↔ v ∈ V' q)) :
    Truth R V w A ↔ Truth R V' w A := by
  induction A generalizing w with
  | var q => exact h q rfl w (.inl rfl)
  | bot => rfl
  | imp A B i j =>
    simp only [truth_imp, i fun q o => h q (.inl o), j fun q o => h q (.inr o)]
  | box A i =>
    refine forall₂_congr fun v r => i fun q o u k => h q o u (.inr ?_)
    rcases k with rfl | k
    exacts [r, tr _ _ _ r k]

/-- If `p` occurs only under boxes, the value of `p` at `w` itself is not used. -/
lemma truth_guarded {R : W → W → Prop} (tr : ∀ a b c, R a b → R b c → R a c) {V V' : α → Set W}
    {p : α} {A : Fm α} (g : Guarded p A) {w : W}
    (h : ∀ q, q ≠ p → Occurs q A → ∀ v, v = w ∨ R w v → (v ∈ V q ↔ v ∈ V' q))
    (h' : ∀ v, R w v → (v ∈ V p ↔ v ∈ V' p)) :
    Truth R V w A ↔ Truth R V' w A := by
  induction A with
  | var q => exact h q g rfl w (.inl rfl)
  | bot => rfl
  | imp A B i j =>
    simp only [truth_imp, i g.1 fun q n o => h q n (.inl o), j g.2 fun q n o => h q n (.inr o)]
  | box A i =>
    refine forall₂_congr fun v r => truth_local tr fun q o u k => ?_
    have r' : R w u := by
      rcases k with rfl | k
      exacts [r, tr _ _ _ r k]
    by_cases n : q = p
    · subst n; exact h' u r'
    · exact h q n o u (.inr r')

end Arche.Lessons.Modal.Substitution
