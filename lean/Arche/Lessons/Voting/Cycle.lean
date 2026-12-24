import Mathlib
namespace Arche.Lessons.Voting.Cycle
open Finset
open scoped Classical
variable {N X : Type} [Fintype N]

def Ordered (r : X → X → Prop) :=
  (∀ a b, r a b → ¬ r b a) ∧ (∀ a b, a ≠ b → r a b ∨ r b a) ∧
  ∀ a b c, r a b → r b c → r a c

def Maj (P : N → X → X → Prop) (a b : X) :=
  Fintype.card N < 2 * (univ.filter fun i => P i a b).card

-- 0,1,2 name x,y,z respectively. Smaller rank is better.
def ballot (i a b : Fin 3) := (a - i).val < (b - i).val
def count (a b : Fin 3) :=
  (univ.filter fun i : Fin 3 => (a - i).val < (b - i).val).card

lemma majority (a b : Fin 3) : Maj ballot a b ↔ 3 < 2 * count a b := by
  unfold Maj count ballot
  rw [Fintype.card_fin]
  congr!

lemma binary {k : ℕ} (n : Fintype.card N = 2*k+1)
    (P : N → Fin 2 → Fin 2 → Prop) (h : ∀ i, Ordered (P i)) :
    Ordered (Maj P) := by
  have self (a) : ¬ Maj P a a := by
    have e (i) : ¬ P i a a := fun u => (h i).1 a a u u
    simp [Maj,e]
  have splitVote (a b) (ne : a ≠ b) : Maj P b a ↔ ¬ Maj P a b := by
    have eq : (univ.filter fun i => P i b a) = univ.filter fun i => ¬ P i a b := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨(h i).1 b a,fun u => ((h i).2.1 a b ne).resolve_left u⟩
    have t := card_filter_add_card_filter_not (s := univ) (fun i => P i a b)
    rw [card_univ] at t
    unfold Maj
    rw [eq]
    omega
  have asym (a b) (u : Maj P a b) : ¬ Maj P b a := by
    by_cases ne : a = b
    · subst b; exact self a
    exact fun v => (splitVote a b ne).mp v u
  refine ⟨asym, ?_, ?_⟩
  · intro a b ne; rw [splitVote a b ne]; tauto
  intro a b c u v
  have eq : a = b ∨ b = c ∨ c = a := by omega
  rcases eq with e|e|e
  · subst a; exact v
  · subst c; exact u
  · subst c; exact False.elim (asym a b u v)

/-- comb.choices.eg-cycle -/
theorem cycle :
    (∀ i, Ordered (ballot i)) ∧
    count 0 1 = 2 ∧ count 1 2 = 2 ∧ count 2 0 = 2 ∧ ¬ Ordered (Maj ballot) ∧
    (∀ (P : N → X → X → Prop) a b, Nonempty N → (∀ i, P i a b) → Maj P a b) ∧
    (∀ (P Q : N → X → X → Prop) a b, (∀ i, P i a b ↔ Q i a b) →
      (Maj P a b ↔ Maj Q a b)) ∧
    (∀ k, Fintype.card N = 2*k+1 → ∀ P : N → Fin 2 → Fin 2 → Prop,
      (∀ i, Ordered (P i)) → Ordered (Maj P)) := by
  have xy : count 0 1 = 2 := by decide
  have yz : count 1 2 = 2 := by decide
  have zx : count 2 0 = 2 := by decide
  refine ⟨?_,xy,yz,zx,?_,?_,?_,fun _ n => binary n⟩
  · unfold Ordered ballot; decide
  · intro h
    have x := (majority 0 1).mpr (by omega)
    have y := (majority 1 2).mpr (by omega)
    have z := (majority 2 0).mpr (by omega)
    exact h.1 2 0 z (h.2.2 0 1 2 x y)
  · intro P a b hn hp
    have := Fintype.card_pos (α := N)
    simp [Maj,hp]; omega
  · intro P Q a b eq
    unfold Maj
    simp_rw [eq]
end Arche.Lessons.Voting.Cycle
