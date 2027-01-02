import Mathlib
namespace Arche.Lessons.Astra.ClaimsChoice1.Inside
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {X : Type*}

def first (S : Set X) : List X → X → Prop
  | [], _ => False
  | x::l, y => (x ∉ S ∧ y = x) ∨ (x ∈ S ∧ first S l y)

lemma fresh (em : ∀ p : Prop, p ∨ ¬p) (S : Set X) (l : List X)
    (miss : ¬ ∀ x ∈ l, x ∈ S) : ∃! x, first S l x ∧ x ∉ S := by
  induction l with
  | nil => exact (miss fun x hx => (List.not_mem_nil hx).elim).elim
  | cons y l ih =>
    rcases em (y ∈ S) with h|h
    · have m : ¬ ∀ x ∈ l, x ∈ S := by
        intro sub
        apply miss
        intro x hx
        rcases List.mem_cons.mp hx with rfl|e
        · exact h
        · exact sub x e
      simpa only [first,h,not_true_eq_false,false_and,false_or,true_and] using ih m
    · refine ⟨y,⟨Or.inl ⟨h,rfl⟩,h⟩,?_⟩
      intro z hz
      exact hz.1.elim (fun p => p.2) (fun p => (h p.1).elim)

def seen (s : ℕ → List X) : ℕ → Set X
  | 0 => ∅
  | n+1 => {x | x ∈ seen s n ∨ first (seen s n) (s n) x ∧ x ∉ seen s n}

theorem certificate (em : ∀ p : Prop, p ∨ ¬p) (s : ℕ → List X)
    (len : ∀ n, (s n).length = n+1) (nd : ∀ n, (s n).Nodup) :
    ∃ R : ℕ → X → Prop, (∀ n, ∃! x, R n x) ∧
      ∀ i j x, R i x → R j x → i = j := by
  let R (n : ℕ) (x : X) := first (seen s n) (s n) x ∧ x ∉ seen s n
  have get (n : ℕ) (l : List X) (sz : l.length = n) (rep : ∀ x, x ∈ seen s n ↔ x ∈ l) :
      ∃! x, R n x := by
    apply fresh em
    intro h
    have sub : s n ⊆ l := fun {x} hx => (rep x).mp (h x hx)
    have e := ((nd n).subperm sub).length_le
    rw [len,sz] at e
    exact Nat.not_succ_le_self _ e
  have data (n) : ∃ l : List X, l.length = n ∧ ∀ x, x ∈ seen s n ↔ x ∈ l := by
    induction n with
    | zero => exact ⟨[],rfl,fun x => by simp [seen]⟩
    | succ n ih =>
      obtain ⟨l,sz,rep⟩ := ih
      obtain ⟨x,hx,u⟩ := get n l sz rep
      refine ⟨x::l,by rw [List.length_cons,sz], fun y => ?_⟩
      rw [List.mem_cons]
      change (y ∈ seen s n ∨ R n y) ↔ _
      exact ⟨fun h => h.elim (fun e => Or.inr ((rep y).mp e)) (fun e => Or.inl (u y e)),
        fun h => h.elim (fun e => Or.inr (e.symm ▸ hx)) (fun e => Or.inl ((rep y).mpr e))⟩
  have earlier {i j} (x : X) (hi : R i x) (lt : i < j) : x ∈ seen s j := by
    induction j,lt using Nat.le_induction with
    | base => exact Or.inr hi
    | succ j _ ih => exact Or.inl ih
  refine ⟨R,fun n => ?_,fun i j x hi hj => ?_⟩
  · obtain ⟨l,sz,rep⟩ := data n
    exact get n l sz rep
  · exact Nat.le_antisymm (Nat.le_of_not_gt fun h => hi.2 (earlier x hj h))
      (Nat.le_of_not_gt fun h => hj.2 (earlier x hi h))


end
end Arche.Lessons.Astra.ClaimsChoice1.Inside
