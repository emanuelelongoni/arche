import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Tables

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Tables
open Shared

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p i && every p i

def check (n t : ℕ) : Bool :=
  let m := op n t
  every (fun a =>
    (m a 0 == a) && (m 0 a == a) && !(every (fun b => m b a != 0) n) &&
    every (fun b => every (fun c => m (m a b) c == m a (m b c)) n) n) n

theorem every_true (p : ℕ → Bool) (n : ℕ) :
    every p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hn,h⟩ i hi => if e : i = n then e ▸ hn else h i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

@[instance_reducible] private noncomputable def groupOf {α : Type} (m : α → α → α) (z : α)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (left : ∀ a, m z a = a) (right : ∀ a, m a z = a) (inv : ∀ a, ∃ b, m b a = z) :
    Group α where
  mul := m
  one := z
  inv := fun a => (inv a).choose
  mul_assoc := assoc
  one_mul := left
  mul_one := right
  inv_mul_cancel := fun a => (inv a).choose_spec

theorem model (n t : ℕ) (hn : 0 < n) (h : check n t = true) :
    ∃ M : Model n, ∃ e : M.carrier ≃ Fin n,
      ∀ a b, (e (a*b)).val = op n t (e a).val (e b).val := by
  simp only [check, every_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, bne_iff_ne] at h
  let m := fun a b : Fin n => (⟨op n t a b, Nat.mod_lt _ hn⟩ : Fin n)
  let z : Fin n := ⟨0,hn⟩
  have hi (a : Fin n) : ∃ b, m b a = z := by
    have he := (h a a.isLt).1.2
    push Not at he
    obtain ⟨b,hb,hba⟩ := he
    exact ⟨⟨b,hb⟩, Fin.ext hba⟩
  let law := groupOf m z
    (fun a b c => Fin.ext ((h a a.isLt).2 b b.isLt c c.isLt))
    (fun a => Fin.ext (h a a.isLt).1.1.2) (fun a => Fin.ext (h a a.isLt).1.1.1) hi
  exact ⟨⟨Fin n,law,inferInstance,Nat.card_fin n⟩, Equiv.refl _, fun _ _ => rfl⟩

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem checked8 : every (fun i => check 8 (table 8 i)) 5 = true := by decide +kernel
theorem checked12 : every (fun i => check 12 (table 12 i)) 5 = true := by decide +kernel
theorem checked24_0 : check 24 (table 24 0) = true := by decide +kernel
theorem checked24_1 : check 24 (table 24 1) = true := by decide +kernel
theorem checked24_2 : check 24 (table 24 2) = true := by decide +kernel
theorem checked24_3 : check 24 (table 24 3) = true := by decide +kernel
theorem checked24_4 : check 24 (table 24 4) = true := by decide +kernel
theorem checked24_5 : check 24 (table 24 5) = true := by decide +kernel
theorem checked24_6 : check 24 (table 24 6) = true := by decide +kernel
theorem checked24_7 : check 24 (table 24 7) = true := by decide +kernel
theorem checked24_8 : check 24 (table 24 8) = true := by decide +kernel
theorem checked24_9 : check 24 (table 24 9) = true := by decide +kernel
theorem checked24_10 : check 24 (table 24 10) = true := by decide +kernel
theorem checked24_11 : check 24 (table 24 11) = true := by decide +kernel
theorem checked24_12 : check 24 (table 24 12) = true := by decide +kernel
theorem checked24_13 : check 24 (table 24 13) = true := by decide +kernel
theorem checked24_14 : check 24 (table 24 14) = true := by decide +kernel

theorem valid (n i : ℕ) (h : n=8 ∧ i<5 ∨ n=12 ∧ i<5 ∨ n=24 ∧ i<15) :
    ∃ M : Model n, ∃ e : M.carrier ≃ Fin n,
      ∀ a b, (e (a*b)).val = op n (table n i) (e a).val (e b).val := by
  apply model _ _ (by omega)
  rcases h with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  · exact (every_true _ _).mp checked8 i hi
  · exact (every_true _ _).mp checked12 i hi
  · interval_cases i
    · exact checked24_0
    · exact checked24_1
    · exact checked24_2
    · exact checked24_3
    · exact checked24_4
    · exact checked24_5
    · exact checked24_6
    · exact checked24_7
    · exact checked24_8
    · exact checked24_9
    · exact checked24_10
    · exact checked24_11
    · exact checked24_12
    · exact checked24_13
    · exact checked24_14

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Tables
