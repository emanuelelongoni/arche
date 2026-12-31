import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Prenex
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Semantics
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

inductive InFront : {n : ℕ} → ℕ → Form n → Prop
  | matrix {n : ℕ} {A : Form n} : QF A → InFront 0 A
  | all {n k : ℕ} {A : Form (n+1)} : InFront k A → InFront (k+1) (.all A)
  | ex {n k : ℕ} {A : Form (n+1)} : InFront k A → InFront (k+1) (.ex A)

variable {M : Str X} {A B : Form n}

lemma InFront.sub (h : InFront k A) (σ : V n → Term m) : InFront k (A.sub σ) := by
  induction h generalizing m with
  | matrix u => exact .matrix (u.sub σ)
  | all _ ih => exact .all (ih _)
  | ex _ ih => exact .ex (ih _)

lemma weakened (M : Str X) (A : Form n) (a : Vec X n) (x : X) :
    M.sat (Fin.snoc a x) (A.sub wk) ↔ M.sat a A := by
  rw [sat_sub]
  simp only [wk,Str.val,Fin.snoc_castSucc]

def op (d : Bool) (p q : Prop) := if d then p ∧ q else p ∨ q

lemma op_comm (d : Bool) (p q : Prop) : op d p q ↔ op d q p := by
  cases d <;> simp [op,and_comm,or_comm]

lemma all_out (M : Str X) (d : Bool) (P : X → Prop) (q : Prop) :
    (∀ x, op d (P x) q) ↔ op d (∀ x, P x) q := by
  let : Nonempty X := ⟨M.zero⟩
  cases d <;> by_cases h : q <;> simp [op,h]

lemma ex_out (M : Str X) (d : Bool) (P : X → Prop) (q : Prop) :
    (∃ x, op d (P x) q) ↔ op d (∃ x, P x) q := by
  let : Nonempty X := ⟨M.zero⟩
  cases d <;> by_cases h : q <;> simp [op,h]

def Combined (M : Str X) (d : Bool) (A B : Form n) : Prop :=
  ∃ k, ∃ (C : Form n), InFront k C ∧ ∀ a, M.sat a C ↔ op d (M.sat a A) (M.sat a B)

variable {d : Bool}

lemma Combined.swap (h : Combined M d A B) : Combined M d B A := by
  obtain ⟨k,C,v,e⟩ := h
  exact ⟨k,C,v,fun a => (e a).trans (op_comm _ _ _)⟩

lemma Combined.all {C : Form (n+1)} (h : Combined M d C (B.sub wk)) :
    Combined M d (.all C) B := by
  obtain ⟨k,D,v,e⟩ := h
  refine ⟨_,_,InFront.all v,fun a => ?_⟩
  simp only [Str.sat,e,weakened]
  exact all_out M _ _ _

lemma Combined.ex {C : Form (n+1)} (h : Combined M d C (B.sub wk)) :
    Combined M d (.ex C) B := by
  obtain ⟨k,D,v,e⟩ := h
  refine ⟨_,_,InFront.ex v,fun a => ?_⟩
  simp only [Str.sat,e,weakened]
  exact ex_out M _ _ _

lemma combine_matrix (M : Str X) (d : Bool) (h : InFront k A) (u : QF B) :
    Combined M d A B := by
  induction h with
  | matrix v =>
    cases d
    · exact ⟨_,_,.matrix (.or v u),fun _ => Iff.rfl⟩
    · exact ⟨_,_,.matrix (.and v u),fun _ => Iff.rfl⟩
  | all _ ih => exact (ih (u.sub wk)).all
  | ex _ ih => exact (ih (u.sub wk)).ex

lemma combine (M : Str X) (d : Bool) (h : InFront k A) (u : InFront m B) :
    Combined M d A B := by
  induction h with
  | matrix v => exact (combine_matrix M d u v).swap
  | all _ ih => exact (ih (u.sub wk)).all
  | ex _ ih => exact (ih (u.sub wk)).ex

/-- Move the quantifiers out across both connectives. The other
formula is weakened at every move, so no free variable is captured. -/
theorem normalize (M : Str X) (A : Form n) :
    ∃ k, ∃ (B : Form n), InFront k B ∧ ∀ a, M.sat a B ↔ M.sat a A := by
  induction A with
  | eq s t => exact ⟨_,_,.matrix (.eq s t),fun _ => Iff.rfl⟩
  | ne s t => exact ⟨_,_,.matrix (.ne s t),fun _ => Iff.rfl⟩
  | and A B ih jh =>
    obtain ⟨_,_,p,e⟩ := ih
    obtain ⟨_,_,q,f⟩ := jh
    obtain ⟨k,C,u,v⟩ := combine M true p q
    exact ⟨k,C,u,fun a => (v a).trans (and_congr (e a) (f a))⟩
  | or A B ih jh =>
    obtain ⟨_,_,p,e⟩ := ih
    obtain ⟨_,_,q,f⟩ := jh
    obtain ⟨k,C,u,v⟩ := combine M false p q
    exact ⟨k,C,u,fun a => (v a).trans (or_congr (e a) (f a))⟩
  | all A ih =>
    obtain ⟨_,_,p,e⟩ := ih
    exact ⟨_,_,.all p,fun _ => forall_congr' fun _ => e _⟩
  | ex A ih =>
    obtain ⟨_,_,p,e⟩ := ih
    exact ⟨_,_,.ex p,fun _ => exists_congr fun _ => e _⟩

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Prenex
