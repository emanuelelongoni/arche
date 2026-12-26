import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Tables

open Relation
abbrev Table := Matrix (Fin 2) (Fin 2) ℝ

def Positive (A : Table) := ∀ i j, 0 < A i j

noncomputable def ratio (A : Table) := (A 0 0 * A 1 1) / (A 0 1 * A 1 0)

def Step (A B : Table) := ∃ k : Fin 2, ∃ t : ℝ, 0 < t ∧
  ((∀ i j, B i j = (if i = k then t else 1) * A i j) ∨
   (∀ i j, B i j = (if j = k then t else 1) * A i j))

lemma reverse {A B : Table} (h : Step A B) : Step B A := by
  obtain ⟨k,t,ht,h⟩ := h
  refine ⟨k,t⁻¹,inv_pos.mpr ht,?_⟩
  rcases h with h | h
  · left
    intro i j
    rw [h]
    split <;> simp [ht.ne']
  · right
    intro i j
    rw [h]
    split <;> simp [ht.ne']

lemma invariant {A B : Table} (h : Step A B) : ratio A = ratio B := by
  obtain ⟨k,t,ht,h⟩ := h
  unfold ratio
  rcases h with h | h <;> fin_cases k <;> simp [h] <;> ring_nf <;> field_simp

lemma normal (A : Table) (ha : Positive A) :
    ReflTransGen Step A !![ratio A,1;1,1] := by
  have hs := ha 1 1
  have hr := ha 1 0
  have hq := ha 0 1
  let B : Table := !![A 0 0,A 0 1;A 1 0 / A 1 1,1]
  let C : Table := !![A 0 0 * (A 1 1 / A 1 0),A 0 1;1,1]
  have h1 : Step A B := by
    refine ⟨1,(A 1 1)⁻¹, by positivity, Or.inl ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B,hs.ne',div_eq_mul_inv]
    ring
  have h2 : Step B C := by
    refine ⟨0,A 1 1 / A 1 0, by positivity, Or.inr ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B,C,mul_comm]
    field_simp
  have h3 : Step C !![ratio A,1;1,1] := by
    refine ⟨0,(A 0 1)⁻¹, by positivity, Or.inl ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C,ratio,hq.ne']
    field_simp
  exact ((ReflTransGen.single h1).tail h2).tail h3

theorem certificate (A B : Table) (ha : Positive A) (hb : Positive B) :
    ReflTransGen Step A B ↔ ratio A = ratio B := by
  constructor
  · intro h
    clear hb
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (invariant h)
  · intro h
    have H := normal A ha
    rw [h] at H
    apply H.trans
    have rev {X Y : Table} (hy : ReflTransGen Step X Y) : ReflTransGen Step Y X := by
      induction hy with
      | refl => exact .refl
      | tail _ e ih => exact ih.head (reverse e)
    exact rev (normal B hb)

end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Tables
