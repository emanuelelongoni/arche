import Arche.Lessons.Astra.LinearBorelAndBruhat1.Common
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Reduction
open Matrix Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
variable {F : Type*} [Field F] {n : ℕ}
local notation "E" => Matrix.GeneralLinearGroup.transvection

def shears (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  {g | ∃ (i j : Fin n) (h : i < j) (c : F), w.symm j < w.symm i ∧ g = E i j h.ne c}

lemma unit {i j : Fin n} (h : i < j) (c : F) : E i j h.ne c ∈ U F n := by
  rw [mem_U]
  constructor
  · intro a b hab
    change Matrix.transvection i j c a b = 0
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    grind
  · intro a
    change Matrix.transvection i j c a a = 1
    simp [Matrix.transvection, Matrix.single_apply]
    grind

lemma rows (m : GL (Fin n) F) (p : Fin n) (c : Fin n → F) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, i < p) :
    ∃ u ∈ U F n, (∀ w : Equiv.Perm (Fin n), (∀ i ∈ s, w.symm p < w.symm i) →
      u ∈ Subgroup.closure (shears F w)) ∧
    ∀ i j, (u * m).val i j = m.val i j + (if i ∈ s then c i else 0) * m.val p j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(U F n).one_mem,fun _ _ => Subgroup.one_mem _, by simp⟩
  | @insert i s hi ih =>
    have ip := hs i (by simp)
    obtain ⟨u,hu,cl,act⟩ := ih (fun a ha => hs a (by simp [ha]))
    refine ⟨E i p ip.ne (c i) * u,(U F n).mul_mem (unit ip _) hu,?_,?_⟩
    · intro w hw
      apply Subgroup.mul_mem _ _ (cl w fun a ha => hw a (by simp [ha]))
      exact Subgroup.subset_closure ⟨i,p,ip,c i,hw i (by simp),rfl⟩
    · intro a b
      rw [mul_assoc]
      change (Matrix.transvection i p (c i) * (u * m).val) a b = _
      by_cases eq : a = i
      · subst a
        have pn : p ∉ s := by intro hp;exact lt_irrefl _ (hs p hp)
        rw [transvection_mul_apply_same,act,act]
        simp [hi,pn]
      · rw [transvection_mul_apply_of_ne _ _ eq,act]
        simp [eq]

lemma columns (m : GL (Fin n) F) (p : Fin n) (c : Fin n → F) (s : Finset (Fin n))
    (hs : ∀ j ∈ s, p < j) :
    ∃ u ∈ U F n,
    ∀ i j, (m * u).val i j = m.val i j + (if j ∈ s then c j else 0) * m.val i p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(U F n).one_mem,by simp⟩
  | @insert j s hj ih =>
    have pj := hs j (by simp)
    obtain ⟨u,hu,act⟩ := ih (fun a ha => hs a (by simp [ha]))
    refine ⟨u * E p j pj.ne (c j),(U F n).mul_mem hu (unit pj _),?_⟩
    intro a b
    rw [← mul_assoc]
    change ((m * u).val * Matrix.transvection p j (c j)) a b = _
    by_cases eq : b = j
    · subst b
      have pn : p ∉ s := by intro hp;exact lt_irrefl _ (hs p hp)
      rw [mul_transvection_apply_same,act,act]
      simp [hj,pn]
    · rw [mul_transvection_apply_of_ne _ _ eq,act]
      simp [eq]
#check Matrix.transvection_mul_apply_of_ne
#check Matrix.mul_transvection_apply_of_ne
#check Matrix.mul_diagonal
#check Units.mkOfInvertible
