import Mathlib

namespace Arche.Lessons.Astra.ClaimsShareSecret1.Liar
open Polynomial Finset
noncomputable section

variable {p : ℕ}

def matchesAt (x y : Fin 5 → ZMod p) (f : (ZMod p)[X]) : Finset (Fin 5) :=
  univ.filter fun i => f.eval (x i) = y i

def errors (x y : Fin 5 → ZMod p) (f : (ZMod p)[X]) : Finset (Fin 5) :=
  univ.filter fun i => f.eval (x i) ≠ y i

def uniqueFit (x y : Fin 5 → ZMod p) (f : (ZMod p)[X]) : Prop :=
  f.natDegree ≤ 2 ∧ 4 ≤ (matchesAt x y f).card ∧
  ∀ g : (ZMod p)[X], g.natDegree ≤ 2 → 4 ≤ (matchesAt x y g).card → g = f

lemma recovery [Fact p.Prime] (x y : Fin 5 → ZMod p) (hx : Function.Injective x)
    (f : (ZMod p)[X]) (hf : f.natDegree ≤ 2) (he : (errors x y f).card ≤ 1) :
    uniqueFit x y f := by
  have total : (matchesAt x y f).card + (errors x y f).card = 5 := by
    unfold matchesAt errors
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  refine ⟨hf, by omega, ?_⟩
  intro g hg hm
  let S := matchesAt x y f ∩ matchesAt x y g
  have size : 3 ≤ S.card := by
    have u := card_le_univ (matchesAt x y f ∪ matchesAt x y g)
    rw [Fintype.card_fin] at u
    have c := card_union_add_card_inter (matchesAt x y f) (matchesAt x y g)
    unfold S
    omega
  apply eq_of_natDegree_lt_card_of_eval_eq' g f (S.image x)
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact (mem_filter.mp b).2.trans (mem_filter.mp a).2.symm
  rw [card_image_of_injective _ hx]
  omega

def places : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]

def reports : Fin 5 → ZMod 11 := ![8, 3, 5, 10, 0]

def answer : (ZMod 11)[X] := 4 + 3 * X + X^2

lemma wrong : errors places reports answer = {2} := by
  ext i
  simp only [errors, mem_filter, mem_univ, true_and, mem_singleton, answer,
    eval_add, eval_ofNat, eval_mul, eval_pow, eval_X]
  fin_cases i <;> decide

theorem liar :
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ x y : Fin 5 → ZMod p, Function.Injective x →
      ∀ f : (ZMod p)[X], f.natDegree ≤ 2 → (errors x y f).card ≤ 1 → uniqueFit x y f) ∧
    uniqueFit places reports answer ∧ (errors places reports answer).image places = {3} ∧
    answer.eval 3 = 0 ∧ answer.eval 0 = 4 := by
  refine ⟨fun _ _ _ => recovery, ?_, ?_, ?_, ?_⟩
  · haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    apply recovery
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · unfold answer
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        exact natDegree_mul_le.trans (by simp)
      simp
    rw [wrong,card_singleton]
  · rw [wrong,image_singleton]
    rfl
  · simp only [answer,eval_add,eval_mul,eval_ofNat,eval_X,eval_pow]
    decide
  simp [answer]

end
end Arche.Lessons.Astra.ClaimsShareSecret1.Liar
