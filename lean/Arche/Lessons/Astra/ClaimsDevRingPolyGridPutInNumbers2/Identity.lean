import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Identity

section Plane

open MvPolynomial

abbrev Plane := Fin 2 → ℝ

def Enough (S : Set Plane) : Prop :=
  ∀ p : MvPolynomial (Fin 2) ℝ, (∀ a ∈ S, eval a p = 0) → p = 0

private theorem grid {s : Set ℝ} (hs : s.Infinite) : Enough {a | ∀ i, a i ∈ s} := by
  intro p h
  apply MvPolynomial.funext_set (fun _ => s) (fun _ => hs)
  intro x hx
  rw [map_zero]
  exact h x (fun i => hx i (Set.mem_univ _))

theorem enough_zeros :
    ¬ Enough {a | a 0 ^ 2 + a 1 ^ 2 = 1} ∧
    Enough {a | ∀ i, ∃ n : ℤ, (n : ℝ) = a i} ∧
    ¬ Enough {a | ∃ n : ℤ, a 0 = n ∧ a 1 = (n : ℝ) ^ 2} ∧
    Enough {a | ∀ i, 0 ≤ a i ∧ a i ≤ 1} ∧
    ¬ Enough {a | a 1 = 0 ∨ a 1 = 1} := by
  refine ⟨?_, grid (s := Set.range (Int.cast : ℤ → ℝ))
    (Set.infinite_range_of_injective Int.cast_injective), ?_,
    grid (s := Set.Icc 0 1) (Set.Icc_infinite zero_lt_one), ?_⟩
  · intro h
    have hz := h (X 0 ^ 2 + X 1 ^ 2 - 1) (fun a ha => by simp [show a 0 ^ 2 + a 1 ^ 2 = 1 from ha])
    have e := congrArg (eval (fun _ => (0 : ℝ))) hz
    norm_num at e
  · intro h
    have hz := h (X 1 - X 0 ^ 2) (by
      rintro a ⟨n,hx,hy⟩
      simp [hx,hy])
    have e := congrArg (eval (fun _ => (2 : ℝ))) hz
    norm_num at e
  · intro h
    have hz := h (X 1 * (X 1 - 1)) (by
      rintro a (ha|ha) <;> simp [ha])
    have e := congrArg (eval (fun _ => (2 : ℝ))) hz
    norm_num at e

end Plane

open Polynomial

def Determines (K : Type*) [Field K] : Prop :=
  ∀ p q : K[X], (∀ a : K, p.eval a = q.eval a) → p = q

private theorem infinite_case (K : Type*) [Field K] [Infinite K] : Determines K := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono fun a _ => h a

private theorem finite_case (K : Type*) [Field K] [Fintype K] :
    (∏ a : K, (X - C a : K[X])) = X ^ Fintype.card K - X ∧
    (∏ a : K, (X - C a : K[X])) ≠ 0 ∧
    (∀ a : K, eval a (∏ b : K, (X - C b : K[X])) = 0) ∧ ¬ Determines K := by
  have hn : 1 < Fintype.card K := Fintype.one_lt_card
  have hm : (X ^ Fintype.card K - X : K[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hn
  have he : (∏ a : K, (X - C a : K[X])) = X ^ Fintype.card K - X := by
    have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
      rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X hn]
      rfl)
    rw [FiniteField.roots_X_pow_card_sub_X] at e
    exact e
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hn
  have hz : ∀ a : K, eval a (X ^ Fintype.card K - X) = 0 := by
    intro a
    simp [FiniteField.pow_card]
  rw [he]
  exact ⟨rfl,hne,hz,fun h => hne (h _ 0 (fun a => (hz a).trans eval_zero.symm))⟩

theorem same_values :
    Determines ℚ ∧
    (∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = 5 →
      ¬ Determines K ∧ (∏ a : K, (X - C a : K[X])) = X ^ 5 - X) ∧
    Determines ℂ ∧
    (∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = 4 → ¬ Determines K) ∧
    (∀ (K : Type*) [Field K] [Infinite K], Determines K) ∧
    (∀ (K : Type*) [Field K] [Fintype K],
      (∏ a : K, (X - C a : K[X])) ≠ 0 ∧
      (∀ a : K, eval a (∏ b : K, (X - C b : K[X])) = 0) ∧ ¬ Determines K) := by
  let : Infinite ℂ := Infinite.of_injective (fun x : ℝ => (x : ℂ)) Complex.ofReal_injective
  exact ⟨infinite_case ℚ, fun K _ _ h => ⟨(finite_case K).2.2.2, by rw [(finite_case K).1,h]⟩,
    infinite_case ℂ, fun K _ _ _ => (finite_case K).2.2.2, fun K _ _ => infinite_case K,
    fun K _ _ => (finite_case K).2⟩

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Identity
