import Mathlib
import Arche.Developments.AllSignsPlus.Claim2

namespace Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus1.Hollow

open Matrix

def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem detM (n : ℕ) (hn : 1 ≤ n) :
    (M n).det = (-1 : ℤ)^(n-1) * ((n:ℤ)-1) := by
  let u : Matrix (Fin n) Unit ℤ := Matrix.of fun _ _ => 1
  let v : Matrix Unit (Fin n) ℤ := Matrix.of fun _ _ => 1
  have e : M n = -(1 - u * v) := by
    ext i j
    by_cases h : i = j <;> simp [M,u,v,Matrix.mul_apply,h]
  rw [e,det_neg,det_one_sub_mul_comm,det_unique,Fintype.card_fin]
  have val : (1 - v * u : Matrix Unit Unit ℤ) default default = 1 - (n:ℤ) := by
    simp [Matrix.mul_apply,u,v]
  rw [val,show (-1:ℤ)^n = (-1:ℤ)^(n-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel hn]]
  ring

lemma per (n : ℕ) : (M n).permanent = Nat.card (derangements (Fin n)) := by
  classical
  have value (σ : Equiv.Perm (Fin n)) :
      ∏ i, M n (σ i) i = if σ ∈ derangements (Fin n) then (1:ℤ) else 0 := by
    by_cases h : σ ∈ derangements (Fin n)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => ite_eq_right (h i)
    · rw [ite_eq_right h]
      change ¬ ∀ x, σ x ≠ x at h
      push Not at h
      obtain ⟨x,hx⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_left hx)
  rw [Matrix.permanent]
  simp only [value,Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma parity (n : ℕ) (hd : (M n).det = (-1 : ℤ)^(n-1) * ((n:ℤ)-1)) :
    Odd (Nat.card (derangements (Fin n))) ↔ Even n := by
  have e := Arche.Developments.AllSignsPlus.Claim2.even_iff (M n)
  rw [per, hd, Int.even_mul, Int.even_pow, Int.even_sub] at e
  simp at e
  simpa using not_congr e

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (M n).permanent = Nat.card (derangements (Fin n)) ∧
    (M n).det = (-1 : ℤ)^(n-1) * ((n:ℤ)-1) ∧
    (Odd (Nat.card (derangements (Fin n))) ↔ Even n) :=
  ⟨per n,detM n hn,parity n (detM n hn)⟩

end Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus1.Hollow
