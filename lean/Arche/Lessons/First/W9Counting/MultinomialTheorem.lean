import Arche.Lessons.First.W9Counting.Multinomial
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The multinomial theorem

A power of a sum is multiplied out into words, and the words with equal letter counts are collected
(`comb.tally.multinomial-theorem`). The coefficient is the number of words. The ring need not be
commutative.
-/

namespace Arche.Lessons.First.W9Counting.MultinomialTheorem

open Finset Multinomial

variable {R : Type*} [Ring R] {r : ℕ}

/-- The product `x_{w₁} x_{w₂} ⋯ x_{wₙ}` that belongs to a word, in this order. -/
def wordProduct (x : Fin r → R) {n : ℕ} (w : Fin n → Fin r) : R :=
  (List.ofFn fun p => x (w p)).prod

/-- The product `x₁ ^ k₁ ⋯ xᵣ ^ kᵣ`, in this order. -/
def powerProduct (x : Fin r → R) (k : Fin r → ℕ) : R := (List.ofFn fun i => x i ^ k i).prod

/-- How often each letter occurs in a word. -/
noncomputable def counts {n : ℕ} (w : Fin n → Fin r) (i : Fin r) : ℕ := Nat.card {p // w p = i}

theorem sum_counts {n : ℕ} (w : Fin n → Fin r) : ∑ i, counts w i = n := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv w)
  rw [Nat.card_sigma, Nat.card_fin] at h
  exact h

/-- Step 1. Multiply out: no commutativity is used. -/
theorem multiply_out (x : Fin r → R) (n : ℕ) :
    (∑ i, x i) ^ n = ∑ w : Fin n → Fin r, wordProduct x w := by
  induction n with
  | zero => simp [wordProduct]
  | succ n ih =>
    rw [pow_succ, ih, sum_mul_sum, sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin r) _ _ fun a => ?_
    rw [wordProduct, wordProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp

/-- Step 2. If the elements commute, the product of a word depends only on the letter counts. The
product is computed in the commutative subring that the elements generate. -/
theorem wordProduct_eq (x : Fin r → R) (hx : ∀ i j, x i * x j = x j * x i) {n : ℕ}
    (w : Fin n → Fin r) : wordProduct x w = powerProduct x (counts w) := by
  let S := Subring.closure (Set.range x)
  have hS : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact fun _ => hx i j)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hS.is_comm.comm }
  let y (i : Fin r) : S := ⟨x i, Subring.subset_closure ⟨i, rfl⟩⟩
  have h : ∏ p, y (w p) = ∏ i, y i ^ counts w i := by
    rw [← Fintype.prod_fiberwise' w y]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_const, card_univ, counts, Nat.card_eq_fintype_card]
  rw [← List.prod_ofFn, ← List.prod_ofFn] at h
  have h' := congrArg S.subtype h
  have e1 := map_list_prod S.subtype (List.ofFn fun p => y (w p))
  have e2 := map_list_prod S.subtype (List.ofFn fun i => y i ^ counts w i)
  rw [List.map_ofFn] at e1 e2
  exact e1.symm.trans (h'.trans e2)

/-- `comb.tally.multinomial-theorem.proof`, the formula. The sum runs over all `(k₁, …, kᵣ)` with
`k₁ + ⋯ + kᵣ = n`, and the coefficient is the number of words with these letter counts. -/
theorem multinomial_theorem (x : Fin r → R) (hx : ∀ i j, x i * x j = x j * x i) (n : ℕ) :
    (∑ i, x i) ^ n =
      ∑ k ∈ piAntidiag (univ : Finset (Fin r)) n, (multinom n k : R) * powerProduct x k := by
  classical
  rw [multiply_out, ← sum_fiberwise_of_maps_to (t := piAntidiag univ n) (g := counts)
    fun w _ => by simp [mem_piAntidiag, sum_counts]]
  refine sum_congr rfl fun k _ => ?_
  have hk : #{w : Fin n → Fin r | counts w = k} = multinom n k := by
    rw [multinom, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => funext_iff)
  rw [← hk, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun w hw => ?_
  rw [wordProduct_eq x hx, (mem_filter.1 hw).2]

/-- The index set of the sum: all `(k₁, …, kᵣ)` with sum `n`. -/
theorem mem_index (n : ℕ) (k : Fin r → ℕ) :
    k ∈ piAntidiag (univ : Finset (Fin r)) n ↔ ∑ i, k i = n := by simp [mem_piAntidiag]

/-- `comb.tally.multinomial-theorem.proof`, Step 3: the coefficients add up to `r ^ n`. -/
theorem sum_coefficients (r n : ℕ) :
    ∑ k ∈ piAntidiag (univ : Finset (Fin r)) n, multinom n k = r ^ n := by
  have h := multinomial_theorem (R := ℤ) (r := r) (fun _ => 1) (fun _ _ => rfl) n
  simp only [powerProduct, one_pow, List.prod_ofFn, prod_const_one, mul_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact_mod_cast h.symm

/-- `comb.tally.multinomial-theorem.proof`: the formula for `(x₁ + ⋯ + xᵣ) ^ n` in a ring in which
the `xᵢ` commute with each other, and the sum of its coefficients. -/
theorem full (x : Fin r → R) (hx : ∀ i j, x i * x j = x j * x i) (n : ℕ) :
    (∑ i, x i) ^ n =
      ∑ k ∈ piAntidiag (univ : Finset (Fin r)) n, (multinom n k : R) * powerProduct x k ∧
    ∑ k ∈ piAntidiag (univ : Finset (Fin r)) n, multinom n k = r ^ n :=
  ⟨multinomial_theorem x hx n, sum_coefficients r n⟩

end Arche.Lessons.First.W9Counting.MultinomialTheorem
