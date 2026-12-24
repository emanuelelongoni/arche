import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Exponential generating functions: the product divides a set, the derivative adds an element
-/

namespace Arche.Lessons.First.W9Series.Labelled

open PowerSeries Finset

noncomputable section

section Series

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `comb.genfun.exponential`: the series `∑ f_n X^n / n!`. -/
def egf (f : ℕ → R) : R⟦X⟧ := mk fun n => f n * algebraMap ℚ R (1 / n.factorial)

lemma coeff_egf (f : ℕ → R) (n : ℕ) :
    coeff n (egf f) = f n * algebraMap ℚ R (1 / n.factorial) := coeff_mk _ _

/-- Here the ring has to contain the rational numbers. -/
lemma fact_mul_inv (n : ℕ) : (n.factorial : R) * algebraMap ℚ R (1 / n.factorial) = 1 := by
  have h : (n.factorial : ℚ) * (1 / n.factorial) = 1 :=
    mul_one_div_cancel (by exact_mod_cast n.factorial_ne_zero)
  simpa only [map_mul, map_natCast, map_one] using congrArg (algebraMap ℚ R) h

lemma fact_mul_coeff (f : ℕ → R) (n : ℕ) : (n.factorial : R) * coeff n (egf f) = f n := by
  rw [coeff_egf, mul_left_comm, fact_mul_inv, mul_one]

/-- A series with `n! [X^n] A = f_n` for all `n` is the exponential generating function of `f`. -/
lemma eq_egf {A : R⟦X⟧} {f : ℕ → R} (h : ∀ n, (n.factorial : R) * coeff n A = f n) :
    A = egf f := by
  ext n
  rw [coeff_egf, ← h n, mul_right_comm, fact_mul_inv, one_mul]

/-- The quotient of factorials is the binomial coefficient. -/
lemma quotient_eq_choose {n k : ℕ} (h : k ≤ n) :
    (n.factorial : R) * (algebraMap ℚ R (1 / k.factorial) *
      algebraMap ℚ R (1 / (n - k).factorial)) = n.choose k := by
  have q : (n.factorial : ℚ) * (1 / k.factorial * (1 / (n - k).factorial)) = n.choose k := by
    rw [Nat.cast_choose ℚ h]
    field_simp
  simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ R) q

/-- Step 1: `n! [X^n](FG) = ∑_k (n choose k) f_k g_{n-k}`. -/
lemma fact_mul_coeff_mul (f g : ℕ → R) (n : ℕ) :
    (n.factorial : R) * coeff n (egf f * egf g) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * f k * g (n - k) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_egf, coeff_egf, ← quotient_eq_choose (R := R) (mem_range_succ_iff.mp hk)]
  ring

/-- Step 3: `[X^m] F' = f_{m+1} / m!`. -/
lemma coeff_derivative_egf (f : ℕ → R) (m : ℕ) :
    coeff m (derivative (egf f)) = f (m + 1) * algebraMap ℚ R (1 / m.factorial) := by
  have q : (1 / ((m + 1).factorial : ℚ)) * (m + 1 : ℕ) = 1 / m.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have r := congrArg (algebraMap ℚ R) q
  rw [map_mul, map_natCast, Nat.cast_add_one] at r
  rw [coeff_derivative, coeff_egf, mul_assoc, r]

/-- Part (a), the series: the product belongs to `∑ (n choose k) f_k g_{n-k}`. -/
lemma egf_mul (f g : ℕ → R) : egf f * egf g =
    egf fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * f k * g (n - k) :=
  eq_egf (fact_mul_coeff_mul f g)

/-- Part (b): the derivative belongs to `f_1, f_2, …`. -/
lemma derivative_egf (f : ℕ → R) : derivative (egf f) = egf fun n => f (n + 1) := by
  ext m
  rw [coeff_derivative_egf, coeff_egf]

/-- If every set carries exactly one structure, the series is `exp(X)`. -/
lemma exp_eq_egf : exp ℚ = egf fun _ => (1 : ℚ) := by
  ext n
  rw [coeff_exp, coeff_egf, one_mul]

end Series

section Structures

variable {α : Type*} [DecidableEq α]

/-- The ways to divide `N` into a first and a second part, either of which may be empty. -/
abbrev Division (N : Finset α) : Type _ :=
  {p : Finset α × Finset α // Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = N}

/-- A division of `N`, a structure of the kind `S` on the first part and one of the kind `T` on
the second. -/
abbrev Divided (S T : Finset α → Type*) (N : Finset α) : Type _ :=
  Σ p : Division N, S p.1.1 × T p.1.2

/-- A division is given by its first part. -/
def divisionEquiv (N : Finset α) : Division N ≃ {A // A ∈ N.powerset} where
  toFun p := ⟨p.1.1, mem_powerset.mpr (subset_union_left.trans p.2.2.subset)⟩
  invFun A := ⟨(A.1, N \ A.1), disjoint_sdiff, union_sdiff_of_subset (mem_powerset.mp A.2)⟩
  left_inv p := by
    obtain ⟨⟨A, B⟩, h, rfl⟩ := p
    exact Subtype.ext (Prod.ext rfl (union_sdiff_cancel_left h))
  right_inv A := rfl

/-- Step 2: the divided sets with two structures, sorted by the first part. -/
lemma card_divided (S T : Finset α → Type*) [∀ s, Finite (S s)] [∀ s, Finite (T s)]
    (f g : ℕ → ℕ) (hS : ∀ s, Nat.card (S s) = f s.card) (hT : ∀ s, Nat.card (T s) = g s.card)
    (N : Finset α) :
    Nat.card (Divided S T N) =
      ∑ k ∈ range (N.card + 1), N.card.choose k * f k * g (N.card - k) := by
  have : Fintype (Division N) := Fintype.ofEquiv _ (divisionEquiv N).symm
  calc Nat.card (Divided S T N)
      = ∑ p : Division N, f p.1.1.card * g p.1.2.card := by
        rw [Nat.card_sigma]
        simp only [Nat.card_prod, hS, hT]
    _ = ∑ A : {A // A ∈ N.powerset}, f A.1.card * g (N.card - A.1.card) := by
        refine Fintype.sum_equiv (divisionEquiv N) _ _ ?_
        rintro ⟨⟨A, B⟩, h, rfl⟩
        change _ = f A.card * g ((A ∪ B).card - A.card)
        rw [card_union_of_disjoint h, Nat.add_sub_cancel_left]
    _ = ∑ A ∈ N.powerset, f A.card * g (N.card - A.card) :=
        sum_coe_sort N.powerset fun A => f A.card * g (N.card - A.card)
    _ = _ := by
        rw [sum_powerset_apply_card (fun k => f k * g (N.card - k))]
        exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_assoc]

end Structures

/-- `comb.genfun.labelled.proof`. (a) The product is the exponential generating function of
`∑ (n choose k) f_k g_{n-k}`, and these numbers count the divided sets with two structures.
(b) The derivative belongs to `f_1, f_2, …`, the numbers of structures on a set with one new
element. -/
theorem labelled {R : Type*} [CommRing R] [Algebra ℚ R] :
    (∀ f g : ℕ → R, egf f * egf g =
      egf fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * f k * g (n - k)) ∧
    (∀ {α : Type*} [DecidableEq α] (S T : Finset α → Type*)
      [∀ s, Finite (S s)] [∀ s, Finite (T s)] (f g : ℕ → ℕ),
      (∀ s, Nat.card (S s) = f s.card) → (∀ s, Nat.card (T s) = g s.card) →
      ∀ N : Finset α,
        Nat.card (Divided S T N) =
          ∑ k ∈ range (N.card + 1), N.card.choose k * f k * g (N.card - k) ∧
        (N.card.factorial : R) *
          coeff N.card (egf (fun n => (f n : R)) * egf fun n => (g n : R)) =
            Nat.card (Divided S T N)) ∧
    (∀ f : ℕ → R, derivative (egf f) = egf fun n => f (n + 1)) ∧
    (∀ {α : Type*} [DecidableEq α] (S : Finset α → Type*) (f : ℕ → ℕ),
      (∀ s, Nat.card (S s) = f s.card) → ∀ (N : Finset α) (a : α), a ∉ N →
        (N.card.factorial : R) * coeff N.card (derivative (egf fun n => (f n : R))) =
          Nat.card (S (insert a N))) := by
  refine ⟨egf_mul, ?_, derivative_egf, ?_⟩
  · intro α _ S T _ _ f g hS hT N
    refine ⟨card_divided S T f g hS hT N, ?_⟩
    rw [fact_mul_coeff_mul, card_divided S T f g hS hT N]
    push_cast
    rfl
  · intro α _ S f hS N a ha
    rw [derivative_egf, fact_mul_coeff, hS, card_insert_of_notMem ha]

end

end Arche.Lessons.First.W9Series.Labelled
