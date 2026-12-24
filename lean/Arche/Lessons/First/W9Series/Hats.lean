import Arche.Lessons.First.W9Series.Labelled
import Mathlib.Combinatorics.Derangements.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Permutations that move every element, by exponential series
-/

namespace Arche.Lessons.First.W9Series.Hats

open PowerSeries Finset Labelled

noncomputable section

/-- The number of permutations of a set with `n` elements that move every element. -/
def D (n : ℕ) : ℕ := Nat.card (derangements (Fin n))

/-- The series `∑ D_n X^n / n!`. -/
def series : ℚ⟦X⟧ := egf fun n => (D n : ℚ)

/-! ### The equation -/

section Split

variable {α : Type*} [DecidableEq α]

/-- On the fixed elements there is exactly one structure. -/
abbrev One (_ : Finset α) : Type := Unit

/-- On the other elements the structure is a permutation that moves every element. -/
abbrev Moving (s : Finset α) : Type _ := derangements s

omit [DecidableEq α] in
lemma card_moving (s : Finset α) : Nat.card (Moving s) = D s.card :=
  Nat.card_congr s.equivFin.derangementsCongr

variable [Fintype α]

/-- The permutation that fixes the first part and acts on the second as given. -/
def assemble (x : Divided One Moving (univ : Finset α)) : Equiv.Perm α :=
  Equiv.Perm.ofSubtype (p := (· ∈ x.1.1.2)) x.2.2.1

lemma assemble_moves (x : Divided One Moving (univ : Finset α)) (a : α) :
    assemble x a ≠ a ↔ a ∈ x.1.1.2 := by
  constructor
  · intro h
    by_contra ha
    exact h (Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∈ x.1.1.2)) _ ha)
  · intro ha h
    rw [assemble, Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∈ x.1.1.2)) _ ha] at h
    exact x.2.2.2 ⟨a, ha⟩ (Subtype.ext h)

/-- A permutation is given by the set of the elements that it fixes and a permutation of the rest
that moves every element. -/
lemma assemble_bijective : Function.Bijective (assemble (α := α)) := by
  constructor
  · intro x y h
    have h2 : x.1.1.2 = y.1.1.2 := by
      ext a
      rw [← assemble_moves x, ← assemble_moves y, h]
    have h1 : x.1 = y.1 := by
      have first (p : Division (univ : Finset α)) : p.1.1 = univ \ p.1.2 := by
        have h := union_sdiff_cancel_right p.2.1
        rw [p.2.2] at h
        exact h.symm
      exact Subtype.ext (Prod.ext (by rw [first, first, h2]) h2)
    obtain ⟨p, ⟨⟩, σ⟩ := x
    obtain ⟨q, ⟨⟩, τ⟩ := y
    obtain rfl : p = q := h1
    have : σ = τ := Subtype.ext (Equiv.Perm.ofSubtype_injective h)
    rw [this]
  · intro σ
    let M : Finset α := univ.filter fun a => σ a ≠ a
    have hM : ∀ a, σ a ∈ M ↔ a ∈ M := fun a => by simp [M]
    have hmove : ∀ a, σ a ≠ a → a ∈ M := fun a h => mem_filter.mpr ⟨mem_univ _, h⟩
    refine ⟨⟨⟨(univ \ M, M), sdiff_disjoint, sdiff_union_of_subset (subset_univ _)⟩, (),
      σ.subtypePerm hM, ?_⟩, ?_⟩
    · intro a h
      exact (mem_filter.mp a.2).2 (congrArg Subtype.val h)
    · exact Equiv.Perm.ofSubtype_subtypePerm hM hmove

end Split

/-- The number of all permutations, by `comb.genfun.labelled`. -/
lemma factorial_eq (n : ℕ) :
    n.factorial = ∑ k ∈ range (n + 1), n.choose k * 1 * D (n - k) := by
  have h := card_divided (α := Fin n) One Moving (fun _ => 1) D (fun _ => Nat.card_unique)
    card_moving univ
  rw [Nat.card_congr (Equiv.ofBijective _ assemble_bijective), Nat.card_perm, Nat.card_fin,
    card_univ, Fintype.card_fin] at h
  exact h

/-- `1/(1-X)` is the ordinary series `1 + X + X² + ⋯`. -/
lemma geometric : (1 - X : ℚ⟦X⟧)⁻¹ = mk fun _ => 1 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ

/-- It is the exponential generating function of the numbers `n!` of all permutations. -/
lemma geometric_eq_egf : (1 - X : ℚ⟦X⟧)⁻¹ = egf fun n => (n.factorial : ℚ) := by
  rw [geometric]
  refine eq_egf fun n => ?_
  rw [coeff_mk, mul_one]

/-- `1/(1-X) = exp(X) D`. -/
lemma equation : (1 - X : ℚ⟦X⟧)⁻¹ = exp ℚ * series := by
  rw [geometric_eq_egf, exp_eq_egf, series, egf_mul]
  congr 1
  funext n
  conv_lhs => rw [factorial_eq n]
  push_cast
  rfl

/-! ### The solution -/

/-- `exp(-X)`. -/
def expNeg : ℚ⟦X⟧ := rescale (-1) (exp ℚ)

lemma coeff_expNeg (n : ℕ) : coeff n expNeg = (-1) ^ n / n.factorial := by
  rw [expNeg, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- `exp(X) exp(-X) = 1`: the coefficients are the alternating sums of binomial coefficients. -/
lemma exp_mul_expNeg : exp ℚ * expNeg = 1 := by
  have h : expNeg = egf fun n => (-1 : ℚ) ^ n := by
    ext n
    rw [coeff_expNeg, coeff_egf]
    simp [div_eq_mul_inv]
  have alt (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * 1 * (-1) ^ (n - k) =
      if n = 0 then 1 else 0 := by
    have b := add_pow (1 : ℚ) (-1) n
    rw [add_neg_cancel, zero_pow_eq] at b
    rw [b]
    exact sum_congr rfl fun k _ => by rw [one_pow]; ring
  rw [exp_eq_egf, h, egf_mul]
  symm
  refine eq_egf fun n => ?_
  rw [alt, coeff_one]
  split_ifs with h0
  · simp [h0]
  · simp

/-- `D = exp(-X)/(1-X)`. -/
lemma solution : series = expNeg * (1 - X)⁻¹ := by
  rw [equation, ← mul_assoc, mul_comm expNeg, exp_mul_expNeg, one_mul]

/-! ### The numbers -/

/-- Multiplication by `1/(1-X)` replaces each coefficient by the sum of all up to this place. -/
lemma partial_sums (A : ℚ⟦X⟧) (n : ℕ) :
    coeff n (A * (1 - X)⁻¹) = ∑ k ∈ range (n + 1), coeff k A := by
  rw [geometric, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma numbers (n : ℕ) :
    (D n : ℚ) / n.factorial = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k / k.factorial := by
  have h : coeff n series = (D n : ℚ) / n.factorial := by
    rw [series, coeff_egf]
    simp [div_eq_mul_inv]
  rw [← h, solution, partial_sums]
  exact sum_congr rfl fun k _ => coeff_expNeg k

/-- `comb.genfun.eg-hats`. The equation, `exp(X) exp(-X) = 1`, the solution, the effect of the
factor `1/(1-X)`, the formula for `D_n / n!`, and `D_4 = 9`. -/
theorem hats :
    D 0 = 1 ∧
    (1 - X : ℚ⟦X⟧)⁻¹ = exp ℚ * (egf fun n => (D n : ℚ)) ∧
    exp ℚ * rescale (-1) (exp ℚ) = 1 ∧
    (egf fun n => (D n : ℚ)) = rescale (-1) (exp ℚ) * (1 - X)⁻¹ ∧
    (∀ (A : ℚ⟦X⟧) n, coeff n (A * (1 - X)⁻¹) = ∑ k ∈ range (n + 1), coeff k A) ∧
    (∀ n, (D n : ℚ) / n.factorial = ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k / k.factorial) ∧
    (D 4 : ℚ) / (4 : ℕ).factorial = 9 / 24 ∧ D 4 = 9 := by
  have four : (D 4 : ℚ) / (4 : ℕ).factorial = 9 / 24 := by
    rw [numbers]
    norm_num [sum_range_succ, Nat.factorial]
  refine ⟨?_, equation, exp_mul_expNeg, solution, partial_sums, numbers, four, ?_⟩
  · have h := numbers 0
    norm_num at h
    exact h
  · have h := four
    norm_num [Nat.factorial] at h
    have h' : (D 4 : ℚ) = (9 : ℕ) := by push_cast; linarith
    exact_mod_cast h'

end

end Arche.Lessons.First.W9Series.Hats
