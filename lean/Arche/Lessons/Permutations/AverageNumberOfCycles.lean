import Mathlib

namespace Arche.Lessons.Permutations.AverageNumberOfCycles

open Equiv Equiv.Perm Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: grp.permutations.average-number-of-cycles.proof-choose-the-cycle-first.
The completions agreeing with a prescribed permutation on s are obtained by
multiplying it on the right by an arbitrary permutation of the complement. -/
private theorem completions (g : Perm α) (s : Finset α) :
    #{σ : Perm α | ∀ x ∈ s, g x = σ x} = (Fintype.card α - #s).factorial := by
  let e : Perm {x // x ∉ s} → Perm α := fun τ => g * ofSubtype τ
  have inj : Function.Injective e := fun _ _ h => ofSubtype_injective (mul_left_cancel h)
  have he : ({σ : Perm α | ∀ x ∈ s, g x = σ x} : Finset (Perm α)) = univ.image e := by
    ext σ
    rw [mem_filter, mem_image, and_iff_right (mem_univ _)]
    simp only [mem_univ, true_and, e, ← eq_inv_mul_iff_mul_eq]
    change (∀ x ∈ s, g x = σ x) ↔
      g⁻¹ * σ ∈ (ofSubtype : Perm {x // x ∉ s} →* Perm α).range
    rw [mem_range_ofSubtype_iff]
    change _ ↔ ∀ ⦃x⦄, x ∈ (g⁻¹ * σ).support → x ∉ s
    simp only [mem_support, mul_apply, Ne, Equiv.Perm.inv_eq_iff_eq]
    exact ⟨fun h x hx hs => hx (h x hs).symm,
      fun h x hs => Classical.byContradiction fun hx => h (Ne.symm hx) hs⟩
  rw [he, card_image_of_injective _ inj, card_univ, Fintype.card_perm,
    Fintype.card_subtype_compl (· ∈ s), Fintype.card_coe]

/-- Source: grp.permutations.average-number-of-cycles. Count singleton orbits
as fixed points and longer cycles as distinct factors of support size k. -/
def cyclesOfLength (σ : Perm α) (k : ℕ) : ℕ :=
  if k = 1 then #{x | σ x = x}
  else #{g ∈ σ.cycleFactorsFinset | #g.support = k}

/-- Source: grp.permutations.average-number-of-cycles. Each point can be fixed
in precisely (n - 1)! ways. -/
theorem fixedPointsTotal (hn : 1 ≤ Fintype.card α) :
    ∑ σ : Perm α, #{x | σ x = x} = (Fintype.card α).factorial := by
  simp only [card_filter]
  rw [sum_comm]
  have h (x : α) : ∑ σ : Perm α, (if σ x = x then 1 else 0) =
      (Fintype.card α - 1).factorial := by
    rw [← card_filter]
    simpa [eq_comm] using completions (1 : Perm α) {x}
  simp_rw [h]
  rw [sum_const, card_univ, smul_eq_mul, Nat.mul_factorial_pred (by omega)]

/-- Source: grp.permutations.average-number-of-cycles.proof-choose-the-cycle-first.
Proof A, using Mathlib's count of k-cycles on the ambient type to combine
the choice of support with the choice of cyclic order. -/
private theorem longerCycles {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ Fintype.card α) :
    k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial := by
  let C : Finset (Perm α) := {g : Perm α | g.cycleType = {k}}
  have info (g : Perm α) (hg : g ∈ C) : g.IsCycle ∧ #g.support = k := by
    have ht := (mem_filter.mp hg).2
    have hc : g.IsCycle := card_cycleType_eq_one.mp (by rw [ht]; rfl)
    exact ⟨hc, by simpa using hc.cycleType.symm.trans ht⟩
  have factors (σ : Perm α) : cyclesOfLength σ k =
      #{g ∈ C | ∀ x ∈ g.support, g x = σ x} := by
    rw [cyclesOfLength, ite_eq_right (by omega)]
    congr 1
    ext g
    rw [mem_filter, mem_filter, mem_cycleFactorsFinset_iff]
    exact ⟨fun ⟨⟨hc, ha⟩, hs⟩ =>
      ⟨mem_filter.mpr ⟨mem_univ _, by rw [hc.cycleType, hs]⟩, ha⟩,
      fun ⟨hg, ha⟩ => ⟨⟨(info g hg).1, ha⟩, (info g hg).2⟩⟩
  simp_rw [factors, card_filter]
  rw [sum_comm]
  have h : (∑ g ∈ C, ∑ σ : Perm α, if ∀ x ∈ g.support, g x = σ x then 1 else 0) =
      ∑ _g ∈ C, (Fintype.card α - k).factorial := by
    refine sum_congr rfl fun g hg => ?_
    rw [← card_filter, completions, (info g hg).2]
  rw [h, sum_const, smul_eq_mul, show #C = _ from card_of_cycleType_singleton hk hle]
  calc
    _ = (Fintype.card α).choose k * (k * (k - 1).factorial) *
        (Fintype.card α - k).factorial := by ac_rfl
    _ = _ := by rw [Nat.mul_factorial_pred (by omega), Nat.choose_mul_factorial_mul_factorial hle]

/-- Source: grp.permutations.average-number-of-cycles, part 1. -/
theorem byLength {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial := by
  by_cases he : k = 1
  · subst k
    simpa [cyclesOfLength] using fixedPointsTotal hle
  exact longerCycles (by omega) hle

/-- Source: grp.permutations.average-number-of-cycles. Sum over lengths 1 through n. -/
def cycleCount (σ : Perm α) : ℕ :=
  ∑ i ∈ range (Fintype.card α), cyclesOfLength σ (i + 1)

/-- Source: grp.permutations.average-number-of-cycles, part 2. -/
theorem allCycles :
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) := by
  simp only [cycleCount, Nat.cast_sum, harmonic]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast byLength (α := α) (k := i + 1) (by omega) (mem_range.mp hi)

/-- Source: grp.permutations.average-number-of-cycles. Both totals and the
fixed-point specialization together, on any nonempty finite type. -/
theorem averageNumberOfCycles (hn : 1 ≤ Fintype.card α) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
      k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial) ∧
    (∑ σ : Perm α, #{x | σ x = x}) = (Fintype.card α).factorial ∧
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) :=
  ⟨fun _ => byLength, fixedPointsTotal hn, allCycles⟩

end Arche.Lessons.Permutations.AverageNumberOfCycles
