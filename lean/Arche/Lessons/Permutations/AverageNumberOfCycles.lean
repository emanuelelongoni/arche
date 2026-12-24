import Arche.Lessons.Permutations.CycleOfAPoint

namespace Arche.Lessons.Permutations.AverageNumberOfCycles

open Equiv Equiv.Perm Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: grp.permutations.average-number-of-cycles. Count singleton orbits
as fixed points and longer cycles as distinct factors of support size k. -/
def cyclesOfLength (σ : Perm α) (k : ℕ) : ℕ :=
  if k = 1 then #{x | σ x = x}
  else #{g ∈ σ.cycleFactorsFinset | #g.supportFinset = k}

/-- Source: grp.permutations.average-number-of-cycles. Sum over lengths 1 through n. -/
def cycleCount (σ : Perm α) : ℕ :=
  ∑ i ∈ range (Fintype.card α), cyclesOfLength σ (i + 1)

-- Proof A (grp.permutations.average-number-of-cycles.proof-choose-the-cycle-first).

private def candidates (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Perm α) :=
  {g : Perm α | g.cycleType = {k}}

private theorem candidateInfo {k : ℕ} (g : Perm α) (hg : g ∈ candidates α k) :
    g.IsCycle ∧ #g.supportFinset = k := by
  have ht := (mem_filter.mp hg).2
  have hc : g.IsCycle := card_cycleType_eq_one.mp (by rw [ht]; rfl)
  exact ⟨hc, by simpa using hc.cycleType.symm.trans ht⟩

-- pairs: recover the factor by following the orbit of a moved point.
private theorem agreement (σ g : Perm α) (hc : g.IsCycle) :
    g ∈ σ.cycleFactorsFinset ↔ ∀ x ∈ g.supportFinset, g x = σ x := by
  constructor
  · intro hm x hx
    rw [cycle_is_cycleOf hx hm, cycleOf_apply_self]
  intro ha
  obtain ⟨a, ha'⟩ := hc.nonempty_supportFinset
  have moved : σ a ≠ a := by rw [← ha a ha']; exact mem_supportFinset_iff.mp ha'
  have walk (i : ℕ) : (σ ^ i) a = (g ^ i) a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ih]
      exact (ha _ (mem_supportFinset_iff.mpr (((isCycle_iff_sameCycle (mem_supportFinset_iff.mp ha')).mp hc).mp
        (SameCycle.refl g a).pow_right))).symm
  have orbit (y : α) : σ.SameCycle a y ↔ y ∈ g.supportFinset := by
    rw [mem_supportFinset_iff, ← (isCycle_iff_sameCycle (mem_supportFinset_iff.mp ha')).mp hc]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      rw [walk]
      exact (SameCycle.refl g a).pow_right
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      rw [← walk]
      exact (SameCycle.refl σ a).pow_right
  have eq : g = σ.cycleOf a := by
    ext y
    rw [cycleOf_apply]
    split_ifs with h
    · exact ha y ((orbit y).mp h)
    · exact notMem_supportFinset_iff.mp (mt (orbit y).mpr h)
  rw [eq, cycleOf_mem_cycleFactorsFinset_iff, mem_supportFinset_iff]
  exact moved

-- pairs: the inner sum marks the chosen cycle, or the chosen fixed point.
private theorem pairs {k : ℕ} (hk : 2 ≤ k) :
    (∑ σ : Perm α, cyclesOfLength σ k) =
      ∑ σ : Perm α, ∑ g ∈ candidates α k, if ∀ x ∈ g.supportFinset, g x = σ x then 1 else 0 := by
  let C := candidates α k
  have factors (σ : Perm α) : cyclesOfLength σ k =
      #{g ∈ C | ∀ x ∈ g.supportFinset, g x = σ x} := by
    rw [cyclesOfLength, ite_eq_right (by omega)]
    congr 1
    ext g
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hm, hs⟩
      have hc := (mem_cycleFactorsFinset_iff.mp hm).1
      exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [hc.cycleType, hs]⟩,
        (agreement σ g hc).mp hm⟩
    · rintro ⟨hg, ha⟩
      exact ⟨(agreement σ g (candidateInfo g hg).1).mpr ha, (candidateInfo g hg).2⟩
  simp_rw [factors, card_filter]
  rfl

private theorem fixedPairs :
    (∑ σ : Perm α, cyclesOfLength σ 1) =
      ∑ σ : Perm α, ∑ x : α, if σ x = x then 1 else 0 := by
  simp only [cyclesOfLength, ite_true, card_filter]

-- completions (core): glue g on s to an arbitrary permutation of its complement.
private theorem completions (g : Perm α) (s : Finset α) (hg : ∀ x, g x ∈ s ↔ x ∈ s) :
    #{σ : Perm α | ∀ x ∈ s, g x = σ x} = (Fintype.card α - #s).factorial := by
  let inside : Perm {x // x ∈ s} := g.subtypePerm hg
  let glue : Perm {x // x ∉ s} → Perm α := fun τ => inside.subtypeCongr τ
  have inj : Function.Injective glue := by
    intro τ υ h
    ext x
    have e := DFunLike.congr_fun h x.val
    simpa only [glue, Perm.subtypeCongr.right_apply _ _ x.property] using e
  have image_eq : ({σ : Perm α | ∀ x ∈ s, g x = σ x} : Finset (Perm α)) =
      univ.image glue := by
    ext σ
    rw [mem_filter, mem_image, and_iff_right (mem_univ _)]
    constructor
    · intro h
      have outside (x : α) : σ x ∉ s ↔ x ∉ s := by
        apply not_congr
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := g.surjective (σ x)
          have hs := (hg y).mp (hy.symm ▸ hx)
          rwa [← σ.injective ((h y hs).symm.trans hy)]
        · intro hx
          rw [← h x hx]
          exact (hg x).mpr hx
      refine ⟨σ.subtypePerm outside, mem_univ _, ?_⟩
      ext x
      unfold glue
      by_cases hx : x ∈ s
      · rw [Perm.subtypeCongr.left_apply _ _ hx]
        exact h x hx
      · rw [Perm.subtypeCongr.right_apply _ _ hx]
        rfl
    · rintro ⟨τ, _, rfl⟩ x hx
      unfold glue
      rw [Perm.subtypeCongr.left_apply _ _ hx]
      rfl
  rw [image_eq, card_image_of_injective _ inj, card_univ, Fintype.card_perm,
    Fintype.card_subtype_compl (· ∈ s), Fintype.card_coe]

-- count-cycles: the quoted singleton cycle type count, or all n points.
private theorem countCycles {k : ℕ} (hk : 2 ≤ k) (hle : k ≤ Fintype.card α) :
    #(candidates α k) = (Fintype.card α).choose k * (k - 1).factorial :=
  (card_of_cycleType_singleton hk hle).trans (mul_comm _ _)

omit [DecidableEq α] in
private theorem countPoints : #(univ : Finset α) = Fintype.card α := card_univ

-- one-length: exchange the pair counts and apply completions to each choice.
theorem byLength {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial := by
  by_cases he : k = 1
  · subst k
    rw [one_mul, fixedPairs, sum_comm]
    have h (x : α) : ∑ σ : Perm α, (if σ x = x then 1 else 0) =
        (Fintype.card α - 1).factorial := by
      rw [← card_filter]
      simpa [eq_comm] using completions (1 : Perm α) {x} (fun _ => Iff.rfl)
    simp_rw [h]
    rw [sum_const, countPoints, smul_eq_mul, Nat.mul_factorial_pred (by omega)]

  have hk2 : 2 ≤ k := by omega
  rw [pairs hk2, sum_comm]
  let C := candidates α k
  have h : (∑ g ∈ C, ∑ σ : Perm α, if ∀ x ∈ g.supportFinset, g x = σ x then 1 else 0) =
      ∑ _g ∈ C, (Fintype.card α - k).factorial := by
    refine sum_congr rfl fun g hg => ?_
    rw [← card_filter, completions g _ (fun _ => apply_mem_supportFinset), (candidateInfo g hg).2]
  rw [h, sum_const, smul_eq_mul, show #C = _ from countCycles hk2 hle]
  calc
    _ = (Fintype.card α).choose k * (k * (k - 1).factorial) *
        (Fintype.card α - k).factorial := by ac_rfl
    _ = _ := by rw [Nat.mul_factorial_pred (by omega), Nat.choose_mul_factorial_mul_factorial hle]

theorem fixedPointsTotal (hn : 1 ≤ Fintype.card α) :
    ∑ σ : Perm α, #{x | σ x = x} = (Fintype.card α).factorial := by
  simpa [cyclesOfLength] using byLength (k := 1) le_rfl hn

-- all-lengths: both proofs exchange these sums with their own one-length result.
private theorem sumLengths (oneLength : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
    k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial) :
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) := by
  simp only [cycleCount, Nat.cast_sum, harmonic]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast oneLength (i + 1) (by omega) (mem_range.mp hi)

theorem allCycles :
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) :=
  sumLengths fun _ => byLength

/-- Source: grp.permutations.average-number-of-cycles.proof-choose-the-cycle-first. -/
theorem chooseTheCycleFirst (hn : 1 ≤ Fintype.card α) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
      k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial) ∧
    (∑ σ : Perm α, #{x | σ x = x}) = (Fintype.card α).factorial ∧
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) :=
  ⟨fun _ => byLength, fixedPointsTotal hn, allCycles⟩

open Function

-- Proof B (grp.permutations.average-number-of-cycles.proof-count-the-points-in-cycles-of-length-k).
-- by-points: apply the uniform length theorem to each point of the pair.
private theorem byPoints {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
    (∑ x : α, #{σ : Perm α | minimalPeriod σ x = k}) = (Fintype.card α).factorial := by
  simp_rw [fun x : α => CycleOfAPoint.uniformLength x hk hle]
  rw [sum_const, card_univ, smul_eq_mul, Nat.mul_factorial_pred (by omega)]

-- by-permutations: identify the least return time with the size of the orbit.
private theorem factorLength {σ g : Perm α} {x : α} (hg : g ∈ σ.cycleFactorsFinset)
    (hx : x ∈ g.supportFinset) : minimalPeriod σ x = #g.supportFinset := by
  have moved := mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hg hx)
  let walk := fun i : ℕ => σ^[i] x
  have orbit : g.supportFinset = (range (minimalPeriod σ x)).image walk := by
    rw [cycle_is_cycleOf hx hg]
    ext y
    rw [mem_supportFinset_cycleOf_iff' moved, mem_image]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      refine ⟨i % minimalPeriod σ x, mem_range.mpr (Nat.mod_lt _
        (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x))), ?_⟩
      simp only [walk, iterate_mod_minimalPeriod_eq, Perm.coe_pow]
    · rintro ⟨i, _, rfl⟩
      simpa only [Perm.coe_pow, walk] using (SameCycle.refl σ x).pow_right (n := i)
  rw [orbit, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp h

-- by-permutations (core): count the disjoint union of the k-point supports.
private theorem byPermutations (σ : Perm α) (k : ℕ) :
    #{x | minimalPeriod σ x = k} = k * cyclesOfLength σ k := by
  by_cases hk : k = 1
  · subst k
    simp only [cyclesOfLength, ite_true, one_mul, minimalPeriod_eq_one_iff_isFixedPt,
      IsFixedPt]
  let C := {g ∈ σ.cycleFactorsFinset | #g.supportFinset = k}
  have cover : ({x | minimalPeriod σ x = k} : Finset α) = C.biUnion supportFinset := by
    ext x
    rw [mem_filter, and_iff_right (mem_univ _), mem_biUnion]
    constructor
    · intro h
      have moved : x ∈ σ.supportFinset := mem_supportFinset_iff.mpr fun he =>
        hk (h.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr he))
      obtain ⟨g, hg, hx⟩ := mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp moved
      exact ⟨g, mem_filter.mpr ⟨hg, (factorLength hg hx).symm.trans h⟩, hx⟩
    · rintro ⟨g, hg, hx⟩
      exact (factorLength (mem_filter.mp hg).1 hx).trans (mem_filter.mp hg).2
  have disj : (C : Set (Perm α)).PairwiseDisjoint supportFinset := by
    intro g hg f hf hne
    exact (σ.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp hg).1
      (mem_filter.mp hf).1 hne).disjoint_supportFinset
  rw [cover, card_biUnion disj, cyclesOfLength, ite_eq_right hk, mul_comm]
  calc
    _ = ∑ _g ∈ C, k := sum_congr rfl fun _ hg => (mem_filter.mp hg).2
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Source: grp.permutations.average-number-of-cycles.proof-count-the-points-in-cycles-of-length-k. -/
theorem countThePointsInCyclesOfLengthK (hn : 1 ≤ Fintype.card α) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
      k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial) ∧
    (∑ σ : Perm α, #{x | σ x = x}) = (Fintype.card α).factorial ∧
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) := by
  -- by-permutations: sum over σ and take k outside the sum.
  have total (k : ℕ) : (∑ σ : Perm α, #{x | minimalPeriod σ x = k}) =
      k * (∑ σ : Perm α, cyclesOfLength σ k) := by
    simp_rw [byPermutations, mul_sum]
  -- one-length: exchange the two counts of the same pairs (σ, x).
  have oneLength (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ Fintype.card α) :
      k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial := by
    rw [← total, ← byPoints hk hle]
    simp only [card_filter]
    rw [sum_comm]
  -- all-lengths: sum this proof's one-length identity.
  exact ⟨oneLength, by simpa [cyclesOfLength] using oneLength 1 le_rfl hn,
    sumLengths oneLength⟩

/-- Source: grp.permutations.average-number-of-cycles. Both totals and fixed points. -/
theorem averageNumberOfCycles (hn : 1 ≤ Fintype.card α) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card α →
      k * (∑ σ : Perm α, cyclesOfLength σ k) = (Fintype.card α).factorial) ∧
    (∑ σ : Perm α, #{x | σ x = x}) = (Fintype.card α).factorial ∧
    (∑ σ : Perm α, (cycleCount σ : ℚ)) =
      ((Fintype.card α).factorial : ℚ) * harmonic (Fintype.card α) :=
  chooseTheCycleFirst hn

end Arche.Lessons.Permutations.AverageNumberOfCycles
