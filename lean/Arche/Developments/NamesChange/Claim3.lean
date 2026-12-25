import Arche.Developments.WhatOverlaps.Claim3
import Arche.Developments.NamesChange.Claim2
import Arche.Lessons.Counting.Stirling
import Mathlib.GroupTheory.GroupAction.Basic

set_option autoImplicit false

namespace Arche.Developments.NamesChange.Claim3

open Finset Equiv Arche.Lessons.Counting

/-!
Certificate for the claim `m3` of `dev.comb.genfun.labelled.names-change`, stated in the problem
"The hats and the restaurant".

The `n` things are the elements of a finite type `P`. A list of `m` things is a map from a set `ι`
with `m` elements, the places, to `P`, and a permutation `σ` sends the list `f` to `σ ∘ f`.
-/

/-- The number of fixed points of a permutation. -/
def fixed {P : Type*} [Fintype P] [DecidableEq P] (σ : Perm P) : ℕ := #{i | σ i = i}

section Average

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The falling product counts the ways to choose `k` fixed points one after another. Added up over
all permutations it gives `n!`, by the pairs of a set of `k` things and a permutation that fixes
each of them. -/
lemma sum_falling {k : ℕ} (hk : k ≤ Fintype.card P) :
    ∑ σ : Perm P, (fixed σ).descFactorial k = (Fintype.card P).factorial := by
  have row (σ : Perm P) : (∑ K : Finset P, if #K = k ∧ ∀ i ∈ K, σ i = i then 1 else 0) =
      (fixed σ).choose k := by
    rw [← card_filter, fixed, ← card_powersetCard]
    congr 1
    ext K
    simp only [mem_filter_univ, mem_powersetCard, subset_iff, and_comm]
  have pairs := WhatOverlaps.Claim3.pairs (P := P) k
  rw [card_filter, Fintype.sum_prod_type_right] at pairs
  simp only [row] at pairs
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← mul_sum, pairs, ← Nat.choose_mul_factorial_mul_factorial hk]
  ring

/-- The falling product `Z (Z-1) ⋯ (Z-k+1)` as a product of rational numbers. -/
lemma falling_cast (Z k : ℕ) : ∏ i ∈ range k, ((Z : ℚ) - i) = Z.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt k Z with h | h
    · push_cast [h]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp

end Average

/-! ### Partitions and equal places -/

/-- A partition of the first `m` numbers is the same as an equivalence relation on them. -/
noncomputable def relation (m : ℕ) :
    Setoid (Fin m) ≃ Finpartition (univ : Finset (Fin m)) := by
  classical
  refine Equiv.ofBijective (fun r => Finpartition.ofSetoid r) ⟨fun r s h => ?_, fun Q => ?_⟩
  · ext a b
    rw [← Finpartition.mem_part_ofSetoid_iff_rel (s := r),
      ← Finpartition.mem_part_ofSetoid_iff_rel (s := s)]
    dsimp only at h
    rw [h]
  · let r : Setoid (Fin m) := Setoid.ker Q.part
    have part (a : Fin m) : (Finpartition.ofSetoid r).part a = Q.part a := by
      ext b
      rw [Finpartition.mem_part_ofSetoid_iff_rel]
      change Q.part a = Q.part b ↔ _
      constructor
      · intro h
        rw [h]
        exact Q.mem_part (mem_univ b)
      · intro h
        exact (Q.part_eq_of_mem (Q.part_mem.mpr (mem_univ a)) h).symm
    have blocks (R : Finpartition (univ : Finset (Fin m))) (b : Finset (Fin m)) :
        b ∈ R.parts ↔ ∃ a, R.part a = b := by
      constructor
      · intro hb
        obtain ⟨a, ha⟩ := R.nonempty_of_mem_parts hb
        exact ⟨a, R.part_eq_of_mem hb ha⟩
      · rintro ⟨a, rfl⟩
        exact R.part_mem.mpr (mem_univ a)
    refine ⟨r, Finpartition.ext ?_⟩
    ext b
    rw [blocks, blocks]
    simp only [part]

/-- The numbers `S(m, k)` add up to the number of all partitions. -/
lemma sum_stirling (m : ℕ) :
    ∑ k ∈ range (m + 1), Stirling.S m k = Nat.card (Finpartition (univ : Finset (Fin m))) := by
  classical
  have : Fintype (Setoid (Fin m)) := Fintype.ofEquiv _ (relation m).symm
  rw [← Nat.card_congr (relation m), Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun r : Setoid (Fin m) => Nat.card (Quotient r))
      (t := range (m + 1)) fun r _ => ?_]
  · refine sum_congr rfl fun k _ => ?_
    rw [Stirling.S, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · have := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r))
    rw [Nat.card_fin] at this
    exact mem_coe.mpr (mem_range_succ_iff.mpr this)

/-- The powers are combinations of the falling products, and each of these has the sum `n!`. -/
lemma sum_powers {P : Type*} [Fintype P] [DecidableEq P] {m : ℕ} (hm : m ≤ Fintype.card P) :
    ∑ σ : Perm P, fixed σ ^ m =
      (Fintype.card P).factorial * Nat.card (Finpartition (univ : Finset (Fin m))) := by
  simp only [Stirling.allMaps _ m]
  rw [sum_comm, ← sum_stirling, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum, sum_falling ((mem_range_succ_iff.mp hk).trans hm), mul_comm]

/-! ### Orbits -/

/-- A permutation that carries the entries of one list into those of the other at the same
places. -/
lemma same_orbit {P ι : Type*} [Finite P] (f g : ι → P) :
    f ∈ MulAction.orbit (Perm P) g ↔ ∀ i j, f i = f j ↔ g i = g j := by
  classical
  have := Fintype.ofFinite P
  constructor
  · rintro ⟨σ, rfl⟩ i j
    exact σ.injective.eq_iff
  · intro h
    let e : Set.range g ≃ Set.range f :=
      (Setoid.quotientKerEquivRange g).symm.trans
        ((Quotient.congrRight fun i j => (h i j).symm).trans (Setoid.quotientKerEquivRange f))
    have he (i : ι) : e ⟨g i, i, rfl⟩ = ⟨f i, i, rfl⟩ := by
      have : (Setoid.quotientKerEquivRange g).symm ⟨g i, i, rfl⟩ = Quotient.mk _ i := by
        rw [Equiv.symm_apply_eq]
        rfl
      change Setoid.quotientKerEquivRange f (Quotient.congrRight _
        ((Setoid.quotientKerEquivRange g).symm ⟨g i, i, rfl⟩)) = _
      rw [this]
      rfl
    refine ⟨Equiv.extendSubtype e, funext fun i => ?_⟩
    change Equiv.extendSubtype e (g i) = f i
    rw [Equiv.extendSubtype_apply_of_mem e (g i) ⟨i, rfl⟩, he]

/-- The claim `m3`. -/
theorem certificate {P : Type*} [Fintype P] [DecidableEq P] :
    -- the average of `Z (Z-1) ⋯ (Z-k+1)`
    (∀ k ≤ Fintype.card P,
      (∑ σ : Perm P, ∏ i ∈ range k, ((#{x | σ x = x} : ℚ) - i)) / (Fintype.card P).factorial = 1) ∧
    -- the average of `Z^m`, for every set `M` with `m` elements
    (∀ {α : Type*} [DecidableEq α] (M : Finset α), #M ≤ Fintype.card P →
      (∑ σ : Perm P, (#{x | σ x = x} : ℚ) ^ #M) / (Fintype.card P).factorial =
        Nat.card (Finpartition M)) ∧
    -- the action on the lists, and the number of lists that `σ` fixes
    (∀ {ι : Type*} [Fintype ι] (σ : Perm P),
      (∀ (f : ι → P) (i : ι), (σ • f) i = σ (f i)) ∧
      Nat.card (MulAction.fixedBy (ι → P) σ) = #{x | σ x = x} ^ Fintype.card ι) ∧
    -- the orbits
    (∀ {ι : Type*} [Fintype ι] (f g : ι → P),
      f ∈ MulAction.orbit (Perm P) g ↔ ∀ i j, f i = f j ↔ g i = g j) := by
  have pos : ((Fintype.card P).factorial : ℚ) ≠ 0 := by positivity
  refine ⟨fun k hk => ?_, fun M hM => ?_, fun {ι} _ σ => ⟨fun _ _ => rfl, ?_⟩,
    fun f g => same_orbit f g⟩
  · simp only [falling_cast]
    rw [div_eq_one_iff_eq pos]
    exact_mod_cast sum_falling hk
  · rw [div_eq_iff pos, Claim2.card_partitions _ M rfl, mul_comm]
    exact_mod_cast sum_powers hM
  · classical
    let e : MulAction.fixedBy (ι → P) σ ≃ (ι → {x // σ x = x}) :=
      { toFun := fun f i => ⟨f.1 i, congrFun f.2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, funext fun i => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype]

end Arche.Developments.NamesChange.Claim3
