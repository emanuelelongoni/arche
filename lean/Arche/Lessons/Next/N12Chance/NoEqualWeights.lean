import Mathlib

/-! Chances that add up over sequences, and the share of a set of positive integers. -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.NoEqualWeights
open Finset Filter Topology Function

/-! ### No equal weights -/

/-- `P` gives each subset a number `≥ 0`, the whole set the number `1`, and adds up over every
sequence of pairwise disjoint subsets. -/
structure Additive {Ω : Type*} (P : Set Ω → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ P A
  total : P Set.univ = 1
  add : ∀ A : ℕ → Set Ω, Pairwise (Disjoint on A) → HasSum (fun i => P (A i)) (P (⋃ i, A i))

variable {Ω : Type*} {P : Set Ω → ℝ}

/-- `P(∅) = P(∅) + P(∅) + ⋯` is a real number. -/
lemma Additive.empty (h : Additive P) : P ∅ = 0 := by
  have s := h.add (fun _ => ∅) fun _ _ _ => disjoint_bot_left
  exact tendsto_nhds_unique tendsto_const_nhds s.summable.tendsto_atTop_zero

/-- Step 1: the points of `A` form a sequence of disjoint sets, if one adds empty sets. -/
lemma Additive.points [Countable Ω] (h : Additive P) (A : Set Ω) :
    HasSum (fun ω : A => P {(ω : Ω)}) (P A) := by
  obtain ⟨e, he⟩ := exists_injective_nat Ω
  let S : ℕ → Set Ω := fun n => {ω | ω ∈ A ∧ e ω = n}
  have disj : Pairwise (Disjoint on S) := fun m n mn =>
    Set.disjoint_left.2 fun ω a b => mn (a.2.symm.trans b.2)
  have union : ⋃ n, S n = A := by ext ω; simp [S]
  have s := h.add S disj
  rw [union] at s
  have inj : Injective fun ω : A => e ω := he.comp Subtype.val_injective
  have zero : ∀ n ∉ Set.range (fun ω : A => e ω), P (S n) = 0 := fun n hn => by
    have : S n = ∅ := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun a => hn ⟨⟨ω, a.1⟩, a.2⟩
    rw [this, h.empty]
  convert (inj.hasSum_iff zero).2 s using 2 with ω
  simp only [Function.comp, S]
  congr 1
  ext x
  constructor
  · rintro rfl
    exact ⟨ω.2, rfl⟩
  · exact fun a => he a.2

lemma Additive.sum_one [Countable Ω] (h : Additive P) : HasSum (fun ω => P {ω}) 1 := by
  have s := h.points Set.univ
  rw [h.total] at s
  exact (Equiv.Set.univ Ω).hasSum_iff.1 s

/-- Step 1, conversely: the sum over the union may be taken in groups. -/
lemma of_weights (w : Ω → ℝ) (w0 : ∀ ω, 0 ≤ w ω) (w1 : HasSum w 1) :
    Additive (fun A : Set Ω => ∑' ω : A, w ω) ∧ ∀ ω, (∑' x : ({ω} : Set Ω), w x) = w ω := by
  refine ⟨⟨fun A => tsum_nonneg fun ω => w0 ω, ?_, fun A disj => ?_⟩, fun ω => by simp⟩
  · rw [tsum_univ, w1.tsum_eq]
  · have all : HasSum (fun x : ⋃ i, A i => w x) (∑' x : ⋃ i, A i, w x) :=
      (w1.summable.comp_injective Subtype.val_injective).hasSum
    have grouped := (Set.unionEqSigmaOfDisjoint disj).symm.hasSum_iff.2 all
    exact grouped.sigma fun i => (w1.summable.comp_injective (i := fun x : A i => (x : Ω))
      Subtype.val_injective).hasSum

/-- Infinitely many outcomes with one weight `c > 0`: finitely many have more than `1` together. -/
lemma equal_weight_zero [Countable Ω] (h : Additive P) {S : Set Ω} (inf : S.Infinite) {c : ℝ}
    (hc : ∀ ω ∈ S, P {ω} = c) : c = 0 := by
  obtain ⟨o, ho⟩ := inf.nonempty
  refine ((hc o ho ▸ h.nonneg {o}).eq_or_lt.resolve_right fun pos => ?_).symm
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  obtain ⟨t, tS, tn⟩ := inf.exists_subset_card_eq n
  have le := sum_le_hasSum t (fun ω _ => h.nonneg {ω}) h.sum_one
  rw [sum_congr rfl fun ω hω => hc ω (tS hω), sum_const, tn, nsmul_eq_mul] at le
  rw [div_lt_iff₀ pos] at hn
  linarith

lemma not_all_zero [Countable Ω] (h : Additive P) : ¬∀ ω, P {ω} = 0 := fun z => by
  have s := h.sum_one
  simp only [z] at s
  exact zero_ne_one (hasSum_zero.unique s)

open scoped Pointwise in
/-- Step 2: infinite orbits. -/
lemma infinite_orbits [Countable Ω] (h : Additive P) (G : Type*) [Group G] [MulAction G Ω]
    (inf : ∀ ω : Ω, (MulAction.orbit G ω).Infinite) : ∃ (g : G) (A : Set Ω), P (g • A) ≠ P A := by
  by_contra! same
  refine not_all_zero h fun ω => equal_weight_zero h (inf ω) ?_
  rintro _ ⟨g, rfl⟩
  have := same g {ω}
  rwa [Set.smul_set_singleton] at this

/-- Step 3: all weights equal. -/
lemma not_equal [Countable Ω] [Infinite Ω] (h : Additive P) : ¬∃ c, ∀ ω, P {ω} = c := by
  rintro ⟨c, hc⟩
  have z := equal_weight_zero h Set.infinite_univ fun ω _ => hc ω
  exact not_all_zero h fun ω => (hc ω).trans z

open scoped Pointwise in
/-- `prob.chance.no-equal-weights.proof`: parts (a) with its converse, (b) and (c). -/
theorem no_equal_weights (Ω : Type*) [Countable Ω] :
    (∀ P : Set Ω → ℝ, Additive P →
      HasSum (fun ω => P {ω}) 1 ∧ ∀ A : Set Ω, HasSum (fun ω : A => P {(ω : Ω)}) (P A)) ∧
    (∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) → HasSum w 1 →
      Additive (fun A : Set Ω => ∑' ω : A, w ω) ∧
        ∀ ω, (∑' x : ({ω} : Set Ω), w x) = w ω) ∧
    (Infinite Ω → ∀ P : Set Ω → ℝ, Additive P → ¬∃ c, ∀ ω, P {ω} = c) ∧
    (∀ (G : Type*) [Group G] [MulAction G Ω], (∀ ω : Ω, (MulAction.orbit G ω).Infinite) →
      ∀ P : Set Ω → ℝ, Additive P → ∃ (g : G) (A : Set Ω), P (g • A) ≠ P A) :=
  ⟨fun _ h => ⟨h.sum_one, h.points⟩, of_weights, fun _ _ h => not_equal h,
    fun G _ _ inf _ h => infinite_orbits h G inf⟩

/-! ### The share of a set of positive integers -/

open Classical in
/-- The number of elements of `A` among `1, …, n`. -/
def count (A : Set ℕ) (n : ℕ) : ℕ := #{k ∈ Icc 1 n | k ∈ A}

/-- The part of `A` among `1, …, n`. -/
def part (A : Set ℕ) (n : ℕ) : ℝ := count A n / n

/-- `A` has the share `s`. -/
def HasShare (A : Set ℕ) (s : ℝ) : Prop := Tendsto (part A) atTop (𝓝 s)

lemma count_zero (A : Set ℕ) : count A 0 = 0 := by simp [count]

open Classical in
lemma count_succ (A : Set ℕ) (n : ℕ) :
    count A (n + 1) = count A n + if n + 1 ∈ A then 1 else 0 := by
  unfold count
  rw [← insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The part of a set with one element `k ≥ 1`. -/
lemma part_single {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : part {k} n = if k ≤ n then 1 / (n : ℝ) else 0 := by
  classical
  have : count {k} n = if k ≤ n then 1 else 0 := by
    unfold count
    simp only [Set.mem_singleton_iff, filter_eq', mem_Icc, hk, true_and]
    split <;> simp
  unfold part
  rw [this]
  split <;> simp

lemma single_share {k : ℕ} (hk : 1 ≤ k) : HasShare {k} 0 := by
  refine (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [part_single hk, ite_eq_left hn]

lemma all_share : HasShare (Set.Ici 1) 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : ∀ m, count (Set.Ici 1) m = m := fun m => by
    induction m with
    | zero => exact count_zero _
    | succ m ih => rw [count_succ, ih]; simp
  unfold part
  rw [this, div_self (by positivity)]

/-- The part of a finite disjoint union is the sum of the parts. -/
lemma part_union {ι : Type*} (I : Finset ι) (A : ι → Set ℕ)
    (disj : (I : Set ι).PairwiseDisjoint A) (n : ℕ) :
    part (⋃ i ∈ I, A i) n = ∑ i ∈ I, part (A i) n := by
  classical
  have : count (⋃ i ∈ I, A i) n = ∑ i ∈ I, count (A i) n := by
    unfold count
    rw [← card_biUnion]
    · congr 1
      ext k
      simp only [mem_filter, Set.mem_iUnion, mem_biUnion]
      tauto
    · intro i hi j hj ij
      refine Finset.disjoint_left.2 fun k a b => ?_
      exact Set.disjoint_left.1 (disj hi hj ij) (mem_filter.1 a).2 (mem_filter.1 b).2
  unfold part
  rw [this, Nat.cast_sum, sum_div]

/-- For finitely many disjoint sets the limit of the sum is the sum of the limits. -/
lemma finite_union {ι : Type*} (I : Finset ι) (A : ι → Set ℕ) (s : ι → ℝ)
    (disj : (I : Set ι).PairwiseDisjoint A) (h : ∀ i ∈ I, HasShare (A i) (s i)) :
    HasShare (⋃ i ∈ I, A i) (∑ i ∈ I, s i) := by
  unfold HasShare
  rw [funext (part_union I A disj)]
  exact tendsto_finsetSum I h

/-- For each `n ≥ 1` the parts of the sets with one element have the sum `1`. -/
lemma parts_sum {n : ℕ} (hn : 1 ≤ n) : HasSum (fun i => part {i + 1} n) 1 := by
  have outside : ∀ i ∉ range n, part {i + 1} n = 0 := fun i hi => by
    rw [part_single (by omega), ite_eq_right]
    simpa using hi
  have fin : HasSum (fun i => part {i + 1} n) (∑ i ∈ range n, part {i + 1} n) :=
    hasSum_sum_of_ne_finset_zero outside
  convert fin
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [sum_congr rfl fun i hi => by
    rw [part_single (by omega), ite_eq_left (Nat.succ_le_of_lt (mem_range.1 hi))]]
  simp [n0]

/-- `prob.chance.false-frequency.witness`: the sets `{1}, {2}, …` refute the claim; for finitely
many sets it is true; the parts for a fixed `n` have the sum `1`; and no additive `P` with total
`1` treats the positive integers alike. -/
theorem false_frequency :
    ((Pairwise (Disjoint on fun i : ℕ => ({i + 1} : Set ℕ))) ∧
      (∀ i : ℕ, HasShare {i + 1} 0) ∧ (⋃ i : ℕ, ({i + 1} : Set ℕ)) = Set.Ici 1 ∧
      HasShare (Set.Ici 1) 1 ∧ HasSum (fun _ : ℕ => (0 : ℝ)) 0) ∧
    (¬∀ (A : ℕ → Set ℕ) (s : ℕ → ℝ) (S : ℝ), (∀ i, A i ⊆ Set.Ici 1) → Pairwise (Disjoint on A) →
      (∀ i, HasShare (A i) (s i)) → HasShare (⋃ i, A i) S →
        Tendsto (fun n => ∑ i ∈ range n, s i) atTop (𝓝 S)) ∧
    (∀ (I : Finset ℕ) (A : ℕ → Set ℕ) (s : ℕ → ℝ), (I : Set ℕ).PairwiseDisjoint A →
      (∀ i ∈ I, HasShare (A i) (s i)) → HasShare (⋃ i ∈ I, A i) (∑ i ∈ I, s i)) ∧
    (∀ n, 1 ≤ n → HasSum (fun i => part {i + 1} n) 1) ∧
    (∀ n i, part {i + 1} n = if i + 1 ≤ n then 1 / (n : ℝ) else 0) ∧
    ∀ P : Set ℕ+ → ℝ, Additive P → ¬∃ c, ∀ k, P {k} = c := by
  have disj : Pairwise (Disjoint on fun i : ℕ => ({i + 1} : Set ℕ)) := fun i j ij => by
    simpa [Function.onFun] using ij
  have union : (⋃ i : ℕ, ({i + 1} : Set ℕ)) = Set.Ici 1 := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_Ici]
    exact ⟨fun ⟨i, h⟩ => by omega, fun h => ⟨k - 1, by omega⟩⟩
  have single : ∀ i : ℕ, HasShare {i + 1} 0 := fun i => single_share (by omega)
  refine ⟨⟨disj, single, union, all_share, hasSum_zero⟩, fun claim => ?_, finite_union,
    fun n => parts_sum, fun n i => part_single (by omega) n, fun P h => not_equal h⟩
  have := claim _ (fun _ => 0) 1 (fun i => by simp) disj single (union ▸ all_share)
  simp only [sum_const_zero] at this
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds this)

end Arche.Lessons.Next.N12Chance.NoEqualWeights
