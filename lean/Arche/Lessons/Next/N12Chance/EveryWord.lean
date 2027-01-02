import Arche.Lessons.Next.N12Chance.Endless

/-!
# Every word appears sooner or later

The space `C` of endless tossing with its probability `toss`, from
`Arche.Lessons.Next.N12Chance.Endless`. The places are numbered from `0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open Arche.Lessons.Next.N12Chance.Endless

namespace Arche.Lessons.Next.N12Chance.EveryWord

/-- The word `w` stands in `x` from the place `j` on. -/
def OccursAt {k : ℕ} (w : Fin k → Bool) (x : C) (j : ℕ) : Prop := ∀ i : Fin k, x (j + i) = w i

/-- The set of sequences in which `w` occurs nowhere. -/
def nowhere {k : ℕ} (w : Fin k → Bool) : Set C := {x | ∀ j, ¬ OccursAt w x j}

/-! ### Step 1: one word -/

/-- A set that depends on the first `n` tosses only is an event. -/
lemma measurableSet_start {n : ℕ} (T : Set (Fin n → Bool)) :
    MeasurableSet {x : C | start n x ∈ T} := by
  have : {x : C | start n x ∈ T} = ⋃ w ∈ T, cyl w := by
    ext x; simp [mem_cyl]
  rw [this]
  exact MeasurableSet.biUnion T.to_countable fun w _ => measurableSet_cyl w

/-- Whether `w` begins at the place `j` depends on finitely many tosses, so this is an event. -/
lemma measurableSet_occursAt {k : ℕ} (w : Fin k → Bool) (j : ℕ) :
    MeasurableSet {x : C | OccursAt w x j} :=
  measurableSet_start (n := j + k) {u | ∀ i : Fin k, u ⟨j + i, by omega⟩ = w i}

lemma measurableSet_nowhere {k : ℕ} (w : Fin k → Bool) : MeasurableSet (nowhere w) := by
  have : nowhere w = ⋂ j, {x : C | OccursAt w x j}ᶜ := by ext x; simp [nowhere]
  rw [this]
  exact MeasurableSet.iInter fun j => (measurableSet_occursAt w j).compl

/-- The words of length `m * k`, cut into `m` blocks of length `k`. -/
def blocks (m k : ℕ) : (Fin (m * k) → Bool) ≃ (Fin m → Fin k → Bool) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- The words of length `m * k` none of whose blocks is `w`. -/
def noBlock (m : ℕ) {k : ℕ} (w : Fin k → Bool) : Finset (Fin (m * k) → Bool) :=
  Finset.univ.filter fun u => ∀ b, blocks m k u b ≠ w

/-- There are exactly `(2ᵏ - 1)ᵐ` such words. -/
lemma card_noBlock (m : ℕ) {k : ℕ} (w : Fin k → Bool) :
    (noBlock m w).card = (2 ^ k - 1) ^ m := by
  have : (noBlock m w).map (blocks m k).toEmbedding =
      Fintype.piFinset fun _ : Fin m => Finset.univ.erase w := by
    ext f
    simp only [noBlock, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply, Fintype.mem_piFinset, Finset.mem_erase, and_true]
  rw [← Finset.card_map (blocks m k).toEmbedding, this, Fintype.card_piFinset]
  simp

/-- If `w` does not occur, then none of the first `m` blocks is `w`. -/
lemma nowhere_subset (m : ℕ) {k : ℕ} (w : Fin k → Bool) :
    nowhere w ⊆ {x | start (m * k) x ∈ noBlock m w} := by
  intro x hx
  simp only [noBlock, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  intro b hb
  refine hx (k * b) fun i => ?_
  rw [← hb]
  simp [blocks, start, Equiv.arrowCongr, finProdFinEquiv, add_comm]

/-- The chance that `w` does not occur is at most `(1 - 2⁻ᵏ)ᵐ` for every `m`. -/
lemma nowhere_le (m : ℕ) {k : ℕ} (w : Fin k → Bool) : toss (nowhere w) ≤ (1 - 2⁻¹ ^ k) ^ m := by
  refine (measure_mono (nowhere_subset m w)).trans (le_of_eq ?_)
  rw [measure_words, Finset.sum_congr rfl fun u _ => toss_cyl u, Finset.sum_const, card_noBlock,
    nsmul_eq_mul, mul_comm m k, pow_mul, Nat.cast_pow, ← mul_pow]
  congr 1
  rw [ENNReal.natCast_sub, ENNReal.sub_mul (by simp)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul]
  rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- Part (a). (For the empty word, which always occurs, the statement is trivial.) -/
lemma toss_nowhere {k : ℕ} (w : Fin k → Bool) : toss (nowhere w) = 0 := by
  have hlt : (1 : ℝ≥0∞) - 2⁻¹ ^ k < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pow_ne_zero _ (by simp))
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
    fun m => nowhere_le m w) bot_le

/-! ### Step 2: all words -/

/-- The word `w ⋯ w`, which repeats `w` exactly `r` times. -/
def rep (r : ℕ) {k : ℕ} (w : Fin k → Bool) : Fin (r * k) → Bool := fun i => w i.modNat

/-- The word `w ⋯ w` contains `w` at `r` different places. -/
lemma occursAt_of_rep {r k : ℕ} {w : Fin k → Bool} {x : C} {j : ℕ} (h : OccursAt (rep r w) x j)
    {a : ℕ} (ha : a < r) : OccursAt w x (j + a * k) := by
  intro i
  have hlt : a * k + i < r * k := by
    have h1 : (a + 1) * k ≤ r * k := Nat.mul_le_mul_right k ha
    have h2 := i.2
    rw [add_mul, one_mul] at h1; omega
  have := h ⟨a * k + i, hlt⟩
  rw [add_assoc, this, rep]
  congr 1
  ext
  simp [Fin.modNat, Nat.mod_eq_of_lt i.2]

/-- If `w` occurs only finitely often, then for some `r ≥ 1` the word `w ⋯ w` does not occur. -/
lemma exists_rep_nowhere {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) (x : C)
    (h : {j | OccursAt w x j}.Finite) : ∃ r, 1 ≤ r ∧ x ∈ nowhere (rep r w) := by
  refine ⟨h.toFinset.card + 1, by omega, fun j hj => ?_⟩
  have hsub : (Finset.range (h.toFinset.card + 1)).image (fun a => j + a * k) ⊆ h.toFinset := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
    exact h.mem_toFinset.2 (occursAt_of_rep hj (Finset.mem_range.1 ha))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ fun a b hab => ?_, Finset.card_range] at hc
  · omega
  · exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel hab)

/-- The event that all finite words occur, each of them infinitely often. -/
def allWords : Set C := {x | ∀ (k : ℕ) (w : Fin k → Bool), {j | OccursAt w x j}.Infinite}

lemma measurableSet_allWords : MeasurableSet allWords := by
  have : allWords = ⋂ (k : ℕ) (w : Fin k → Bool) (N : ℕ), ⋃ (j : ℕ) (_ : N < j),
      {x : C | OccursAt w x j} := by
    ext x
    simp only [allWords, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    refine forall₂_congr fun k w => ⟨fun h N => ?_, fun h => infinite_of_not_bddAbove ?_⟩
    · obtain ⟨j, hj, hN⟩ := h.exists_gt N
      exact ⟨j, hN, hj⟩
    · rintro ⟨N, hN⟩
      obtain ⟨j, hj, ho⟩ := h N
      exact absurd (hN ho) (not_le.2 hj)
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun w => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_occursAt w j

/-- The exceptions lie in the union of the events that some nonempty word does not occur. -/
lemma compl_allWords_subset :
    allWordsᶜ ⊆ ⋃ (k : ℕ) (_ : 1 ≤ k) (w : Fin k → Bool), nowhere w := by
  intro x hx
  simp only [allWords, mem_compl_iff, mem_ofPred_eq, not_forall, not_infinite] at hx
  obtain ⟨k, w, hfin⟩ := hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- the empty word occurs at every place
    refine absurd hfin (Set.Infinite.not_finite ?_)
    have : {j | OccursAt w x j} = univ := eq_univ_of_forall fun j i => i.elim0
    rw [this]; exact infinite_univ
  · obtain ⟨r, hr, hx⟩ := exists_rep_nowhere hk w x hfin
    simp only [mem_iUnion]
    exact ⟨r * k, Nat.mul_pos hr hk, rep r w, hx⟩

/-- Part (b). -/
lemma toss_allWords : toss allWords = 1 := by
  refine (prob_compl_eq_zero_iff measurableSet_allWords).1 (measure_mono_null
    compl_allWords_subset ?_)
  exact measure_iUnion_null fun k => measure_iUnion_null fun _ => measure_iUnion_null fun w =>
    toss_nowhere w

/-! ### Step 3: without the word `11` -/

lemma nowhere_pair {a b : Bool} {x : C} :
    x ∈ nowhere ![a, b] ↔ ∀ j, ¬ (x j = a ∧ x (j + 1) = b) := by
  simp [nowhere, OccursAt, Fin.forall_fin_two]

/-- Zero at every second place, and `y` at the others. (The places `2, 4, …` of the prose are the
places `1, 3, …` here.) -/
def spread (y : C) : C := fun i => if i % 2 = 1 then false else y (i / 2)

lemma spread_injective : Function.Injective spread := fun y z h => by
  funext i
  simpa [spread] using congrFun h (2 * i)

lemma spread_mem (y : C) : spread y ∈ nowhere ![true, true] := by
  rw [nowhere_pair]
  rintro j ⟨h1, h2⟩
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have : (j + 1) % 2 = 1 := by omega
    simp [spread, this] at h2
  · simp [spread, h] at h1

/-- Part (c). -/
lemma not_countable_nowhere : ¬ (nowhere ![true, true]).Countable := fun h => by
  refine not_countable ?_
  have := (h.preimage_of_injOn spread_injective.injOn : (spread ⁻¹' _).Countable)
  rwa [eq_univ_of_forall (s := spread ⁻¹' nowhere ![true, true]) spread_mem] at this

/-! ### Step 4: without the word `10` -/

/-- First `j` zeros, then only ones. -/
def zerosOnes (j : ℕ) : C := fun i => decide (j ≤ i)

/-- The sequence of zeros only. -/
def zeros : C := fun _ => false

lemma nowhere_one_zero : nowhere ![true, false] = insert zeros (range zerosOnes) := by
  classical
  ext x
  rw [nowhere_pair, mem_insert_iff, mem_range]
  constructor
  · intro h
    by_cases h1 : ∃ j, x j = true
    · -- after the first one only ones can follow
      refine Or.inr ⟨Nat.find h1, funext fun i => ?_⟩
      by_cases hi : Nat.find h1 ≤ i
      · have : x i = true := by
          induction i, hi using Nat.le_induction with
          | base => exact Nat.find_spec h1
          | succ i _ ih =>
            have := h i
            simpa [ih] using this
        simp [zerosOnes, hi, this]
      · have := Nat.find_min h1 (not_le.1 hi)
        simp only [zerosOnes, hi, decide_false]
        simpa using this
    · exact Or.inl (funext fun i => by
        simpa [zeros] using fun e => h1 ⟨i, e⟩)
  · rintro (rfl | ⟨n, rfl⟩) j ⟨h1, h2⟩
    · simp [zeros] at h1
    · simp only [zerosOnes, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
      omega

lemma zerosOnes_injective : Function.Injective zerosOnes := fun a b h => by
  have h1 := congrFun h a
  have h2 := congrFun h b
  simp only [zerosOnes, le_refl, decide_true, true_eq_decide_iff, decide_eq_true_eq] at h1 h2
  omega

lemma zeros_notMem : zeros ∉ range zerosOnes := by
  rintro ⟨j, h⟩
  simpa [zeros, zerosOnes] using congrFun h j

/-- Certifies `x.prob.chance.every-word.solution`. (a) A nonempty word occurs nowhere with chance
zero. (b) With chance one all finite words occur, each infinitely often. (c) Uncountably many
sequences do not contain `11`, although their chance is zero. (d) The sequences without `10` are the
sequence of zeros and the sequences of `j` zeros followed by ones; they are countably infinitely
many. -/
theorem every_word :
    (∀ (k : ℕ) (_ : 1 ≤ k) (w : Fin k → Bool), MeasurableSet (nowhere w) ∧ toss (nowhere w) = 0) ∧
    (MeasurableSet allWords ∧ toss allWords = 1) ∧
    (¬ (nowhere ![true, true]).Countable ∧ toss (nowhere ![true, true]) = 0) ∧
    (nowhere ![true, false] = insert zeros (range zerosOnes) ∧
      Function.Injective zerosOnes ∧ zeros ∉ range zerosOnes ∧
      (nowhere ![true, false]).Countable ∧ (nowhere ![true, false]).Infinite) := by
  refine ⟨fun _ _ w => ⟨measurableSet_nowhere w, toss_nowhere w⟩,
    ⟨measurableSet_allWords, toss_allWords⟩, ⟨not_countable_nowhere, toss_nowhere _⟩,
    nowhere_one_zero, zerosOnes_injective, zeros_notMem, ?_, ?_⟩
  · rw [nowhere_one_zero]; exact (countable_range _).insert _
  · rw [nowhere_one_zero]
    exact (infinite_range_of_injective zerosOnes_injective).mono (subset_insert _ _)

end Arche.Lessons.Next.N12Chance.EveryWord
