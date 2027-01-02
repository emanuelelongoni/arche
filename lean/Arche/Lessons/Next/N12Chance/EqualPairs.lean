import Arche.Lessons.Next.N12Chance.EveryWord

/-!
# Tosses that agree in pairs

The space `C` of endless tossing with its probability `toss`, from
`Arche.Lessons.Next.N12Chance.Endless`. The places are numbered from `0`, so the pair of the places
`2k-1, 2k` of the prose is the pair `2k, 2k+1` here, with `k` from `0` on.
-/

open MeasureTheory Set
open scoped ENNReal
open Arche.Lessons.Next.N12Chance.Endless

namespace Arche.Lessons.Next.N12Chance.EqualPairs

/-- The event that all pairs agree. -/
def agree : Set C := {x | ∀ k : ℕ, x (2 * k) = x (2 * k + 1)}

/-- The event that the first `m` pairs agree. -/
def agreeTo (m : ℕ) : Set C := {x | ∀ k < m, x (2 * k) = x (2 * k + 1)}

/-- The words of length `2m` whose `m` pairs agree. -/
def words (m : ℕ) : Finset (Fin (2 * m) → Bool) :=
  Finset.univ.filter fun w => ∀ k : Fin m, w ⟨2 * k, by omega⟩ = w ⟨2 * k + 1, by omega⟩

/-! ### Its chance -/

/-- One may choose one letter for each pair, so there are `2ᵐ` such words. -/
lemma card_words (m : ℕ) : (words m).card = 2 ^ m := by
  have : (Finset.univ : Finset (Fin m → Bool)).card = (words m).card := by
    refine Finset.card_bij (fun u _ i => u ⟨i / 2, by omega⟩) ?_ ?_ ?_
    · intro u _
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k
      congr 1
      ext
      simp only
      omega
    · intro u _ v _ h
      funext k
      have := congrFun h ⟨2 * k, by omega⟩
      simpa using this
    · intro w hw
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨fun k => w ⟨2 * k, by omega⟩, Finset.mem_univ _, funext fun i => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · exact congrArg w (Fin.ext (by simp only; omega))
      · exact (hw ⟨i / 2, by omega⟩).trans (congrArg w (Fin.ext (by simp only; omega)))
  rw [← this]
  simp

/-- There are `4ᵐ` words of length `2m`. -/
lemma card_all (m : ℕ) : Fintype.card (Fin (2 * m) → Bool) = 4 ^ m := by
  simp [pow_mul]

lemma agreeTo_eq (m : ℕ) : agreeTo m = {x | start (2 * m) x ∈ words m} := by
  ext x
  simp only [agreeTo, words, start, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩

lemma measurableSet_agreeTo (m : ℕ) : MeasurableSet (agreeTo m) := by
  rw [agreeTo_eq]
  exact EveryWord.measurableSet_start (words m : Set (Fin (2 * m) → Bool))

/-- The first `m` pairs agree with the chance `2⁻ᵐ`. -/
lemma toss_agreeTo (m : ℕ) : toss (agreeTo m) = 2⁻¹ ^ m := by
  rw [agreeTo_eq, measure_words, Finset.sum_congr rfl fun w _ => toss_cyl w, Finset.sum_const,
    card_words, nsmul_eq_mul, two_mul, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

lemma agree_eq : agree = ⋂ m, agreeTo m := by
  ext x
  simp only [agree, agreeTo, mem_iInter, mem_ofPred_eq]
  exact ⟨fun h _ k _ => h k, fun h k => h (k + 1) k k.lt_succ_self⟩

lemma measurableSet_agree : MeasurableSet agree := by
  rw [agree_eq]
  exact MeasurableSet.iInter measurableSet_agreeTo

lemma toss_agree_le (m : ℕ) : toss agree ≤ 2⁻¹ ^ m := by
  rw [← toss_agreeTo m, agree_eq]
  exact measure_mono (iInter_subset _ m)

lemma toss_agree : toss agree = 0 :=
  le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp))
    toss_agree_le) bot_le

/-! ### Its size -/

/-- Write each letter twice. -/
def twice (x : C) : C := fun i => x (i / 2)

/-- Writing each letter twice matches the set of all sequences with `agree`. -/
lemma twice_bijOn : BijOn twice univ agree := by
  refine ⟨fun x _ k => ?_, fun x _ y _ h => funext fun k => ?_, fun y hy => ?_⟩
  · exact congrArg x (by omega)
  · simpa [twice] using congrFun h (2 * k)
  · refine ⟨fun k => y (2 * k), mem_univ _, funext fun i => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact congrArg y (by omega)
    · exact (hy (i / 2)).trans (congrArg y (by omega))

lemma not_countable_agree : ¬ agree.Countable := fun h => by
  rw [← twice_bijOn.image_eq] at h
  exact not_countable (countable_of_injective_of_countable_image twice_bijOn.injOn h)

/-- Certifies `prob.chance.eg-equal-pairs`. Of the `4ᵐ` words of length `2m` exactly `2ᵐ` agree in
pairs, and the first `m` pairs agree with the chance `2⁻ᵐ`. All pairs agree on the intersection of
these events, which is an event of chance at most `2⁻ᵐ` for every `m`, hence zero. Writing each
letter twice is a bijection of the set of all sequences onto it, and it is not countable. -/
theorem equal_pairs :
    (∀ m : ℕ, Fintype.card (Fin (2 * m) → Bool) = 4 ^ m ∧ (words m).card = 2 ^ m ∧
      agreeTo m = {x | start (2 * m) x ∈ words m} ∧
      MeasurableSet (agreeTo m) ∧ toss (agreeTo m) = 2⁻¹ ^ m) ∧
    agree = ⋂ m, agreeTo m ∧ MeasurableSet agree ∧ (∀ m : ℕ, toss agree ≤ 2⁻¹ ^ m) ∧
    toss agree = 0 ∧ BijOn twice univ agree ∧ ¬ agree.Countable :=
  ⟨fun m => ⟨card_all m, card_words m, agreeTo_eq m, measurableSet_agreeTo m, toss_agreeTo m⟩,
    agree_eq, measurableSet_agree, toss_agree_le, toss_agree, twice_bijOn, not_countable_agree⟩

end Arche.Lessons.Next.N12Chance.EqualPairs
