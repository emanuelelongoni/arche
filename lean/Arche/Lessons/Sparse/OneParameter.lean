import Arche.Lessons.Sparse.Spark
import Arche.Lessons.Sparse.NullSpace

/-! `x.ana.sparse.one-parameter`: a matrix with one parameter. -/

namespace Arche.Lessons.Sparse.OneParameter

open Finset Matrix Shared

/-- The matrix with the rows `(1, 0, 1)` and `(0, 1, b)`. -/
def mat (b : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, b]

lemma mat_mulVec (b : ℝ) (v : Fin 3 → ℝ) : mat b *ᵥ v = ![v 0 + v 2, v 1 + b * v 2] := by
  funext i
  fin_cases i <;> simp [mat, mulVec, dotProduct, Fin.sum_univ_three]

/-- Step 1: the kernel consists of the multiples of `(1, b, -1)`. -/
lemma kernel (b : ℝ) (v : Fin 3 → ℝ) : mat b *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ![1, b, -1] := by
  rw [mat_mulVec]
  constructor
  · intro h
    have h0 : v 0 + v 2 = 0 := congrFun h 0
    have h1 : v 1 + b * v 2 = 0 := congrFun h 1
    refine ⟨-v 2, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i <;> simp
    ring

/-- Step 2: no kernel vector except zero has at most two nonzero entries. -/
lemma uniqueness {b : ℝ} (hb : 0 < b) : Spark.Determined (mat b) 1 := by
  refine ((Spark.spark 1).1 (mat b)).1.mpr fun v hv hA => ?_
  obtain ⟨c, rfl⟩ := (kernel b v).mp hA
  by_contra hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul _ _)
  have : supp (c • ![1, b, -1]) = univ := by
    ext i
    fin_cases i <;> simp [mem_supp, hc, hb.ne']
  rw [IsSparse, this] at hv
  simp at hv

/-- Step 3: the condition on the kernel says that `b < 2`. -/
lemma recovery {b : ℝ} (hb : 0 < b) : (∀ x, IsSparse 1 x → Recovered (mat b) x) ↔ b < 2 := by
  refine (NullSpace.nullSpace (mat b) 1).trans ⟨fun h => ?_, fun h2 v hv hA S hS => ?_⟩
  · have := h (![1, b, -1]) (fun e => by simpa using congrFun e 0)
      ((kernel b _).mpr ⟨1, (one_smul _ _).symm⟩) {1} (by simp)
    simp [l1, part, Fin.sum_univ_three, abs_of_pos hb] at this
    linarith
  · obtain ⟨c, rfl⟩ := (kernel b v).mp hA
    have hc : 0 < |c| := abs_pos.mpr (by rintro rfl; exact hv (zero_smul _ _))
    have hcb : 0 < |c| * b := mul_pos hc hb
    have hc2 : |c| * b < |c| * 2 := mul_lt_mul_of_pos_left h2 hc
    obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp hS
    rcases subset_singleton_iff.mp hi with rfl | rfl
    · simp [l1, part, Fin.sum_univ_three, abs_mul, abs_of_pos hb]
      linarith
    · fin_cases i <;> simp [l1, part, Fin.sum_univ_three, abs_mul, abs_of_pos hb] <;> linarith

/-- Step 4: for `b = 3` and `x = (0,1,0)` the sum is least for `(-1/3, 0, 1/3)` only. -/
lemma example_three : mat 3 *ᵥ ![-1 / 3, 0, 1 / 3] = mat 3 *ᵥ ![0, 1, 0] ∧
    l1 ![-1 / 3, 0, 1 / 3] = 2 / 3 ∧
    ∀ z, mat 3 *ᵥ z = mat 3 *ᵥ ![0, 1, 0] → z ≠ ![-1 / 3, 0, 1 / 3] → 2 / 3 < l1 z := by
  refine ⟨?_, ?_, fun z hz hne => ?_⟩
  · rw [mat_mulVec, mat_mulVec]
    funext i
    fin_cases i <;> norm_num
  · simp only [l1, Fin.sum_univ_three]
    norm_num [abs_of_pos, abs_of_neg]
  · obtain ⟨c, hc⟩ := (kernel 3 (z - ![0, 1, 0])).mp (by rw [mulVec_sub, hz, sub_self])
    obtain ⟨t, rfl⟩ : ∃ t, c = -t := ⟨-c, (neg_neg c).symm⟩
    have hzt : z = ![-t, 1 - 3 * t, t] := by
      rw [← sub_add_cancel z ![0, 1, 0], hc]
      funext i
      fin_cases i <;> simp
      ring
    subst hzt
    have ht : t ≠ 1 / 3 := by
      rintro rfl
      exact hne (by funext i; fin_cases i <;> norm_num)
    have hl : l1 ![-t, 1 - 3 * t, t] = 2 * |t| + |1 - 3 * t| := by
      simp [l1, Fin.sum_univ_three]
      ring
    rw [hl]
    rcases lt_or_gt_of_ne ht with h | h
    · rcases lt_or_ge t 0 with h0 | h0
      · rw [abs_of_neg h0, abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_nonneg h0, abs_of_pos (by linarith)]
        linarith
    · rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith

/-- `x.ana.sparse.one-parameter.solution`. (a) For every `b > 0` a vector with at most one nonzero
entry is the only one of this kind with its measurements. (b) All these vectors are recovered
exactly for `b < 2`. (c) For `b = 3` and `x = (0,1,0)` the vector `(-1/3, 0, 1/3)` has the same
measurements, its sum is `2/3`, and every other solution has a larger sum. -/
theorem oneParameter :
    (∀ b : ℝ, 0 < b → ∀ x z : Fin 3 → ℝ, IsSparse 1 x → IsSparse 1 z →
      mat b *ᵥ x = mat b *ᵥ z → x = z) ∧
    (∀ b : ℝ, 0 < b → ((∀ x, IsSparse 1 x → Recovered (mat b) x) ↔ b < 2)) ∧
    (mat 3 *ᵥ ![-1 / 3, 0, 1 / 3] = mat 3 *ᵥ ![0, 1, 0] ∧ l1 ![-1 / 3, 0, 1 / 3] = 2 / 3 ∧
      ∀ z, mat 3 *ᵥ z = mat 3 *ᵥ ![0, 1, 0] → z ≠ ![-1 / 3, 0, 1 / 3] → 2 / 3 < l1 z) :=
  ⟨fun _ hb => uniqueness hb, fun _ hb => recovery hb, example_three⟩

end Arche.Lessons.Sparse.OneParameter
