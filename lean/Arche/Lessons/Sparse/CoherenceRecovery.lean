import Arche.Lessons.Sparse.NullSpace

/-! `ana.sparse.coherence-recovery`: small coherence gives recovery. -/

namespace Arche.Lessons.Sparse.CoherenceRecovery

open Finset Matrix Shared NullSpace

variable {m n : ℕ}

/-- For `n ≥ 2` the largest `|⟨a_i, a_j⟩|` with `i ≠ j` exists. -/
lemma coherence_exists (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) : ∃ μ, IsCoherence A μ := by
  have hf : {t | ∃ i j, i ≠ j ∧ t = |col A i j|}.Finite :=
    (Set.finite_range fun p : Fin n × Fin n => |col A p.1 p.2|).subset
      (by rintro _ ⟨i, j, _, rfl⟩; exact ⟨(i, j), rfl⟩)
  have hne : {t | ∃ i j, i ≠ j ∧ t = |col A i j|}.Nonempty :=
    ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, rfl⟩
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ id hf hne
  exact ⟨μ, hμ, fun t ht => hmax t ht⟩

lemma coherence_nonneg {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (h : IsCoherence A μ) : 0 ≤ μ := by
  obtain ⟨i, j, _, rfl⟩ := h.1
  exact abs_nonneg _

/-- The product of `Av` with the column `a_i`. -/
lemma product_with_column (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ∑ k, A k i * (A *ᵥ v) k = ∑ j, v j * col A i j := by
  simp only [mulVec, dotProduct, Shared.col, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Step 1: each entry of a kernel vector is a small part of the whole. -/
lemma one_entry {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : UnitColumns A)
    (hμ : IsCoherence A μ) {v : Fin n → ℝ} (hv : A *ᵥ v = 0) (i : Fin n) :
    |v i| ≤ μ / (1 + μ) * l1 v := by
  have hμ0 := coherence_nonneg hμ
  have h0 : 0 = v i + ∑ j ∈ univ.erase i, v j * col A i j := by
    have h := product_with_column A v i
    have hii : col A i i = 1 := by rw [← hA i]; exact sum_congr rfl fun k _ => by ring
    rw [hv, ← add_sum_erase _ _ (mem_univ i), hii, mul_one] at h
    simpa using h
  have hsum : l1 v - |v i| = ∑ j ∈ univ.erase i, |v j| := by
    rw [l1, ← add_sum_erase _ _ (mem_univ i)]
    ring
  have key : |v i| ≤ μ * (l1 v - |v i|) := by
    calc |v i| = |∑ j ∈ univ.erase i, v j * col A i j| := by
          rw [eq_neg_of_add_eq_zero_left h0.symm, abs_neg]
      _ ≤ ∑ j ∈ univ.erase i, |v j * col A i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ univ.erase i, μ * |v j| := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hμ.2 ⟨i, j, (ne_of_mem_erase hj).symm, rfl⟩)
            (abs_nonneg _)
      _ = μ * (l1 v - |v i|) := by rw [hsum, mul_sum]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- Step 2: the entries on few places are less than half of the whole. -/
lemma few_entries {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hA : UnitColumns A)
    (hμ : IsCoherence A μ) {s : ℕ} (hs : (2 * (s : ℝ) - 1) * μ < 1) : NullSpaceProperty A s := by
  intro v hv0 hv S hS
  have hμ0 := coherence_nonneg hμ
  have hpos : 0 < l1 v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact (abs_pos.mpr hi).trans_le
      (single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hpart : l1 (part S v) = ∑ i ∈ S, |v i| := by
    unfold l1 part
    rw [← sum_subset (subset_univ S) fun i _ hi => by simp [hi]]
    exact sum_congr rfl fun i hi => by simp [hi]
  have hfrac : 0 ≤ μ / (1 + μ) * l1 v := by positivity
  have h1 : l1 (part S v) ≤ s * (μ / (1 + μ) * l1 v) := by
    rw [hpart]
    refine (sum_le_card_nsmul S _ _ fun i _ => one_entry hA hμ hv i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hfrac
  have h2 : s * (μ / (1 + μ)) < 1 / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    linarith
  have half : l1 (part S v) < 1 / 2 * l1 v := by
    refine h1.trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right h2 hpos
  have := l1_split S v
  linarith

/-- `ana.sparse.coherence-recovery.proof`. If the columns have length one and
`(2s-1) μ(A) < 1`, then every `s`-sparse vector is recovered by the smallest sum of absolute
values, and it is the only `s`-sparse vector with its measurements. -/
theorem coherenceRecovery (A : Matrix (Fin m) (Fin n) ℝ) (hA : UnitColumns A) {μ : ℝ}
    (hμ : IsCoherence A μ) (s : ℕ) (hs : (2 * (s : ℝ) - 1) * μ < 1) (x : Fin n → ℝ)
    (hx : IsSparse s x) :
    (∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z) ∧
    (∀ z, IsSparse s z → A *ᵥ z = A *ᵥ x → z = x) := by
  have all := (nullSpace A s).mpr (few_entries hA hμ hs)
  refine ⟨all x hx, fun z hz e => ?_⟩
  by_contra hne
  exact lt_asymm (all x hx z hne e) (all z hz x (Ne.symm hne) e.symm)

end Arche.Lessons.Sparse.CoherenceRecovery
