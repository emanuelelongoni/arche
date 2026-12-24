import Arche.Lessons.Sparse.Shared

/-! `ana.sparse.null-space`: recovery and the kernel. -/

namespace Arche.Lessons.Sparse.NullSpace

open Finset Matrix Shared

variable {m n : ℕ}

/-- The null space property of order `s`. -/
def NullSpaceProperty (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : Prop :=
  ∀ v, v ≠ 0 → A *ᵥ v = 0 → ∀ S : Finset (Fin n), S.card ≤ s → l1 (part S v) < l1 (part Sᶜ v)

/-- Step 1: the kernel condition gives recovery. -/
lemma recovered {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ} (h : NullSpaceProperty A s)
    {x : Fin n → ℝ} (hx : IsSparse s x) : Recovered A x := by
  intro z hzx hA
  let S := supp x
  let v := z - x
  have hv := h v (sub_ne_zero.mpr hzx) (by simp [v, mulVec_sub, hA]) S hx
  have h0 : ∀ i ∉ S, x i = 0 := fun i hi => by simpa [S, mem_supp] using hi
  have on : part S z = x + part S v := by
    funext i
    by_cases hi : i ∈ S
    · simp [part, hi, v]
    · simp [part, hi, h0 i hi]
  have off : part Sᶜ z = part Sᶜ v := by
    funext i
    by_cases hi : i ∈ S
    · simp [part, hi]
    · simp [part, hi, v, h0 i hi]
  have low : l1 x ≤ l1 (x + part S v) + l1 (part S v) := by
    have := l1_add_le (x + part S v) (-part S v)
    rwa [add_neg_cancel_right, l1_neg] at this
  calc l1 x ≤ l1 (x + part S v) + l1 (part S v) := low
    _ < l1 (x + part S v) + l1 (part Sᶜ v) := by linarith
    _ = l1 z := by rw [l1_split S z, on, off]

/-- Step 2: recovery gives the kernel condition. Compare `v_S` with `-v_{Sᶜ}`. -/
lemma nullSpaceProperty {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ}
    (h : ∀ x, IsSparse s x → Recovered A x) : NullSpaceProperty A s := by
  intro v hv hA S hS
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  have hsum : part S v + part Sᶜ v = v := part_add_part hd (by simp)
  have hne : -part Sᶜ v ≠ part S v := by
    intro e
    have h1 := part_eq_zero hd e.symm
    rw [h1, neg_eq_zero] at e
    exact hv (by rw [← hsum, h1, e, add_zero])
  have := h _ (isSparse_part hS v) (-part Sᶜ v) hne (by
    rw [mulVec_neg, neg_eq_iff_add_eq_zero, ← mulVec_add, add_comm, hsum, hA])
  rwa [l1_neg] at this

/-- `ana.sparse.null-space.proof`. Every `s`-sparse vector is recovered by the smallest sum of
absolute values if and only if the matrix has the null space property of order `s`. -/
theorem nullSpace (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    (∀ x, IsSparse s x → ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z) ↔
    (∀ v, v ≠ 0 → A *ᵥ v = 0 → ∀ S : Finset (Fin n), S.card ≤ s →
      l1 (part S v) < l1 (part Sᶜ v)) :=
  ⟨nullSpaceProperty, fun h _ hx => recovered h hx⟩

end Arche.Lessons.Sparse.NullSpace
