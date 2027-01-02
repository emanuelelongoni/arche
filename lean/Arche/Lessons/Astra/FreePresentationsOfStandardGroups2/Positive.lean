import Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Shared

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Positive

open Shared Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

private lemma reverse {n : ℕ} {w : List ℕ} (hw : Low n w) :
    val n w.reverse = (val n w)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi : i < n := hw i (by simp)
    have h : (s n i)⁻¹ = s n i := inv_eq_iff_mul_eq_one.mpr (invol hi)
    rw [List.reverse_cons, app, cons, cons, nil, mul_one, mul_inv_rev, h,
      ih (fun j hj => hw j (List.mem_cons_of_mem i hj))]

theorem positive (n : ℕ) (g : W n) : ∃ w : List ℕ, Low n w ∧ val n w = g := by
  let H : Subgroup (W n) := {
    carrier := {x | ∃ w : List ℕ, Low n w ∧ val n w = x}
    one_mem' := ⟨[], by simp [Low], rfl⟩
    mul_mem' := by
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      refine ⟨u ++ v, ?_, app n u v⟩
      intro i hi
      exact (List.mem_append.mp hi).elim (hu i) (hv i)
    inv_mem' := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w.reverse, fun i hi => hw i (List.mem_reverse.mp hi), reverse hw⟩ }
  refine PresentedGroup.generated_by _ H ?_ g
  intro j
  exact ⟨[j.val], by simp [Low], by simp [s]⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Positive
