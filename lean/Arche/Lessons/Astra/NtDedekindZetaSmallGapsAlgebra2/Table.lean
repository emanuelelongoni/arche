import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Colours

/-! An exhaustive table. The bound comes from the forms and applies to every integral representation. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Table

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

open Powers Colours

def samples : List ℤ := (List.range 19).map fun (i : ℕ) => (i : ℤ) - 9

def table (f : F) : List ℕ :=
  ((samples.flatMap fun x => samples.map fun y => (eval f x y).toNat).filter
    (fun p => decide (p < 100 ∧ p.Prime))).eraseDups.insertionSort (· ≤ ·)

lemma first : table b1 = [23] := by decide +kernel
lemma second : table b2 = [2, 7, 71, 79] := by decide +kernel
lemma third : table b3 = [3, 5, 13, 19, 59, 61, 83] := by decide +kernel

lemma covered (x : ℤ) (h : x ^ 2 < 100) : x ∈ samples := by
  have a : -10 < x := by by_contra! h'; nlinarith
  have b : x < 10 := by by_contra! h'; nlinarith
  rw [samples, List.mem_map]
  refine ⟨(x + 9).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · omega

lemma exact_table (f : F) (bound : ∀ x y, x ^ 2 + y ^ 2 ≤ eval f x y) (p : ℕ) :
    p ∈ table f ↔ p < 100 ∧ p.Prime ∧ represents f p := by
  simp only [table, List.mem_insertionSort, List.mem_eraseDups, List.mem_filter,
    decide_eq_true_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨x, _, y, _, rfl⟩, h, hp⟩
    exact ⟨h, hp, x, y, (Int.toNat_of_nonneg
      ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (bound x y))).symm⟩
  rintro ⟨h, hp, x, y, e⟩
  have hxy := bound x y
  rw [e] at hxy
  have : (p : ℤ) < 100 := by exact_mod_cast h
  exact ⟨⟨x, covered x (by nlinarith [sq_nonneg y]), y,
    covered y (by nlinarith [sq_nonneg x]), by rw [e, Int.toNat_natCast]⟩, h, hp⟩

lemma below (p : ℕ) :
    (p < 100 ∧ occurs p 1 ↔ p ∈ [23]) ∧
    (p < 100 ∧ occurs p (c ^ 2) ↔ p ∈ [2, 7, 71, 79]) ∧
    (p < 100 ∧ occurs p c ↔ p ∈ [3, 5, 13, 19, 59, 61, 83]) ∧
    (p < 100 ∧ occurs p (c ^ 3) ↔ p ∈ [3, 5, 13, 19, 59, 61, 83]) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := rows p
  rw [h₁, h₂, h₃, h₄, ← first, ← second, ← third]
  have h (x y : ℤ) : x ^ 2 + y ^ 2 ≤ eval b3 x y := by
    simp only [b3, eval]
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  refine ⟨(exact_table _ ?_ p).symm, (exact_table _ ?_ p).symm,
    (exact_table _ h p).symm, (exact_table _ h p).symm⟩
  · intro x y
    simp only [b1, eval]
    nlinarith [sq_nonneg y]
  · intro x y
    simp only [b2, eval]
    nlinarith [sq_nonneg x, sq_nonneg y]

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Table
