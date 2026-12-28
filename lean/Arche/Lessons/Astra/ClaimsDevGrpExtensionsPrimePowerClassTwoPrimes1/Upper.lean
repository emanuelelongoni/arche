import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsPrimePowerClassTwoPrimes1.Upper
open Finset

/-- Two distinct unit vectors give a strict triangle inequality.
Adding the remaining terms cannot recover the loss. -/
private theorem short {d : ℕ} (z : Fin d → ℂ) (h : ∀ i, ‖z i‖ = 1)
    (hne : ∃ i j, z i ≠ z j) : ‖∑ i, z i‖ < (d : ℝ) := by
  obtain ⟨i, j, hij⟩ := hne
  have ne : j ≠ i := fun e => hij (congrArg z e.symm)
  have pair : ‖z i + z j‖ < ‖z i‖ + ‖z j‖ := by
    refine lt_of_le_of_ne (norm_add_le _ _) (fun e => hij ?_)
    simpa [h] using norm_add_eq_iff_real.mp e
  let s := (univ.erase i).erase j
  have split (f : Fin d → ℂ) :
      ∑ l, f l = (f i + f j) + ∑ l ∈ s, f l := by
    rw [add_assoc, add_sum_erase _ _ (show j ∈ univ.erase i by simp [ne]),
      add_sum_erase _ _ (mem_univ i)]
  rw [split z]
  calc
    _ ≤ ‖z i + z j‖ + ‖∑ l ∈ s, z l‖ := norm_add_le _ _
    _ < (‖z i‖ + ‖z j‖) + ∑ l ∈ s, ‖z l‖ := add_lt_add_of_lt_of_le pair (norm_sum_le _ _)
    _ = ∑ l, ‖z l‖ := by
      rw [add_assoc, add_sum_erase _ (fun l => ‖z l‖) (show j ∈ univ.erase i by simp [ne]),
        add_sum_erase _ (fun l => ‖z l‖) (mem_univ i)]
    _ = _ := by simp [h]

theorem upper {n d : ℕ} [NeZero n] [NeZero d] (z : Fin d → ℂ)
    (hz : ∀ i, z i ^ n = 1) (hne : ∃ i j, z i ≠ z j) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => k.Coprime n), ‖(∑ i, z i ^ k) / (d : ℂ)‖) < 1 := by
  have h (i) := Complex.norm_eq_one_of_pow_eq_one (hz i) (NeZero.ne n)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let A (k : ℕ) := ‖(∑ i, z i ^ k) / (d : ℂ)‖
  let S := (Finset.Icc 1 n).filter (fun k => k.Coprime n)
  have h1 : 1 ∈ S := by simp [S, Nat.one_le_iff_ne_zero, NeZero.ne n]
  have weak (k : ℕ) : A k ≤ 1 := by
    unfold A
    rw [norm_div, Complex.norm_natCast, div_le_one hd]
    exact (norm_sum_le _ _).trans (by simp [norm_pow,h])
  have strict : A 1 < 1 := by
    simp only [A, pow_one, norm_div, Complex.norm_natCast, div_lt_one hd]
    exact short z h hne
  change (∏ k ∈ S, A k) < 1
  rw [← mul_prod_erase _ A h1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => weak k))) strict

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsPrimePowerClassTwoPrimes1.Upper
