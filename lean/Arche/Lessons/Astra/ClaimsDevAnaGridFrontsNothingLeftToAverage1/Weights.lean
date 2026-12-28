import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Weights

open Finset
noncomputable section

def front (j : ℤ) : ℝ := if j ≤ 0 then 1 else 0

def S (a : ℤ →₀ ℝ) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ m ∈ a.support, a m * v (j - m)

/-- Claim m2. The drop at one place detects the corresponding weight. -/
theorem drops (a : ℤ →₀ ℝ) :
    (∀ j, S a front j - S a front (j+1) = a j) ∧
    (Antitone (S a front) ↔ ∀ m, 0 ≤ a m) ∧
    ((∀ m, 0 ≤ a m) → ∀ v, Antitone v → Antitone (S a v)) := by
  have diff (j : ℤ) : S a front j - S a front (j+1) = a j := by
    unfold S
    rw [← sum_sub_distrib, sum_eq_single j]
    · simp [front]
    · intro m _ h
      have e : j - m ≤ 0 ↔ j + 1 - m ≤ 0 := by omega
      simp only [front, e, sub_self]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  have preserves (ha : ∀ m, 0 ≤ a m) (v : ℤ → ℝ) (hv : Antitone v) : Antitone (S a v) :=
    fun _ _ h => sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hv (sub_le_sub_right h m)) (ha m)
  refine ⟨diff, ⟨?_, ?_⟩, preserves⟩
  · intro h m
    rw [← diff]
    exact sub_nonneg.mpr (h (by omega))
  · intro h
    apply preserves h
    intro i j hij
    unfold front
    split_ifs <;> norm_num
    omega

def variance (a : ℤ →₀ ℝ) (r : ℝ) := ∑ m ∈ a.support, a m * ((m : ℝ) - r)^2

/-- Claim m7. The estimate works for any real mean. -/
theorem spread (a : ℤ →₀ ℝ) (r : ℝ) (ha : ∀ m, 0 ≤ a m)
    (mass : ∑ m ∈ a.support, a m = 1) (mean : ∑ m ∈ a.support, a m * (m : ℝ) = r) :
    r * (1-r) ≤ variance a r ∧
    (variance a r = r * (1-r) ↔ a.support ⊆ {0, 1}) := by
  let f (m : ℤ) := a m * ((m : ℝ) * (m - 1))
  have pos (m : ℤ) (_ : m ∈ a.support) : 0 ≤ f m := by
    apply mul_nonneg (ha m)
    rcases (show m ≤ 0 ∨ 1 ≤ m by omega) with h | h
    · have h' : (m : ℝ) ≤ 0 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos h' (by linarith)
    · have h' : 1 ≤ (m : ℝ) := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have e : variance a r - r * (1-r) = ∑ m ∈ a.support, f m := by
    have h : variance a r = ∑ m ∈ a.support,
        (f m + a m * (m : ℝ) * (1-2*r) + a m * r^2) := by
      apply sum_congr rfl
      intro m _
      unfold f
      ring
    rw [h, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, mass, mean]
    ring
  refine ⟨sub_nonneg.mp (e.symm ▸ sum_nonneg pos), ?_⟩
  rw [← sub_eq_zero, e, sum_eq_zero_iff_of_nonneg pos]
  constructor
  · intro h m hm
    have hz := (mul_eq_zero.mp (h m hm)).resolve_left (Finsupp.mem_support_iff.mp hm)
    simpa [sub_eq_zero] using hz
  · intro h m hm
    have ht := h hm
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [f]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Weights
