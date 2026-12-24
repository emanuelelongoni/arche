import Mathlib

namespace Arche.Lessons.CodesAndInformation.Divergence
open Finset Real
noncomputable section
variable {ι : Type*}

-- Zero-mass summands vanish by multiplication.
def D (s : Finset ι) (p q : ι → ℝ) :=
  ∑ i ∈ s, p i * log (p i / q i)

/-- prob.codes.divergence.proof (a). The tangent inequality, including rigidity. -/
theorem divergence (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∀ i ∈ s, 0 < p i → 0 < q i)
    (P : ∑ i ∈ s, p i = 1) (Q : ∑ i ∈ s, q i ≤ 1) :
    0 ≤ D s p q ∧ (D s p q = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have tangent (i) (hi : i ∈ s) :
      p i - q i ≤ p i * log (p i / q i) ∧
      (p i ≠ q i → p i - q i < p i * log (p i / q i)) := by
    rcases (hp i hi).eq_or_lt with h|h
    · rw [← h]
      simp only [zero_sub, zero_mul]
      exact ⟨neg_nonpos.mpr (hq i hi), fun ne => neg_neg_of_pos ((hq i hi).lt_of_ne ne)⟩
    have t := div_pos (hs i hi h) h
    rw [← neg_neg (log (p i / q i)), ← log_inv, inv_div] -- inversion
    have e : p i * (q i / p i - 1) = q i - p i := by field_simp
    constructor
    · linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos t) h.le]
    · intro ne
      have u := log_lt_sub_one_of_pos t (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm ne))
      linarith [mul_lt_mul_of_pos_left u h]
  have low : 0 ≤ ∑ i ∈ s, (p i - q i) := by rw [sum_sub_distrib, P]; linarith
  refine ⟨low.trans (sum_le_sum fun i hi => (tangent i hi).1), ?_, ?_⟩
  · intro eq i hi
    by_contra ne
    exact (low.trans_lt (sum_lt_sum (fun j hj => (tangent j hj).1)
      ⟨i, hi, (tangent i hi).2 ne⟩)).ne eq.symm
  · intro eq
    apply sum_eq_zero
    intro i hi
    rw [eq i hi]
    by_cases h : q i = 0 <;> simp [h]

/-- prob.codes.divergence.proof (b). Normalize both lists and clear the total. -/
theorem logSum (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (P : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, p i) * log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) ≤ D s p q := by
  have Q := sum_pos hq (show s.Nonempty from by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at P)
  let a := ∑ i ∈ s, p i
  let b := ∑ i ∈ s, q i
  have ha : 0 < a := P
  have hb : 0 < b := Q
  have d := (divergence s (fun i => p i / a) (fun i => q i / b)
    (fun i hi => div_nonneg (hp i hi) ha.le)
    (fun i hi => (div_pos (hq i hi) hb).le)
    (fun i hi _ => div_pos (hq i hi) hb)
    (by rw [← sum_div, div_self P.ne'])
    (by rw [← sum_div, div_self Q.ne'])).1
  have e : a * D s (fun i => p i / a) (fun i => q i / b) =
      D s p q - a * log (a / b) := by
    unfold D
    rw [mul_sum, show a * log (a / b) = ∑ i ∈ s, p i * log (a / b) from
      sum_mul s p _, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : p i = 0
    · simp [h]
    have k := (hq i hi).ne'
    rw [log_div (div_ne_zero h ha.ne') (div_ne_zero k hb.ne'),
      log_div h ha.ne', log_div k hb.ne', log_div h k, log_div ha.ne' hb.ne']
    field_simp
    ring
  exact sub_nonneg.mp (e ▸ mul_nonneg ha.le d : 0 ≤ D s p q - a * log (a / b))
end
end Arche.Lessons.CodesAndInformation.Divergence
