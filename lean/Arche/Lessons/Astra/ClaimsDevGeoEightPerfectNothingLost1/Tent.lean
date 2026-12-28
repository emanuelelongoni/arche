import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Tent

open scoped Real
noncomputable section

def f (x : ℝ) : ℝ := max 0 (1 - |x|)
def s (y : ℝ) : ℝ := if y = 0 then 1 else Real.sin (π*y) / (π*y)

private lemma zero_away {D : ℝ} (hD : 1 ≤ D) (k : ℤ) (hk : k ≠ 0) :
    f (k * D) = 0 := by
  have ha : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  unfold f
  rw [abs_mul, abs_of_pos (show 0 < D by linarith)]
  exact max_eq_left (sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le ha hD))

private lemma tent_sum {D : ℝ} (hD : 1 ≤ D) : HasSum (fun k : ℤ => f (k * D)) 1 := by
  simpa [f] using hasSum_single (f := fun k : ℤ => f (k * D)) 0 (zero_away hD)

/-- Compute the nonconstant half of the sum by the Fourier series of B₂
at zero and at 1/D. The raw quotient is zero at zero by Lean's division
convention, so the central term is restored separately below. -/
private def raw (y : ℝ) : ℝ := (Real.sin (π*y) / (π*y))^2

set_option maxHeartbeats 600000 in
private lemma half_sum {D : ℝ} (hD : 1 ≤ D) :
    HasSum (fun n : ℕ => raw (n / D)) ((D - 1) / 2) := by
  have pos : 0 < D := by linarith
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (show 1 / D ∈ Set.Icc (0 : ℝ) 1 from ⟨by positivity, (div_le_one pos).mpr hD⟩)
  simp only [Nat.mul_one, Nat.reduceAdd] at hc
  have hb := bernoulliFun_two (1 / D)
  unfold bernoulliFun at hb
  rw [hb] at hc
  have h := (hasSum_zeta_two.sub hc).mul_left (D^2 / (2 * π^2))
  convert h using 1
  · ext n
    unfold raw
    have trig : Real.cos (2 * (π * (n / D))) = 1 - 2 * Real.sin (π * (n / D))^2 := by
      rw [Real.cos_two_mul]
      linarith only [Real.sin_sq_add_cos_sq (π * (n / D))]
    rw [show 2 * π * (n : ℝ) * (1/D) = 2 * (π * (n / D)) by ring,
      trig]
    by_cases hn : n = 0
    · simp [hn]
    field_simp
    ring
  · norm_num [Nat.factorial]
    field_simp
    ring

private lemma sinc_sum {D : ℝ} (hD : 1 ≤ D) :
    HasSum (fun k : ℤ => s (k / D)^2) D := by
  have pos : 0 < D := by linarith
  have hnat : HasSum (fun n : ℕ => raw ((n : ℤ) / D)) ((D - 1) / 2) := by
    simpa using half_sum hD
  have hneg : HasSum (fun n : ℕ => raw ((-(n : ℤ) : ℤ) / D)) ((D - 1) / 2) := by
    have even (t : ℝ) : raw (-t) = raw t := by rw [raw, mul_neg, Real.sin_neg, neg_div_neg_eq, raw]
    simpa only [Int.cast_neg, neg_div, even] using hnat
  have all := HasSum.of_nat_of_neg (f := fun k : ℤ => raw (k / D)) hnat hneg
  have h := all.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ))
  convert h using 1
  · ext k
    by_cases hk : k = 0
    · simp [hk, raw, s]
    · have hne : (k : ℝ) / D ≠ 0 := div_ne_zero (by exact_mod_cast hk) pos.ne'
      simp [raw, s, hne, hk]
  · simp [raw]

private lemma tent_dense {D : ℝ} (pos : 0 < D) (small : D < 1) :
    1 < ∑' k : ℤ, f (k * D) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / D)
  have summ : Summable (fun k : ℤ => f (k * D)) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(m : ℤ)) m)
    intro k hk
    have le : (m : ℤ) ≤ |k| := by
      rw [Finset.mem_Icc] at hk
      have := le_abs_self k
      have := neg_le_abs k
      omega
    have le' : (m : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast le
    unfold f
    rw [abs_mul, abs_of_pos pos]
    exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ pos).mp (hm.le.trans le')))
  have h := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  rw [← h.tsum_eq]
  refine Summable.tsum_lt_tsum (i := (1 : ℤ)) ?_ ?_ h.summable summ
  · intro k
    by_cases hk : k = 0
    · simp [hk, f]
    · simp [hk, f]
  · simpa [f, abs_of_pos pos] using sub_pos.mpr small

/-- All four assertions of the spacing example, with convergence of both series. -/
theorem m1 :
    (∀ D : ℝ, 1 ≤ D →
      HasSum (fun k : ℤ => f (k * D)) 1 ∧
      HasSum (fun k : ℤ => s (k / D)^2) D ∧
      (∑' k : ℤ, f (k * D)) = 1 / D * ∑' k : ℤ, s (k / D)^2) ∧
    (∀ k : ℤ, k ≠ 0 → f k = 0 ∧ s k ^ 2 = 0) ∧
    (∀ D : ℝ, 0 < D → D < 1 → 1 < ∑' k : ℤ, f (k * D)) := by
  refine ⟨fun D hD => ⟨tent_sum hD, sinc_sum hD, ?_⟩, ?_, fun _ => tent_dense⟩
  · rw [(tent_sum hD).tsum_eq, (sinc_sum hD).tsum_eq, div_mul_cancel₀ _ (by linarith : D ≠ 0)]
  · intro k hk
    refine ⟨by simpa using zero_away (D := 1) le_rfl k hk, ?_⟩
    have ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp [s, ne, mul_comm π, Real.sin_int_mul_pi]

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Tent
