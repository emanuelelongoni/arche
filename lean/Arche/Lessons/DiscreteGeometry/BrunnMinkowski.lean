import Arche.Lessons.DiscreteGeometry.Prekopa

/-!
# Brunn–Minkowski from an inequality for functions

The certificate for `ana.lebesgue.brunn-minkowski.proof-by-functions`.
-/

namespace Arche.Lessons.DiscreteGeometry.BrunnMinkowski

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

variable {n : ℕ}

/-- **Step 1.** If `A'`, `B'` are compact of volume `1`, then `λ((1-t)A' + tB') ≥ 1`: use the
inequality of Prékopa and Leindler for the functions that are `1` on the three sets. -/
lemma step1 {A B : Set (Fin n → ℝ)} (cA : IsCompact A) (cB : IsCompact B) (vA : volume A = 1)
    (vB : volume B = 1) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    1 ≤ volume ((1 - t) • A + t • B) := by
  have mA := cA.measurableSet
  have mB := cB.measurableSet
  have mC : MeasurableSet ((1 - t) • A + t • B) := ((cA.smul _).add (cB.smul _)).measurableSet
  have int : ∀ {S : Set (Fin n → ℝ)}, MeasurableSet S →
      ∫⁻ x, ((S.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ≥0∞) = volume S := by
    intro S mS
    rw [← lintegral_indicator_one mS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have e := Prekopa.prekopa h0 h1 (f := A.indicator fun _ => 1) (g := B.indicator fun _ => 1)
    (h := ((1 - t) • A + t • B).indicator fun _ => 1) (measurable_const.indicator mA)
    (measurable_const.indicator mB) (measurable_const.indicator mC) fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have : (1 - t) • x + t • y ∈ (1 - t) • A + t • B :=
            add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)
          simp [hx, hy, this]
        · simp [hy, h0.ne']
      · have : 1 - t ≠ 0 := by linarith
        simp [hx, this]
  rw [int mA, int mB, int mC, vA, vB] at e
  simpa using e

/-- `λ(cS) = cⁿ λ(S)`. -/
lemma volume_smul {c : ℝ} (hc : 0 ≤ c) (S : Set (Fin n → ℝ)) :
    volume.real (c • S) = c ^ n * volume.real S := by
  simp [Measure.real, Measure.addHaar_smul, abs_of_nonneg hc, hc]

/-- A sum contains translates of both sets. -/
lemma translate {A B : Set (Fin n → ℝ)} (cA : IsCompact A) (cB : IsCompact B) (nA : A.Nonempty) :
    volume.real B ≤ volume.real (A + B) := by
  obtain ⟨a, ha⟩ := nA
  have h : (fun x => a + x) '' B ⊆ A + B := by rintro _ ⟨x, hx, rfl⟩; exact add_mem_add ha hx
  have e : volume ((fun x => a + x) '' B) = volume B := by simp [image_add_left]
  have := measureReal_mono (μ := volume) h (cA.add cB).measure_lt_top.ne
  rwa [Measure.real, e] at this

/-- `ana.lebesgue.brunn-minkowski.proof-by-functions`: for `n ≥ 1` and compact nonempty
`A, B ⊆ ℝⁿ` one has `λ(A+B)^(1/n) ≥ λ(A)^(1/n) + λ(B)^(1/n)`. -/
theorem brunnMinkowski (hn : 1 ≤ n) {A B : Set (Fin n → ℝ)} (cA : IsCompact A) (cB : IsCompact B)
    (nA : A.Nonempty) (nB : B.Nonempty) :
    volume.real A ^ (1 / (n : ℝ)) + volume.real B ^ (1 / (n : ℝ)) ≤
      volume.real (A + B) ^ (1 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hinv : (0 : ℝ) < 1 / n := by positivity
  set a := volume.real A ^ (1 / (n : ℝ)) with ha
  set b := volume.real B ^ (1 / (n : ℝ)) with hb
  have an : a ^ n = volume.real A := by
    rw [ha, one_div]; exact Real.rpow_inv_natCast_pow measureReal_nonneg hn0
  have bn : b ^ n = volume.real B := by
    rw [hb, one_div]; exact Real.rpow_inv_natCast_pow measureReal_nonneg hn0
  have a0 : 0 ≤ a := Real.rpow_nonneg measureReal_nonneg _
  have b0 : 0 ≤ b := Real.rpow_nonneg measureReal_nonneg _
  -- one of the volumes is `0`
  rcases a0.eq_or_lt with h | apos
  · rw [← h, zero_add]
    exact Real.rpow_le_rpow measureReal_nonneg (translate cA cB nA) hinv.le
  rcases b0.eq_or_lt with h | bpos
  · rw [← h, add_zero, add_comm A B]
    exact Real.rpow_le_rpow measureReal_nonneg (translate cB cA nB) hinv.le
  -- scale both sets to volume `1`
  have one : ∀ {S : Set (Fin n → ℝ)} {s : ℝ}, IsCompact S → 0 < s → s ^ n = volume.real S →
      volume (s⁻¹ • S) = 1 := by
    intro S s cS hs e
    have h := volume_smul (inv_nonneg.2 hs.le) S
    rw [← e, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow] at h
    rwa [Measure.real, ENNReal.toReal_eq_one_iff] at h
  have t0 : 0 < b / (a + b) := by positivity
  have t1 : b / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have s1 := step1 (cA.smul a⁻¹) (cB.smul b⁻¹) (one cA apos an) (one cB bpos bn) t0 t1
  have eS : (1 - b / (a + b)) • a⁻¹ • A + (b / (a + b)) • b⁻¹ • B = (a + b)⁻¹ • (A + B) := by
    have e1 : (1 - b / (a + b)) * a⁻¹ = (a + b)⁻¹ := by field_simp; ring
    have e2 : b / (a + b) * b⁻¹ = (a + b)⁻¹ := by field_simp
    rw [smul_smul, smul_smul, e1, e2, smul_add]
  rw [eS] at s1
  have fin : volume ((a + b)⁻¹ • (A + B)) ≠ ⊤ := ((cA.add cB).smul _).measure_lt_top.ne
  have s2 : 1 ≤ volume.real ((a + b)⁻¹ • (A + B)) := by
    simpa [Measure.real] using ENNReal.toReal_mono fin s1
  rw [volume_smul (by positivity), inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)] at s2
  calc a + b = ((a + b) ^ n) ^ (1 / (n : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn0]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) s2 hinv.le

end Arche.Lessons.DiscreteGeometry.BrunnMinkowski
