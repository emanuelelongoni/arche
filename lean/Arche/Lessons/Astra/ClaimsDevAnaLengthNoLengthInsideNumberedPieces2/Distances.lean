import Mathlib

open MeasureTheory Measure Set
open scoped Pointwise

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Distances

noncomputable def seq (n : ℕ) := √2 / (n + 1 : ℝ)
noncomputable def orbit (m : ℕ) := Int.fract (m * √2)

def Hits (A : Set ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ A, ∃ y ∈ A, dist x y = 1 / (n : ℝ)

lemma positive {A : Set ℝ} (h : MeasurableSet A) (p : 0 < volume A) : Hits A := by
  obtain ⟨ε, hε, incl⟩ := Metric.mem_nhds_iff.mp
    (sub_mem_nhds_zero_of_addHaar_pos volume A h p)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have pos : 0 < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨x, hx, y, hy, eq⟩ := Set.mem_sub.mp (incl (show 1 / (n + 1 : ℝ) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos pos]; exact hn))
  exact ⟨n + 1, by omega, x, hx, y, hy, by rw [Real.dist_eq, eq, abs_of_pos pos, Nat.cast_add, Nat.cast_one]⟩

lemma misses (f : ℕ → ℝ) (hf : ∀ i j, i ≠ j → Irrational (f i - f j)) :
    ¬ Hits (range f) := by
  rintro ⟨n, hn, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, eq⟩
  have pos : 0 < 1 / (n : ℝ) := by positivity
  have ne : i ≠ j := by rintro rfl; rw [dist_self] at eq; exact pos.ne eq
  rw [Real.dist_eq] at eq
  rcases le_total (f j) (f i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at eq
    exact (hf i j ne).ne_rat (1 / n) (by push_cast; exact eq)
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at eq
    exact (hf j i ne.symm).ne_rat (1 / n) (by push_cast; exact eq)

lemma visit {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ x ∈ range orbit, x ∈ Ioo a b := by
  have dense : DenseRange (fun k : ℕ => k • ((√2 : ℝ) : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two))
  have op : IsOpen ((fun y : ℝ => (y : AddCircle (1 : ℝ))) '' Ioo a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨k, y, hy, e⟩ := dense.exists_mem_open op ((nonempty_Ioo.mpr hab).image _)
  have e' : ((y - k * √2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    refine e.trans ?_
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp e'
  rw [zsmul_eq_mul, mul_one] at hz
  refine ⟨orbit k, mem_range_self _, ?_⟩
  rw [orbit, show (k : ℝ) * √2 = y - (z : ℝ) by linarith, Int.fract_sub_intCast,
    Int.fract_eq_self.mpr ⟨ha.trans hy.1.le, hy.2.trans_le hb⟩]
  exact hy

lemma seq_irr (i j : ℕ) (h : i ≠ j) : Irrational (seq i - seq j) := by
  have hn : (i + 1 : ℚ)⁻¹ - (j + 1 : ℚ)⁻¹ ≠ 0 := by
    simp [sub_ne_zero, h]
  convert irrational_sqrt_two.mul_ratCast hn using 1
  unfold seq
  push_cast
  ring

lemma orbit_irr (i j : ℕ) (h : i ≠ j) : Irrational (orbit i - orbit j) := by
  have hn : (i : ℤ) - j ≠ 0 := by simp [sub_ne_zero, h]
  convert (irrational_sqrt_two.intCast_mul hn).sub_intCast (⌊(i : ℝ) * √2⌋ - ⌊(j : ℝ) * √2⌋) using 1
  unfold orbit Int.fract
  push_cast
  ring

theorem certificate :
    (∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc 0 1 → volume A = 1 / 1000 → Hits A) ∧
    (MeasurableSet (range seq) ∧ (range seq ∩ Icc 0 2).Infinite ∧ ¬ Hits (range seq)) ∧
    (MeasurableSet (range orbit) ∧ range orbit ⊆ Ico 0 1 ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ range orbit, x ∈ Ioo a b) ∧
      ¬ Hits (range orbit)) ∧
    (∀ A : Set ℝ, MeasurableSet A → volume Aᶜ = 0 → volume A = ⊤ ∧ Hits A) := by
  refine ⟨fun A h _ hv => positive h (by rw [hv]; norm_num),
    ⟨(countable_range _).measurableSet, ?_, misses seq seq_irr⟩,
    ⟨(countable_range _).measurableSet, ?_, fun _ _ => visit, misses orbit orbit_irr⟩, ?_⟩
  · have inj : Function.Injective seq := by
      intro i j e
      by_contra ne
      exact (seq_irr i j ne).ne_zero (sub_eq_zero.mpr e)
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨i, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    unfold seq
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) i]
  · rintro _ ⟨i, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · intro A h hv
    have eq : volume A = ⊤ := (measure_eq_measure_of_null_sdiff (subset_univ A)
      (by rw [Set.compl_eq_univ_sdiff] at hv; exact hv)).trans Real.volume_univ
    exact ⟨eq, positive h (by rw [eq]; exact ENNReal.zero_lt_top)⟩

end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Distances
