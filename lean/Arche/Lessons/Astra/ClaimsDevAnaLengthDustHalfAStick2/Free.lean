import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Free

open Set Filter Topology MeasureTheory

/-- Membership asks for one expansion, with no restriction on tails of nines. -/
def withoutSeven : Set ℝ :=
  {x | ∃ d : ℕ → Fin 10, (∀ i, d i ≠ 7) ∧ Real.ofDigits d = x}

private abbrev Allowed := {d : Fin 10 // d ≠ 7}

private noncomputable def truncation {n : ℕ} (a : Fin n → Allowed) : ℝ :=
  ∑ i ∈ Finset.range n, Real.ofDigitsTerm
    (fun j => if h : j < n then (a ⟨j,h⟩).val else (0 : Fin 10)) i

private lemma cover (n : ℕ) :
    volume withoutSeven ≤ ENNReal.ofReal ((9 / 10 : ℝ) ^ n) := by
  let box (a : Fin n → Allowed) := Icc (truncation a) (truncation a + (10 ^ n : ℝ)⁻¹)
  have incl : withoutSeven ⊆ ⋃ a, box a := by
    rintro _ ⟨d, hd, rfl⟩
    let a : Fin n → Allowed := fun j => ⟨d j, hd j⟩
    have e : truncation a = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Real.ofDigitsTerm, Finset.mem_range.mp hi, a]
    refine mem_iUnion.mpr ⟨a, ?_⟩
    unfold box
    rw [e, Real.ofDigits_eq_sum_add_ofDigits d n]
    norm_num only [Nat.cast_ofNat]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.ofDigits_nonneg _)),
      add_le_add_right (mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)) _⟩
  have cost (a : Fin n → Allowed) :
      volume (box a) = ENNReal.ofReal ((10 ^ n : ℝ)⁻¹) := by
    simp [box, Real.volume_Icc]
  refine (measure_mono incl).trans ((measure_iUnion_fintype_le volume box).trans ?_)
  have card : Fintype.card Allowed = 9 := by decide
  simp_rw [cost]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card,
    nsmul_eq_mul, div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  simp

theorem free_sets :
    (∀ s : Set ℝ, s.ncard = 1000000 → volume s = 0) ∧
    volume (range ((↑) : ℚ → ℝ)) = 0 ∧
    volume (Icc (0 : ℝ) (1 / 1000000)) = ENNReal.ofReal (1 / 1000000) ∧
    volume (Icc (0 : ℝ) (1 / 1000000)) ≠ 0 ∧
    volume withoutSeven = 0 ∧
    volume (Icc (0 : ℝ) 1 \ range ((↑) : ℚ → ℝ)) = 1 := by
  have rat : volume (range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero _
  have small : volume (Icc (0 : ℝ) (1 / 1000000)) = ENNReal.ofReal (1 / 1000000) := by
    rw [Real.volume_Icc, sub_zero]
  refine ⟨?_, rat, small, ?_, ?_, ?_⟩
  · intro s hs
    have fin : s.Finite := by
      by_contra inf
      have h := Set.Infinite.ncard (show s.Infinite from inf)
      omega
    exact fin.countable.measure_zero _
  · rw [small]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
    have h := ge_of_tendsto (ENNReal.tendsto_ofReal t) (Eventually.of_forall cover)
    rw [ENNReal.ofReal_zero] at h
    exact le_antisymm h bot_le
  · rw [measure_sdiff_null rat, Real.volume_Icc]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Free
