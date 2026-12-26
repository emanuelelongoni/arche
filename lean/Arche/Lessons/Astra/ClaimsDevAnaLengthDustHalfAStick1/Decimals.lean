import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Decimals

/-- We allow either expansion of a decimal endpoint, including recurring nines. -/
def withoutSeven : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ d : ℕ → Fin 10, (∀ i, d i ≠ 7) ∧ Real.ofDigits d = x}

/-- Each allowed prefix of length n gives one closed interval of length 10⁻ⁿ. -/
theorem prefix_bound (n : ℕ) :
    volume withoutSeven ≤ ENNReal.ofReal ((9 / 10 : ℝ) ^ n) := by
  let D := {i : Fin 10 // i ≠ 7}
  let left (p : Fin n → D) : ℝ :=
    ∑ i : Fin n, ((p i).val.val : ℝ) * ((10 : ℝ) ^ (i.val + 1))⁻¹
  let box (p : Fin n → D) := Set.Icc (left p) (left p + ((10 : ℝ) ^ n)⁻¹)
  have cover : withoutSeven ⊆ ⋃ p, box p := by
    rintro x ⟨_, d, hd, rfl⟩
    refine Set.mem_iUnion.mpr ⟨fun i => ⟨d i, hd i⟩, ?_⟩
    have h : left (fun i => ⟨d i, hd i⟩) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [left, Real.ofDigitsTerm]
    unfold box
    rw [h, Real.ofDigits_eq_sum_add_ofDigits d n]
    norm_num only [Nat.cast_ofNat]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.ofDigits_nonneg _)),
      add_le_add_right (mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)) _⟩
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le volume box).trans ?_)
  have card : Fintype.card D = 9 := by decide
  simp only [box, Real.volume_Icc, add_sub_cancel_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card, nsmul_eq_mul]
  rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

theorem certificate : volume withoutSeven = 0 := by
  have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num))
  rw [ENNReal.ofReal_zero] at ht
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall prefix_bound)) bot_le

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick1.Decimals
