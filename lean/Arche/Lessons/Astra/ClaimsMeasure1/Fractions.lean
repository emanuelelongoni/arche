import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsMeasure1.Fractions
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

def window (q m : ℕ) := Ioo ((m:ℝ)/q - 1/(q:ℝ)^3) ((m:ℝ)/q + 1/(q:ℝ)^3)
def cover (q : ℕ) := ⋃ m ∈ Finset.range (q+1), window q m

lemma cost (q : ℕ) : volume (cover q) ≤ ENNReal.ofReal (4 / (q:ℝ)^2) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have eq (m : ℕ) : volume (window q m) = ENNReal.ofReal (2/(q:ℝ)^3) := by
    rw [window,Real.volume_Ioo]; congr 1; ring
  simp only [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases z : q = 0
  · simp [z]
  have h : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  push_cast
  field_simp
  linarith

def close (x : ℝ) := {a : ℤ × ℕ | 0 < a.2 ∧ |x - (a.1 : ℝ)/a.2| < 1/(a.2:ℝ)^3}

lemma bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {m : ℤ} {q : ℕ} (h : (m,q) ∈ close x) :
    0 ≤ m ∧ m ≤ q ∧ x ∈ cover q := by
  obtain ⟨hq,h⟩ : 0 < q ∧ |x - (m:ℝ)/q| < 1/(q:ℝ)^3 := h
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  have le : (1:ℝ) ≤ q := by exact_mod_cast hq
  have b : 1/(q:ℝ)^3 ≤ 1/q := by
    exact one_div_le_one_div_of_le pos (by nlinarith [pow_le_pow_right₀ le (by decide : 1 ≤ 3)])
  obtain ⟨l,r⟩ := abs_lt.mp (h.trans_le b)
  have low : (-1:ℤ) < m := by
    have := (div_lt_div_iff_of_pos_right pos).mp (show (-1:ℝ)/q < m/q by
      rw [neg_div]; linarith [hx.1])
    exact_mod_cast this
  have up : m < (q:ℤ)+1 := by
    have := (div_lt_div_iff_of_pos_right pos).mp (show (m:ℝ)/q < (q+1:ℝ)/q by
      rw [add_div,div_self pos.ne']; linarith [hx.2])
    exact_mod_cast this
  refine ⟨by omega,by omega,mem_iUnion₂.mpr ⟨m.toNat,Finset.mem_range.mpr (by omega),?_⟩⟩
  rw [window,mem_Ioo,show (m.toNat : ℝ) = m by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)]
  constructor <;> linarith [abs_lt.mp h]

theorem certificate : volume {x ∈ Icc (0:ℝ) 1 | (close x).Infinite} = 0 := by
  have sm : Summable (fun q : ℕ => 4 / (q:ℝ)^2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
  have z : volume {x : ℝ | ∃ᶠ q in atTop, x ∈ cover q} = 0 :=
    measure_setOfPred_frequently_eq_zero
      (ne_top_of_le_ne_top sm.tsum_ofReal_ne_top (tsum_le_tsum cost))
  apply measure_mono_null _ z
  rintro x ⟨hx,inf⟩
  apply frequently_atTop.mpr
  intro n
  by_contra! h
  apply inf
  apply ((finite_Icc (0:ℤ) n).prod (finite_Iic n)).subset
  rintro ⟨m,q⟩ hm
  obtain ⟨l,r,c⟩ := bounds hx hm
  have := not_le.mp (fun hn => h q hn c)
  exact ⟨⟨l,by omega⟩,mem_Iic.mpr this.le⟩

end
end Arche.Lessons.Astra.ClaimsMeasure1.Fractions
