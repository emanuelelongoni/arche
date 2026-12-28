import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Corners
open Complex Polynomial Finset

def cubic (a b c d z : ℂ) := a + b*z + c*z^2 + d*z^3

theorem four_values (a b c d : ℂ)
    (h₁ : cubic a b c d 1 = 2) (h₂ : cubic a b c d I = 4)
    (h₃ : cubic a b c d (-1) = 6) (h₄ : cubic a b c d (-I) = 8) :
    a = 5 ∧ c = -1 := by
  unfold cubic at *
  rw [I_sq] at h₂
  rw [neg_sq, I_sq] at h₄
  constructor
  · linear_combination (h₁ + h₂ + h₃ + h₄) / 4
  · linear_combination (h₁ - h₂ + h₃ - h₄) / 4


def avg (n : ℕ) := (∑ z ∈ nthRootsFinset n (1:ℂ), (z^4 - z + 2)) / (n:ℂ)

lemma avg_eq {n : ℕ} (hn : 1 < n) :
    avg n = if n ∣ 4 then 3 else 2 := by
  let w := exp (2 * Real.pi * I / n)
  have hn' : 0 < n := by omega
  have hw : IsPrimitiveRoot w n := isPrimitiveRoot_exp _ hn'.ne'
  have hi : Set.InjOn (fun i : ℕ => w^i) ↑(range n) :=
    fun _ ha _ hb => hw.pow_inj (mem_range.mp ha) (mem_range.mp hb)
  have e : nthRootsFinset n (1:ℂ) = (range n).image (fun i => w^i) := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      rw [mem_nthRootsFinset hn', ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    · rw [hw.card_nthRootsFinset, card_image_of_injOn hi, card_range]
  rw [avg,e,sum_image hi,sum_add_distrib,sum_sub_distrib, hw.geom_sum_eq_zero hn, sub_zero,
    sum_const,card_range,nsmul_eq_mul]
  simp_rw [← pow_mul, mul_comm _ 4, pow_mul]
  split
  next hd =>
    rw [(hw.pow_eq_one_iff_dvd 4).mpr hd]
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  next hd =>
    have ne := mt (hw.pow_eq_one_iff_dvd 4).mp hd
    rw [geom_sum_eq ne, ← pow_mul, mul_comm 4, pow_mul,hw.pow_eq_one,one_pow,sub_self,zero_div,zero_add]
    field_simp

theorem too_few_points : avg 4 = 3 ∧ avg 5 = 2 := by
  rw [avg_eq (by decide : 1 < 4), avg_eq (by decide : 1 < 5)]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Corners
