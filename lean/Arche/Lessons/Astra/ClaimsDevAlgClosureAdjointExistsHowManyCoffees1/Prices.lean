import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgClosureAdjointExistsHowManyCoffees1.Prices

theorem certificate (p e : ℤ) (hp : 1 ≤ p) (_he : 0 ≤ e) (y : ℕ) :
    let S := {x : ℕ | p * x + e ≤ (y : ℤ)}
    ((∃ x, IsGreatest S x) ↔ e ≤ (y : ℤ)) ∧
    (e ≤ (y : ℤ) → IsGreatest S (((y : ℤ) - e) / p).toNat) := by
  intro S
  have pos : 0 < p := by omega
  have bound (x : ℕ) : x ∈ S ↔ (x : ℤ) ≤ ((y : ℤ) - e) / p := by
    rw [Int.le_ediv_iff_mul_le pos, mul_comm, le_sub_iff_add_le]
    rfl
  have best (hy : e ≤ (y : ℤ)) : IsGreatest S (((y : ℤ) - e) / p).toNat := by
    have nn := Int.ediv_nonneg (sub_nonneg.mpr hy) pos.le
    constructor
    · rw [bound, Int.toNat_of_nonneg nn]
    · intro x hx
      rw [bound] at hx
      omega
  refine ⟨⟨?_, fun h => ⟨_,best h⟩⟩, best⟩
  rintro ⟨x,hx⟩
  exact le_trans (le_add_of_nonneg_left (mul_nonneg pos.le (Int.natCast_nonneg x))) hx.1

end Arche.Lessons.Astra.ClaimsDevAlgClosureAdjointExistsHowManyCoffees1.Prices
