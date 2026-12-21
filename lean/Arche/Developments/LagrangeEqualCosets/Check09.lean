import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientGroup

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Check09

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-09`.

In `ℤ` under addition take the tower `12ℤ ≤ 4ℤ ≤ ℤ`. We certify `[ℤ : 12ℤ] = 12`,
`[ℤ : 4ℤ] = 4` and `[4ℤ : 12ℤ] = 3` (Mathlib's `relIndex`, the index of `12ℤ ⊓ 4ℤ` in `4ℤ`,
also stated as the index of `(12ℤ).addSubgroupOf (4ℤ)`), and that the fibre over `4ℤ` of
`g + 12ℤ ↦ g + 4ℤ` consists of the three distinct classes of `0`, `4` and `8`.
-/

/-- Membership in `n ℤ` is divisibility by `n`. -/
theorem mem_iff (n g : ℤ) : g ∈ AddSubgroup.zmultiples n ↔ n ∣ g := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩

/-- `12ℤ ≤ 4ℤ`. -/
theorem le_12_4 : AddSubgroup.zmultiples (12 : ℤ) ≤ AddSubgroup.zmultiples (4 : ℤ) := by
  intro g hg
  rw [mem_iff] at hg ⊢
  omega

/-- `[ℤ : 12ℤ] = 12`. -/
theorem index_12 : (AddSubgroup.zmultiples (12 : ℤ)).index = 12 := by
  rw [Int.index_zmultiples]; rfl

/-- `[ℤ : 4ℤ] = 4`. -/
theorem index_4 : (AddSubgroup.zmultiples (4 : ℤ)).index = 4 := by
  rw [Int.index_zmultiples]; rfl

/-- `[4ℤ : 12ℤ] = 3`, by the tower law. -/
theorem relIndex_12_4 :
    (AddSubgroup.zmultiples (12 : ℤ)).relIndex (AddSubgroup.zmultiples (4 : ℤ)) = 3 := by
  have h := AddSubgroup.relIndex_mul_index le_12_4
  rw [index_12, index_4] at h
  omega

/-- The fibre remark. -/
theorem fibre (g : ℤ) :
    g ∈ AddSubgroup.zmultiples (4 : ℤ) ↔
      ((g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∨
       (g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∨
       (g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ))) := by
  simp only [QuotientAddGroup.eq, mem_iff]
  omega

/-- The classes of `0`, `4`, `8` in `ℤ ⧸ 12ℤ` are pairwise distinct. -/
theorem distinct :
    ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
    ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
    ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) := by
  simp only [Ne, QuotientAddGroup.eq, mem_iff]
  omega

/-- Check 09: all claims together. -/
theorem certificate :
    AddSubgroup.zmultiples (12 : ℤ) ≤ AddSubgroup.zmultiples (4 : ℤ) ∧
    (AddSubgroup.zmultiples (12 : ℤ)).index = 12 ∧
    (AddSubgroup.zmultiples (4 : ℤ)).index = 4 ∧
    (AddSubgroup.zmultiples (12 : ℤ)).relIndex (AddSubgroup.zmultiples (4 : ℤ)) = 3 ∧
    ((AddSubgroup.zmultiples (12 : ℤ)).addSubgroupOf (AddSubgroup.zmultiples (4 : ℤ))).index = 3 ∧
    (∀ g : ℤ, g ∈ AddSubgroup.zmultiples (4 : ℤ) ↔
      ((g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∨
       (g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∨
       (g : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) = ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)))) ∧
    (((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
     ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
     ((4 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ≠ ((8 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ))) :=
  ⟨le_12_4, index_12, index_4, relIndex_12_4, relIndex_12_4, fibre, distinct⟩

end Arche.Developments.LagrangeEqualCosets.Check09
