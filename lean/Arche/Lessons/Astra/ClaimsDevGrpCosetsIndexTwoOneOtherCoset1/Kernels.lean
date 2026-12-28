import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Kernels

private abbrev C₂ := Multiplicative (ZMod 2)
private def other : C₂ := Multiplicative.ofAdd 1

variable {G : Type*} [Group G]

private theorem index (f : G →* C₂) (hf : f ≠ 1) : f.ker.index = 2 := by
  have ex : ∃ a : G, f a ≠ 1 := by
    by_contra! h
    exact hf (MonoidHom.ext h)
  obtain ⟨a, ha⟩ := ex
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨a, ha, fun b => ?_⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul]
  exact (by decide : ∀ x y : C₂, y ≠ 1 → x * y = 1 ∨ x = 1) _ _ ha

open scoped Classical in
private noncomputable def parity (H : Subgroup G) (h : H.index = 2) : G →* C₂ where
  toFun x := if x ∈ H then 1 else other
  map_one' := by simp
  map_mul' x y := by
    rw [Subgroup.mul_mem_iff_of_index_two h]
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
      simp [hx, hy, show other * other = 1 by decide]

private theorem parity_iff (H : Subgroup G) (h : H.index = 2) (x : G) :
    parity H h x = 1 ↔ x ∈ H := by
  classical
  by_cases hx : x ∈ H <;> simp [parity, hx, show other ≠ 1 by decide]

/-- The nonidentity character on each quotient of order two is unique. -/
noncomputable def kernels (G : Type*) [Group G] :
    {f : G →* Multiplicative (ZMod 2) // f ≠ 1} ≃ {H : Subgroup G // H.index = 2} where
  toFun f := ⟨f.val.ker, index f.val f.property⟩
  invFun H := ⟨parity H.val H.property, by
    obtain ⟨x, hx, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp H.property
    intro he
    exact hx ((parity_iff _ _ x).mp (by rw [he]; rfl))⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact (by decide : ∀ u v : C₂, (u = 1 ↔ v = 1) → u = v) _ _
      (parity_iff f.val.ker (index f.val f.property) x)
  right_inv H := by
    apply Subtype.ext
    ext x
    exact parity_iff H.val H.property x

@[simp] theorem kernels_apply (f : {f : G →* Multiplicative (ZMod 2) // f ≠ 1}) :
    (kernels G f).val = f.val.ker := rfl

end Arche.Lessons.Astra.ClaimsDevGrpCosetsIndexTwoOneOtherCoset1.Kernels
