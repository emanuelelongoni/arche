import Arche.Lessons.GroupProofs.ExtensionsTransfer2.ChangeTransversal

/-! The cycle formula for the transfer: a transversal adapted to `g`, and independence of the
transversal. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.CycleTransversal

open Shared

variable {G : Type*} [Group G] {H : Subgroup G} {κ : Type*} {g : G} {x : κ → G}

/-- The transversal along the cycles: the elements `gᵏ xⱼ` with `0 ≤ k < nⱼ`. -/
def along (H : Subgroup G) (g : G) (x : κ → G) (p : Σ j, Fin (cycleLength H g (x j))) : G :=
  g ^ (p.2 : ℕ) * x p.1

theorem along_isTransversal [H.FiniteIndex] (hx : CycleReps H g x) :
    IsTransversal H (along H g x) := isTransversal_of_bijective (cycle_bijective hx)

/-- `xⱼ⁻¹ g^{nⱼ} xⱼ` lies in `H`, because `g^{nⱼ} xⱼ H = xⱼ H`. -/
theorem conj_mem [H.FiniteIndex] (g x : G) : x⁻¹ * g ^ cycleLength H g x * x ∈ H := by
  rw [mul_assoc]
  exact QuotientGroup.eq.1 (pow_cycleLength_smul (H := H) g x).symm

/-- Before the last place of a cycle the factor left behind is `e`. -/
theorem factor_inner [H.FiniteIndex] (hx : CycleReps H g x) (j : κ) (k : ℕ)
    (hk : k + 1 < cycleLength H g (x j)) :
    factor (along_isTransversal hx) g ⟨j, ⟨k, by omega⟩⟩ = 1 :=
  (eq_of_mul_eq (along_isTransversal hx) (j := ⟨j, ⟨k + 1, hk⟩⟩) (by
    simp [along, pow_succ', mul_assoc])).2

/-- At the last place the factor is `xⱼ⁻¹ g^{nⱼ} xⱼ`. -/
theorem factor_last [H.FiniteIndex] (hx : CycleReps H g x) (j : κ) (k : ℕ)
    (hk : k + 1 = cycleLength H g (x j)) :
    factor (along_isTransversal hx) g ⟨j, ⟨k, by omega⟩⟩ = ⟨_, conj_mem g (x j)⟩ :=
  (eq_of_mul_eq (along_isTransversal hx) (j := ⟨j, ⟨0, by omega⟩⟩) (by
    simp only [along, ← hk]
    rw [pow_succ']
    group)).2

/-- grp.extensions.transfer-cycle-formula.proof-choose-the-transversal-along-the-cycles. Let `H` have
finite index, `x₁, …, x_r` one element for each cycle of `g` on the left cosets, `nⱼ` the number of cosets
in the cycle of `xⱼ H`. The `nⱼ` add up to the index, `xⱼ⁻¹ g^{nⱼ} xⱼ` lies in `H`, and `V(g)`, computed
from any left transversal, is the product of the classes of these elements. -/
theorem cycle_formula_adapted [H.FiniteIndex] [Fintype κ] (hx : CycleReps H g x) :
    ∑ j, cycleLength H g (x j) = H.index ∧
    ∃ h : ∀ j, (x j)⁻¹ * g ^ cycleLength H g (x j) * x j ∈ H,
      ∀ (ι : Type*) [Fintype ι] (t : ι → G) (ht : IsTransversal H t),
        V ht g = ∏ j, Group.Abelianization.of (⟨_, h j⟩ : H) := by
  refine ⟨sum_cycleLength hx, fun j => conj_mem g (x j), fun ι _ t ht => ?_⟩
  rw [ChangeTransversal.independent (along_isTransversal hx) ht, V, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hp := cycleLength_pos (H := H) g (x j)
  rw [Fintype.prod_eq_single (⟨cycleLength H g (x j) - 1, by omega⟩ : Fin _),
    factor_last hx j _ (by omega)]
  rintro ⟨k, hk⟩ hne
  have : k ≠ cycleLength H g (x j) - 1 := fun h => hne (Fin.ext h)
  rw [factor_inner hx j k (by omega), map_one]

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.CycleTransversal
