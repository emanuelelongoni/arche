import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Order.Disjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.rank.factor.from-what-you-know`, stated in
the section "Where the field was needed".
-/

/-- The subgroup of the even numbers in the integers. -/
def evens : AddSubgroup ℤ where
  carrier := {n | Even n}
  add_mem' := Even.add
  zero_mem' := Even.zero
  neg_mem' := Even.neg

/-- The claim `m5`. A complement of `evens` is a subgroup `C` that has only 0 in common with it and
generates all integers together with it. -/
theorem certificate :
    (¬ ∃ R : ℤ →+ ℤ, ∀ x, R (2 * x) = x) ∧
    (∀ n : ℤ, n ∈ evens ↔ Even n) ∧
    ¬ ∃ C : AddSubgroup ℤ, IsCompl evens C := by
  refine ⟨?_, fun _ => Iff.rfl, ?_⟩
  · rintro ⟨R, h⟩
    have h1 : R (1 + 1) = 1 := h 1
    rw [map_add] at h1
    omega
  · rintro ⟨C, hC⟩
    -- twice a member of `C` is even and in `C`, so it is 0
    have h0 : ∀ c ∈ C, c = 0 := by
      intro c hc
      have h2 : c + c ∈ evens ⊓ C := ⟨⟨c, rfl⟩, C.add_mem hc hc⟩
      rw [hC.inf_eq_bot, AddSubgroup.mem_bot] at h2
      omega
    have hbot : C = ⊥ := (AddSubgroup.eq_bot_iff_forall C).2 h0
    have htop := hC.sup_eq_top
    rw [hbot, sup_bot_eq] at htop
    have h1 : (1 : ℤ) ∈ evens := htop ▸ AddSubgroup.mem_top 1
    obtain ⟨r, hr⟩ : Even (1 : ℤ) := h1
    omega

end Arche.Developments.FromWhatYouKnow.Claim5
