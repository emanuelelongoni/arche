import Arche.Lessons.Category.GroupEpis

set_option autoImplicit false

namespace Arche.Developments.WhatDecides.Claim5

open Arche.Lessons.Category.GroupEpis

/-!
Certificate for the claim `m5` of `dev.cat.cancel.iso-criteria.what-decides`, the margin note on groups.

`Points K` is the set `X` of the left cosets `some (xK)` of `K` with one more point `none`. The
homomorphisms `l` and `m` are `first K` and `second K`, and `exchange K` is `t`; they are built in the
certificate of `cat.group.epis`. A homomorphism to `Equiv.Perm X` is a homomorphism to the permutations.
-/

/-- The claim `m5`. -/
theorem certificate (H : Type*) [Group H] (K : Subgroup H) :
    -- `l(y)` sends `xK` to `yxK` and fixes the extra point
    (∀ y x : H, first K y (some (x : H ⧸ K)) = some ((y * x : H) : H ⧸ K)) ∧
    (∀ y : H, first K y none = none) ∧
    -- `t` exchanges the extra point and the coset `K`, and fixes all other cosets
    (exchange K none = some ((1 : H) : H ⧸ K) ∧ exchange K (some ((1 : H) : H ⧸ K)) = none ∧
      ∀ x : H, x ∉ K → exchange K (some (x : H ⧸ K)) = some (x : H ⧸ K)) ∧
    -- `m(y) = t l(y) t⁻¹`
    (∀ y : H, second K y = exchange K * first K y * (exchange K)⁻¹) ∧
    -- both are homomorphisms
    (∀ y z : H, first K (y * z) = first K y * first K z ∧ second K (y * z) = second K y * second K z) ∧
    -- they agree exactly on `K`
    ∀ y : H, first K y = second K y ↔ y ∈ K := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ⟨exchange_point K, exchange_coset K, fun x hx => ?_⟩,
    fun _ => rfl, fun y z => ⟨map_mul _ _ _, map_mul _ _ _⟩, fun y => ⟨fun h => ?_, agree K y⟩⟩
  · refine exchange_other K (fun h => hx ?_) (by simp)
    have := QuotientGroup.eq.1 (Option.some.inj h)
    rw [mul_one] at this
    exact inv_mem_iff.1 this
  · by_contra hy
    obtain ⟨a, b⟩ := differ K y hy
    exact a (h ▸ b)

end Arche.Developments.WhatDecides.Claim5
