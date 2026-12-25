import Mathlib
import Arche.Lessons.Permutations.OrderAndCycleType
import Arche.Lessons.CertFour.PermCycles.Decomposition

namespace Arche.Lessons.CertFour.PermCycles.Orders

open Equiv Equiv.Perm
open Arche.Lessons.Permutations.OrderAndCycleType
open Decomposition (evaluate some_factor_moves)

variable {X : Type*}

/-- `σ` is the product of the disjoint cycles `cs`. An entry of `cs` carries its length `k ≥ 1`, its
`k` distinct entries indexed modulo `k`, and the permutation that advances them and fixes the other
points; a fixed point may be listed as a cycle of length `1` or left out. -/
def ProductOfDisjointCycles (σ : Perm X) (cs : List (OrderCycleTypeSpelledCycle X)) : Prop :=
  (cs.map OrderCycleTypeSpelledCycle.perm).Pairwise Equiv.Perm.Disjoint ∧
    σ = (cs.map OrderCycleTypeSpelledCycle.perm).prod

/-- The claim: which powers are trivial, and the order. The empty lcm is `1`. -/
def Claim (σ : Perm X) (cs : List (OrderCycleTypeSpelledCycle X)) : Prop :=
  (∀ m : ℤ, σ ^ m = 1 ↔ ∀ c ∈ cs, (c.length : ℤ) ∣ m) ∧
    orderOf σ = ((cs.map OrderCycleTypeSpelledCycle.length : List ℕ) : Multiset ℕ).lcm

/-- The least positive common multiple is the lcm. -/
private theorem order_of_multiples {σ : Perm X} {cs : List (OrderCycleTypeSpelledCycle X)}
    (h : ∀ m : ℤ, σ ^ m = 1 ↔ ∀ c ∈ cs, (c.length : ℤ) ∣ m) : Claim σ cs := by
  refine ⟨h, ?_⟩
  have nat (m : ℕ) : σ ^ m = 1 ↔
      ((cs.map OrderCycleTypeSpelledCycle.length : List ℕ) : Multiset ℕ).lcm ∣ m := by
    rw [← zpow_natCast, h, Multiset.lcm_dvd]
    simp [Int.natCast_dvd_natCast]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((nat _).mpr dvd_rfl))
    ((nat _).mp (pow_orderOf_eq_one σ))

/-- Source: grp.permutations.order-from-cycle-type.proof-power-the-cycles-separately. -/
theorem powerTheCyclesSeparately (σ : Perm X) (cs : List (OrderCycleTypeSpelledCycle X))
    (hσ : ProductOfDisjointCycles σ cs) : Claim σ cs := by
  apply order_of_multiples
  intro m
  have separate : σ ^ m = 1 ↔ ∀ c ∈ cs, c.perm ^ m = 1 := by
    rw [hσ.2, orderCycleTypePoweredProductOneIffFactors _ hσ.1]
    simp
  rw [separate]
  exact forall₂_congr fun c _ => orderCycleTypeZPowerOneIff c.perm c.entry c.step c.outside m

/-- Source: grp.permutations.order-from-cycle-type.proof-which-powers-fix-a-point. -/
theorem whichPowersFixAPoint (σ : Perm X) (cs : List (OrderCycleTypeSpelledCycle X))
    (hσ : ProductOfDisjointCycles σ cs) : Claim σ cs := by
  obtain ⟨dj, rfl⟩ := hσ
  set σ := (cs.map OrderCycleTypeSpelledCycle.perm).prod with hσ
  -- on the entries of one of its cycles of length at least two, `σ` advances by one place
  have agrees (c : OrderCycleTypeSpelledCycle X) (hc : c ∈ cs) (long : c.length ≠ 1)
      (i : ZMod c.length) : σ (c.entry i) = c.entry (i + 1) := by
    have : Fact (1 < c.length) := ⟨by have := c.positive; omega⟩
    have moved : c.perm (c.entry i) ≠ c.entry i := by
      rw [c.step, c.entry.injective.ne_iff]
      simp
    rw [hσ, evaluate dj (List.mem_map_of_mem hc) moved, c.step]
  apply order_of_multiples
  intro m
  constructor
  · intro h c hc
    by_cases long : c.length = 1
    · simp [long]
    · apply (orderCycleTypePointReturnByOriginalPermutation σ c (agrees c hc long) 0 m).mp
      rw [h]
      rfl
  · intro h
    ext y
    by_cases hy : σ y = y
    · -- a fixed point is a cycle of length one
      exact Perm.zpow_apply_eq_self_of_apply_eq_self hy m
    · obtain ⟨d, hd, moved⟩ := some_factor_moves hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have inside : y ∈ Set.range c.entry := by
        by_contra out
        exact moved (c.outside y out)
      obtain ⟨i, rfl⟩ := inside
      have long : c.length ≠ 1 := by
        intro one
        apply moved
        rw [c.step, c.entry.injective.eq_iff]
        have : Subsingleton (ZMod c.length) := by rw [one]; exact inferInstanceAs (Subsingleton (Fin 1))
        exact Subsingleton.elim _ _
      exact (orderCycleTypePointReturnByOriginalPermutation σ c (agrees c hc long) i m).mpr (h c hc)

end Arche.Lessons.CertFour.PermCycles.Orders
