import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaSize.Check03

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-03`.

In Z/12 with H = {0,2,4,6,8,10} and K = {0,3,6,9}: H and K are subgroups (contain 0, closed
under addition and negation); the slabs h + K for h = 0, 2, 4, 6, 8, 10 are as the key says
(0 and 6 give {0,3,6,9}, 4 and 10 give {1,4,7,10}, 2 and 8 give {2,5,8,11}); the three option
sets are pairwise distinct and pairwise disjoint; and, from the surrounding prose, the set of
sums H + K is all of Z/12, H ∩ K = {0, 6}, and for h, h' in H we have h + K = h' + K if and
only if h' - h lies in H ∩ K.
-/

/-- The subgroup H = {0,2,4,6,8,10}. -/
def H : Finset (ZMod 12) := {0, 2, 4, 6, 8, 10}

/-- The subgroup K = {0,3,6,9}. -/
def K : Finset (ZMod 12) := {0, 3, 6, 9}

/-- The translate h + K. -/
def slab (h : ZMod 12) : Finset (ZMod 12) := K.image (fun k => h + k)

/-- The option sets. -/
def optA : Finset (ZMod 12) := {0, 3, 6, 9}
def optB : Finset (ZMod 12) := {1, 4, 7, 10}
def optC : Finset (ZMod 12) := {2, 5, 8, 11}

theorem subgroups :
    (0 ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H ∧ -a ∈ H) ∧
    (0 ∈ K ∧ ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K ∧ -a ∈ K) := by
  unfold H K
  decide

theorem slabs :
    slab 0 = {0, 3, 6, 9} ∧ slab 2 = optC ∧ slab 4 = optB ∧ slab 6 = optA ∧
    slab 8 = optC ∧ slab 10 = optB := by
  unfold slab K optA optB optC
  decide

theorem options_distinct :
    optA ≠ optB ∧ optA ≠ optC ∧ optB ≠ optC ∧
    Disjoint optA optB ∧ Disjoint optA optC ∧ Disjoint optB optC := by
  unfold optA optB optC
  decide

theorem sums_and_intersection :
    (H ×ˢ K).image (fun p => p.1 + p.2) = Finset.univ ∧
    H ∩ K = {0, 6} ∧
    ∀ h ∈ H, ∀ h' ∈ H, slab h = slab h' ↔ h' - h ∈ H ∩ K := by
  unfold H K slab
  decide

/-- The whole check. -/
theorem certificate :
    ((0 ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H ∧ -a ∈ H) ∧
      (0 ∈ K ∧ ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K ∧ -a ∈ K)) ∧
    (slab 0 = {0, 3, 6, 9} ∧ slab 2 = optC ∧ slab 4 = optB ∧ slab 6 = optA ∧
      slab 8 = optC ∧ slab 10 = optB) ∧
    (optA ≠ optB ∧ optA ≠ optC ∧ optB ≠ optC ∧
      Disjoint optA optB ∧ Disjoint optA optC ∧ Disjoint optB optC) ∧
    ((H ×ˢ K).image (fun p => p.1 + p.2) = Finset.univ ∧
      H ∩ K = {0, 6} ∧
      ∀ h ∈ H, ∀ h' ∈ H, slab h = slab h' ↔ h' - h ∈ H ∩ K) :=
  ⟨subgroups, slabs, options_distinct, sums_and_intersection⟩

end Arche.Developments.ProductFormulaSize.Check03
