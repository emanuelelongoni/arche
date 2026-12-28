import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.OddOrder
open Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders
universe u

def First : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

def Second : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (¬ ∀ a b : G, a*b = b*a) → Even (Nat.card G)

def Third : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (¬ ∀ a b : G, a*b = b*a) → ∃ g : G, orderOf g = 2

theorem certificate : (First.{u} ↔ Second.{u}) ∧ (Second.{u} ↔ Third.{u}) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h G _ _ _ bad
    exact Nat.not_odd_iff_even.mp fun odd =>
      bad (IsSimpleGroup.comm_iff_isSolvable.mpr (h G odd))
  · intro h G _ _ odd
    have pos : ∀ m ∈ {n : ℕ | Odd n}, 0 < m := by
      rintro m ⟨k,hk⟩
      omega
    refine (reduction.{u} _ pos (fun _ hn _ hd => Odd.of_dvd_nat hn hd)).mpr ?_ G odd
    intro H _ _ hm
    have : Finite H := Nat.finite_of_card_ne_zero (pos _ hm).ne'
    by_contra bad
    exact Nat.not_even_iff_odd.mpr hm (h H bad)
  · intro h G _ _ _ bad
    exact exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp (h G bad))
  · intro h G _ _ _ bad
    obtain ⟨g,hg⟩ := h G bad
    apply even_iff_two_dvd.mpr
    rw [← hg, ← Nat.card_zpowers]
    exact (Subgroup.zpowers g).card_subgroup_dvd_card

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups2.OddOrder
