import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.OtherNames.Claim5

/-!
Certificate for the claim `m5` of
`dev.grp.permutations.conjugacy-is-cycle-type.other-names`, stated in the problem "Who commutes with
a long cycle?".

In the second part the four points are written `0, 1, 2, 3` in place of `1, 2, 3, 4`, so that
`(1 2)(3 4)` becomes `c[0, 1] * c[2, 3]`.
-/

/-- `(1 2)(3 4)`, with the points written `0, 1, 2, 3`. -/
def pairs : Equiv.Perm (Fin 4) := c[0, 1] * c[2, 3]

/-- The certificate. Let `c` be a cycle that moves every point of a finite set with `n ≥ 2` points.
A permutation commutes with `c` exactly when it is a power of `c`, and there are exactly `n` powers
of `c`. With `(1 2)(3 4)` exactly 8 permutations of four points commute, among them `(1 2)` and
`(1 3)(2 4)`, which are not powers of it, and it has exactly two powers. -/
theorem certificate :
    (∀ (X : Type*) [Finite X] (c : Equiv.Perm X), 2 ≤ Nat.card X → c.IsCycle → (∀ x, c x ≠ x) →
      (∀ g : Equiv.Perm X, g * c = c * g ↔ ∃ k : ℤ, g = c ^ k) ∧
      {g : Equiv.Perm X | ∃ k : ℤ, g = c ^ k}.ncard = Nat.card X) ∧
    ({g : Equiv.Perm (Fin 4) | g * pairs = pairs * g}.ncard = 8 ∧
      c[0, 1] * pairs = pairs * c[0, 1] ∧
      (c[0, 2] * c[1, 3]) * pairs = pairs * (c[0, 2] * c[1, 3]) ∧
      (¬ ∃ k : ℤ, c[0, 1] = pairs ^ k) ∧ (¬ ∃ k : ℤ, c[0, 2] * c[1, 3] = pairs ^ k) ∧
      {g : Equiv.Perm (Fin 4) | ∃ k : ℤ, g = pairs ^ k}.ncard = 2) := by
  have hp : ∀ g : Equiv.Perm (Fin 4), (∃ k : ℤ, g = pairs ^ k) ↔ g = 1 ∨ g = pairs := by
    have h2 : pairs * pairs = 1 := by decide
    intro g
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · left
        rw [zpow_mul, zpow_two, h2, one_zpow]
      · right
        rw [zpow_add_one, zpow_mul, zpow_two, h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      · exact ⟨0, (zpow_zero _).symm⟩
      · exact ⟨1, (zpow_one _).symm⟩
  refine ⟨fun X _ c hn hc hf => ⟨fun g => ⟨fun h => ?_, ?_⟩, ?_⟩, ?_, by decide, by decide, ?_, ?_,
    ?_⟩
  · obtain ⟨a, -, ha⟩ := hc
    obtain ⟨k, hk⟩ := ha (hf (g a))
    refine ⟨k, Equiv.ext fun x => ?_⟩
    obtain ⟨j, rfl⟩ := ha (hf x)
    have hj : Commute g (c ^ j) := Commute.zpow_right h j
    calc g ((c ^ j) a) = (g * c ^ j) a := rfl
      _ = (c ^ j) (g a) := by rw [hj.eq]; rfl
      _ = (c ^ j * c ^ k) a := by rw [← hk]; rfl
      _ = (c ^ k) ((c ^ j) a) := by rw [← zpow_add, add_comm, zpow_add]; rfl
  · rintro ⟨k, rfl⟩
    exact ((Commute.refl c).zpow_left k).eq
  · classical
    have := Fintype.ofFinite X
    have hs : c.supportFinset = Finset.univ := by
      ext x
      simp [hf x]
    have e : {g : Equiv.Perm X | ∃ k : ℤ, g = c ^ k} = (Subgroup.zpowers c : Set _) := by
      ext g
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_zpowers_iff, eq_comm]
    rw [e]
    refine (Nat.card_eq_fintype_card.trans Fintype.card_zpowers).trans ?_
    rw [hc.orderOf, hs, Finset.card_univ, Nat.card_eq_fintype_card]
  · have e : {g : Equiv.Perm (Fin 4) | g * pairs = pairs * g} =
        (({g | g * pairs = pairs * g} : Finset (Equiv.Perm (Fin 4))) : Set _) := by
      ext g
      simp
    rw [e, Set.ncard_coe_finset]
    decide
  · rw [hp]
    decide
  · rw [hp]
    decide
  · have e : {g : Equiv.Perm (Fin 4) | ∃ k : ℤ, g = pairs ^ k} = {1, pairs} := by
      ext g
      simp only [Set.mem_ofPred_eq, hp, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [e, Set.ncard_pair (by decide)]

end Arche.Developments.OtherNames.Claim5
