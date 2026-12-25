import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OtherNames.Claim2

/-!
Certificate for the claim `m2` of
`dev.grp.permutations.conjugacy-is-cycle-type.other-names`, stated in the section "Six cables".

The 26 letters are the elements of `Fin 26`. Mathlib's `cycleType` is the list of the lengths of the
cycles of length at least 2. Together with the number of points it determines the number of fixed
points, so on one set "the same `cycleType`" is "the same shape, fixed points counted".
-/

/-- `S` is a product of exactly `k` disjoint exchanges: it has `k` cycles of length 2, no longer
cycle, and `26 - 2 k` fixed points. -/
def IsExchanges (k : ℕ) (S : Equiv.Perm (Fin 26)) : Prop :=
  S.cycleType = Multiset.replicate k 2 ∧ {x | S x = x}.ncard = 26 - 2 * k

/-- The number of fixed points follows from the cycles of length at least 2. -/
theorem ncard_fixed (S : Equiv.Perm (Fin 26)) : {x | S x = x}.ncard = 26 - S.cycleType.sum := by
  have h := S.card_fixedPoints
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at h
  exact h

/-- A permutation of the letters that is its own inverse and moves every letter is a product of 13
disjoint exchanges. -/
theorem isExchanges_of {P : Equiv.Perm (Fin 26)} (h : P ^ 2 = 1) (hf : ∀ x, P x ≠ x) :
    IsExchanges 13 P := by
  have h0 : {x | P x = x}.ncard = 0 := by
    have : {x | P x = x} = ∅ := by
      ext x
      simp [hf x]
    rw [this, Set.ncard_empty]
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) h
  have hs := ncard_fixed P
  have hle := P.sum_cycleType_le
  rw [Fintype.card_fin] at hle
  rw [h0, ht, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [ht, Multiset.sum_replicate, smul_eq_mul] at hle
  have hk : P.cycleType.card = 13 := by omega
  exact ⟨by rw [ht, hk], h0⟩

/-- Exchange each letter with its neighbour: `0` with `1`, `2` with `3`, and so on. -/
def neighbours : Equiv.Perm (Fin 26) where
  toFun i := if (i : ℕ) % 2 = 0 then i + 1 else i - 1
  invFun i := if (i : ℕ) % 2 = 0 then i + 1 else i - 1
  left_inv := by decide
  right_inv := by decide

/-- Exchange each letter with the one 13 places further on. -/
def opposite : Equiv.Perm (Fin 26) where
  toFun i := i + 13
  invFun i := i + 13
  left_inv := by decide
  right_inv := by decide

/-- The certificate. Exactly 100391791500 permutations of the 26 letters have six cycles of length 2
and 14 fixed points. For all permutations `S`, `P`, `Q` of the letters, `(S P S⁻¹)(S Q S⁻¹)` is
`S (P Q) S⁻¹` and has the shape of `P Q`. And there are products `P`, `Q`, `P'`, `Q'` of 13 disjoint
exchanges such that `P Q` and `P' Q'` have different shapes. -/
theorem certificate :
    ({S : Equiv.Perm (Fin 26) | IsExchanges 6 S}.ncard = 100391791500 ∧
      ∀ S : Equiv.Perm (Fin 26), IsExchanges 6 S → {x | S x = x}.ncard = 14) ∧
    (∀ S P Q : Equiv.Perm (Fin 26),
      (S * P * S⁻¹) * (S * Q * S⁻¹) = S * (P * Q) * S⁻¹ ∧
      ((S * P * S⁻¹) * (S * Q * S⁻¹)).cycleType = (P * Q).cycleType) ∧
    ∃ P Q P' Q' : Equiv.Perm (Fin 26),
      IsExchanges 13 P ∧ IsExchanges 13 Q ∧ IsExchanges 13 P' ∧ IsExchanges 13 Q' ∧
      (P * Q).cycleType ≠ (P' * Q').cycleType := by
  refine ⟨⟨?_, fun S hS => hS.2⟩, fun S P Q => ?_, ?_⟩
  · have e : {S : Equiv.Perm (Fin 26) | IsExchanges 6 S} =
        (({S | S.cycleType = Multiset.replicate 6 2} : Finset (Equiv.Perm (Fin 26))) :
          Set (Equiv.Perm (Fin 26))) := by
      ext S
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [ncard_fixed, h, Multiset.sum_replicate, smul_eq_mul]
    rw [e, Set.ncard_coe_finset, Equiv.Perm.card_of_cycleType, ite_eq_left]
    · have h1 : (Multiset.replicate 6 2).toFinset = {2} := by decide
      rw [h1, Finset.prod_singleton, Multiset.count_replicate_self, Multiset.sum_replicate,
        Multiset.prod_replicate, Fintype.card_fin]
      norm_num [Nat.factorial]
    · rw [Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul]
      exact ⟨by norm_num, fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩
  · have h : (S * P * S⁻¹) * (S * Q * S⁻¹) = S * (P * Q) * S⁻¹ := by group
    exact ⟨h, by rw [h, Equiv.Perm.cycleType_conj]⟩
  · have hn : neighbours * neighbours = 1 := by decide
    have ho : opposite * opposite = 1 := by decide
    have hN : IsExchanges 13 neighbours := isExchanges_of (by rw [pow_two, hn]) (by decide)
    have hO : IsExchanges 13 opposite := isExchanges_of (by rw [pow_two, ho]) (by decide)
    refine ⟨neighbours, neighbours, neighbours, opposite, hN, hN, hN, hO, fun h => ?_⟩
    rw [hn, Equiv.Perm.cycleType_one] at h
    exact absurd (Equiv.Perm.cycleType_eq_zero.1 h.symm) (by decide)

end Arche.Developments.OtherNames.Claim2
