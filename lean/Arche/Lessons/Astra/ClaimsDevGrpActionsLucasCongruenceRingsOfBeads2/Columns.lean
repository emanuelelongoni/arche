import Arche.Lessons.Catalogue.Actions.BinomialByRotatingColumns

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads2.Columns

open Arche.Lessons.Catalogue.Actions.BinomialByRotatingColumns
open Finset MulAction
open scoped Pointwise

variable {p a m : ℕ} [Fact p.Prime]

/-- A fixed choice would consist of whole columns, each containing p entries. -/
private lemma noFixed (hm : ¬ p ∣ m) (S : Picks (Board p a) m) :
    ¬ ∀ t : Turns p, t • S = S := by
  intro fixed
  have inv (t : Turns p) : t • S.val = S.val := congrArg Subtype.val (fixed t)
  let C := univ.filter fun i : Fin a => (i, (0 : ZMod p)) ∈ S.val
  have eq : columns p C = S.val := by
    ext ⟨i,c⟩
    rw [mem_columns]
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨fun h => whole_column inv h c, fun h => whole_column inv h 0⟩
  apply hm
  exact ⟨C.card, by rw [← columns_card,eq,S.property]⟩

/-- Claim m2. The board is Fin a × ZMod p, and the turn by one adds one
to the second coordinate of every selected position. -/
theorem certificate (p a m : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) :
    (∀ S : Picks (Board p a) m,
      (Multiplicative.ofAdd (1 : ZMod p)) • S ≠ S ∧
      Nat.card (orbit (Turns p) S) = p) ∧ p ∣ (p*a).choose m := by
  have : Fact p.Prime := ⟨hp⟩
  have card : Nat.card (Turns p) = p := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have : Fact (Nat.card (Turns p)).Prime := ⟨card.symm ▸ hp⟩
  constructor
  · intro S
    have trivial : stabilizer (Turns p) S = ⊥ := by
      refine (stabilizer (Turns p) S).eq_bot_or_eq_top_of_prime_card.resolve_right ?_
      intro top
      apply noFixed hm S
      intro t
      change t ∈ stabilizer (Turns p) S
      rw [top]
      trivial
    constructor
    · intro fix
      have mem : Multiplicative.ofAdd (1 : ZMod p) ∈ stabilizer (Turns p) S := fix
      rw [trivial, Subgroup.mem_bot] at mem
      exact one_ne_zero (show (1 : ZMod p) = 0 from congrArg Multiplicative.toAdd mem)
    · have eq := Nat.card_congr (orbitProdStabilizerEquivGroup (Turns p) S)
      simpa only [Nat.card_prod, trivial, Nat.card_unique, mul_one, card] using eq
  · have empty : IsEmpty (fixedPoints (Turns p) (Picks (Board p a) m)) :=
      ⟨fun S => noFixed hm S.val S.property⟩
    have group : IsPGroup p (Turns p) := IsPGroup.of_card (n := 1) (by rwa [pow_one])
    have e := group.card_modEq_card_fixedPoints (Picks (Board p a) m)
    have count : Nat.card (Picks (Board p a) m) = (p*a).choose m := by
      simp [Picks, Nat.card_eq_fintype_card, Fintype.card_finset_len, ZMod.card, mul_comm]
    rw [count, Nat.card_of_isEmpty] at e
    exact Nat.modEq_zero_iff_dvd.mp e

end Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads2.Columns
