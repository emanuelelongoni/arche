import Arche.Lessons.CertFour.PermSign.SignUnique
import Arche.Lessons.CertFour.PermSign.AlternatingGroup

set_option autoImplicit false

/-! `grp.permutations.unique-subgroup-of-index-two`: the alternating group is the only subgroup of
index 2 of the symmetric group. -/

namespace Arche.Lessons.CertFour.PermSign.IndexTwo

open Equiv Equiv.Perm Shared ParityReduces

/-- For `n ≥ 2`, a subgroup of `S_n` has index 2 exactly if it is `A_n`; and `S_1` has no subgroup
of index 2. -/
def Statement : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ H : Subgroup (Perm (Fin n)), H.index = 2 ↔ H = alternatingGroup (Fin n)) ∧
  ∀ H : Subgroup (Perm (Fin 1)), H.index ≠ 2

lemma one_point (H : Subgroup (Perm (Fin 1))) : H.index ≠ 2 := by
  rw [Subsingleton.elim H ⊤, Subgroup.index_top]
  decide

variable {n : ℕ}

lemma index_alternating (hn : 2 ≤ n) : (alternatingGroup (Fin n)).index = 2 :=
  (AlternatingGroup.byKernel.2.1 n hn).1.2

/-- `(a c b)² = (a b c)`: every 3-cycle is a square. -/
lemma three_cycle_square {c : Perm (Fin n)} (h : c.IsThreeCycle) : ∃ g, g ^ 2 = c := by
  refine ⟨c ^ 2, ?_⟩
  rw [← pow_mul, pow_succ, ← h.orderOf, pow_orderOf_eq_one, one_mul]

/-- A subgroup of index 2 contains every square, because the quotient has order 2. -/
lemma square_mem {H : Subgroup (Perm (Fin n))} (h : H.index = 2) (g : Perm (Fin n)) : g ^ 2 ∈ H := by
  have normal : H.Normal := Subgroup.normal_of_index_eq_two h
  have order : Nat.card (Perm (Fin n) ⧸ H) = 2 := h
  have one : ((g : Perm (Fin n) ⧸ H)) ^ 2 = 1 := by
    rw [← order]; exact pow_card_eq_one'
  rw [← QuotientGroup.mk_pow] at one
  exact (QuotientGroup.eq_one_iff _).mp one

/-- Source: grp.permutations.unique-subgroup-of-index-two.proof-index-two-contains-every-square. -/
theorem bySquares : Statement := by
  refine ⟨fun n hn H => ?_, one_point⟩
  refine ⟨fun h => ?_, fun h => h ▸ index_alternating hn⟩
  -- the 3-cycles are squares and generate `A_n` (for `n = 2` both are trivial)
  have le : alternatingGroup (Fin n) ≤ H := by
    rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro c hc
    obtain ⟨g, rfl⟩ := three_cycle_square hc
    exact square_mem h g
  -- both have `n!/2` elements
  have card : Nat.card H ≤ Nat.card (alternatingGroup (Fin n)) := by
    have a := Subgroup.index_mul_card H
    have b := Subgroup.index_mul_card (alternatingGroup (Fin n))
    rw [h] at a
    rw [index_alternating hn] at b
    omega
  exact (Subgroup.eq_of_le_of_card_ge le card).symm

/-- Source: grp.permutations.unique-subgroup-of-index-two.proof-the-quotient-map-is-the-sign. -/
theorem byQuotientMap : Statement := by
  refine ⟨fun n hn H => ?_, one_point⟩
  refine ⟨fun h => ?_, fun h => h ▸ index_alternating hn⟩
  have normal : H.Normal := Subgroup.normal_of_index_eq_two h
  -- a group of order 2 is isomorphic to `{1, -1}`
  have iso : Nonempty (Perm (Fin n) ⧸ H ≃* ℤˣ) := by
    have two : Nat.card (Perm (Fin n) ⧸ H) = 2 := h
    have units : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 2) two units⟩
  obtain ⟨e⟩ := iso
  -- the quotient map is a homomorphism onto `{1, -1}` with kernel `H`, so it is the sign
  let φ : Perm (Fin n) →* ℤˣ := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have onto : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective H)
  have isSign : ∀ σ, φ σ = sgn σ :=
    ((SignUnique.homomorphismsToAbelianGroups hn ℤˣ).2.2.2.2.1 φ).mp onto
  ext σ
  rw [mem_alternatingGroup, ← sgn_eq_sign, ← isSign]
  change _ ↔ e (QuotientGroup.mk σ) = 1
  rw [e.map_eq_one_iff, QuotientGroup.eq_one_iff]

end Arche.Lessons.CertFour.PermSign.IndexTwo
