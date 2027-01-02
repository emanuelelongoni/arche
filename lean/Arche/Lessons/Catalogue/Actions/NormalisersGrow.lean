import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! # In a finite `p`-group normalisers grow -/

namespace Arche.Lessons.Catalogue.Actions.NormalisersGrow

open Subgroup

variable {G : Type*} [Group G] {p n : ℕ}

/-- The normaliser of a subgroup, as a function from subgroups to subgroups. -/
abbrev N (H : Subgroup G) : Subgroup G := normalizer (H : Set G)

/-- The prime divides the index of a proper subgroup in its normaliser. -/
lemma dvd_index (hp : p.Prime) (hG : Nat.card G = p ^ n) {H : Subgroup G} (hH : H ≠ ⊤) :
    p ∣ H.relIndex (N H) := by
  have := Fact.mk hp
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (pow_pos hp.pos n).ne')
  -- the orders are powers of `p`, so the index in `G` is a power of `p`, and not the zeroth
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ H.card_subgroup_dvd_card)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ H.index_dvd_card)
  have d : p ∣ Nat.card (G ⧸ H) := by
    rw [← index_eq_card, hj]
    refine dvd_pow_self p fun h => hH (index_eq_one.mp ?_)
    rw [hj, h, pow_zero]
  -- the congruence for the normaliser of a `p`-subgroup
  exact ((Sylow.card_quotient_normalizer_modEq_card_quotient hm).dvd_iff dvd_rfl).mpr d

/-- One step: the normaliser is larger, and the index is a power of `p` greater than one. -/
lemma step (hp : p.Prime) (hG : Nat.card G = p ^ n) {H : Subgroup G} (hH : H ≠ ⊤) :
    H < N H ∧ 1 < H.relIndex (N H) ∧ ∃ j, H.relIndex (N H) = p ^ j := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (pow_pos hp.pos n).ne')
  have d := dvd_index hp hG hH
  have big : 1 < H.relIndex (N H) :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_ne_zero_of_finite)) d)
  refine ⟨lt_of_le_of_ne le_normalizer fun e => ?_, big, ?_⟩
  · rw [relIndex_eq_one.mpr e.ge] at big
    exact lt_irrefl 1 big
  · obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp
      (hG ▸ ((H.relIndex_dvd_card (N H)).trans (N H).card_subgroup_dvd_card))
    exact ⟨j, hj⟩

/-- Let `G` be a finite `p`-group and `H` a proper subgroup. Then `H` is properly contained in its
normaliser, with index a power of `p` greater than `1`; and the repeated normalisers of `H` grow
strictly until they reach `G`, which happens after finitely many steps.
Atom: `grp.pgroups.normalisers-grow.proof-fixed-cosets`. -/
theorem certificate (hp : p.Prime) (hG : Nat.card G = p ^ n) (H : Subgroup G) (hH : H ≠ ⊤) :
    (H < N H ∧ 1 < H.relIndex (N H) ∧ ∃ j, H.relIndex (N H) = p ^ j) ∧
    (∀ i, N^[i] H ≠ ⊤ → N^[i] H < N^[i + 1] H) ∧
    ∃ r, N^[r] H = ⊤ ∧ ∀ i < r, N^[i] H ≠ ⊤ ∧ N^[i] H < N^[i + 1] H := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (pow_pos hp.pos n).ne')
  have grow : ∀ i, N^[i] H ≠ ⊤ → N^[i] H < N^[i + 1] H := by
    intro i hi
    rw [Function.iterate_succ_apply']
    exact (step hp hG hi).1
  have reach : ∃ r, N^[r] H = ⊤ := by
    by_contra no
    push Not at no
    exact not_injective_infinite_finite (fun i => N^[i] H)
      (strictMono_nat_of_lt_succ fun i => grow i (no i)).injective
  exact ⟨step hp hG hH, grow, Nat.find reach, Nat.find_spec reach,
    fun i hi => ⟨Nat.find_min reach hi, grow i (Nat.find_min reach hi)⟩⟩

end Arche.Lessons.Catalogue.Actions.NormalisersGrow
