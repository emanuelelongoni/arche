import Arche.Lessons.CertFour.PermSign.SignOfCycle

set_option autoImplicit false

/-! `grp.permutations.sign-formulas`: the sign from the lengths of the cycles, from their number and
from the number of inversions. -/

namespace Arche.Lessons.CertFour.PermSign.SignFormulas

open Equiv Equiv.Perm Finset Shared ParityReduces

section
variable {X : Type*}

lemma same_out (σ : Perm X) (x : X) :
    σ.SameCycle (Quotient.mk (SameCycle.setoid σ) x).out x :=
  mk_eq.mp (Quotient.out_eq _)

/-- A cycle of a moved point has as many points as Mathlib's cyclic factor moves. -/
lemma len_eq_card [Fintype X] [DecidableEq X] (σ : Perm X) (o : Cyc σ) (h : σ o.out ≠ o.out) :
    len o = (σ.cycleOf o.out).supportFinset.card := by
  rw [len, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [mem_supportFinset_cycleOf_iff' h]
  exact ⟨fun k => mk_eq.mp ((Quotient.out_eq o).trans k.symm),
    fun k => (mk_eq.mpr k).symm.trans (Quotient.out_eq o)⟩

/-- A cycle of a fixed point has length `1`. -/
lemma len_eq_one (σ : Perm X) (o : Cyc σ) (h : σ o.out = o.out) : len o = 1 := by
  rw [len, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨o.out, Quotient.out_eq o⟩⟩⟩
  have all : ∀ x : {x : X // Quotient.mk (SameCycle.setoid σ) x = o}, x.val = o.out := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mk_eq.mp ((Quotient.out_eq o).trans hx.symm)
    rw [zpow_apply_eq_self_of_apply_eq_self h] at hi
    exact hi.symm
  exact fun x y => Subtype.ext ((all x).trans (all y).symm)

/-- The sign is the product of the signs of the cycles. -/
lemma sgn_eq_prod_cycles [Fintype X] [DecidableEq X] (formula : SignOfCycle.Statement X)
    (σ : Perm X) [Fintype (Cyc σ)] : sgn σ = ∏ o : Cyc σ, (-1) ^ (len o - 1) := by
  let hom := sgnHom (part_two_known (X := X))
  -- `σ` is the product of its cycles, and the sign is a homomorphism
  have split : sgn σ = ∏ c ∈ σ.cycleFactorsFinset, sgn c := by
    have h := congrArg hom (cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h
    exact h.symm
  -- cycles of length 1 contribute the factor 1
  have moved : ∏ o ∈ univ.filter (fun o : Cyc σ => σ o.out ≠ o.out), (-1 : ℤˣ) ^ (len o - 1) =
      ∏ o : Cyc σ, (-1) ^ (len o - 1) := by
    refine prod_filter_of_ne fun o _ h fix => h ?_
    rw [len_eq_one σ o fix, Nat.sub_self, pow_zero]
  rw [split, ← moved]
  symm
  refine prod_nbij (fun o => σ.cycleOf o.out) ?_ ?_ ?_ ?_
  · intro o ho
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr (mem_filter.mp ho).2)
  · intro o ho p hp h
    have := (sameCycle_iff_cycleOf_eq_of_mem_supportFinset
      (mem_supportFinset_iff.mpr (mem_filter.mp ho).2)
      (mem_supportFinset_iff.mpr (mem_filter.mp hp).2)).mpr h
    rw [← Quotient.out_eq o, ← Quotient.out_eq p]
    exact mk_eq.mpr this
  · intro c hc
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
    have eq := cycle_is_cycleOf hx hc
    have mx : σ x ≠ x := mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hc hx)
    have same := same_out σ x
    refine ⟨Quotient.mk _ x, ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact fun fix => mx ((same.apply_eq_self_iff).mp fix)
    · rw [eq]; exact same.cycleOf_eq
  · intro o ho
    rw [len_eq_card σ o (mem_filter.mp ho).2, SignOfCycle.sgn_cycleOf formula σ (mem_filter.mp ho).2]

/-- `∏ (-1)^(ℓ_r - 1) = (-1)^(n - c)`, because the lengths add up to `n`. -/
lemma prod_eq_pow [Fintype X] (σ : Perm X) [Fintype (Cyc σ)] :
    ∏ o : Cyc σ, (-1 : ℤˣ) ^ (len o - 1) = (-1) ^ (Fintype.card X - cycles σ) := by
  rw [prod_pow_eq_pow_sum, ← sum_len σ, cycles, Nat.card_eq_fintype_card]
  congr 1
  have : ∑ o : Cyc σ, len o = ∑ o : Cyc σ, (len o - 1) + Fintype.card (Cyc σ) := by
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun o _ => (Nat.sub_add_cancel (len_pos o)).symm
  omega

/-- The product is `-1` exactly when an odd number of the lengths are even. -/
lemma prod_eq_neg_one_iff [Finite X] (σ : Perm X) [Fintype (Cyc σ)] :
    ∏ o : Cyc σ, (-1 : ℤˣ) ^ (len o - 1) = -1 ↔ Odd (Nat.card {o : Cyc σ // Even (len o)}) := by
  classical
  have factor : ∀ o : Cyc σ, (-1 : ℤˣ) ^ (len o - 1) = if Even (len o) then -1 else 1 := by
    intro o
    have pos := len_pos o
    split_ifs with h
    · exact Odd.neg_one_pow (by rw [Nat.even_iff] at h; rw [Nat.odd_iff]; omega)
    · exact Even.neg_one_pow (by rw [Nat.even_iff] at h ⊢; omega)
  rw [prod_congr rfl fun o _ => factor o, prod_ite, prod_const, prod_const_one, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact neg_one_pow_eq_neg_one_iff_odd (by decide)

lemma oddPerm_iff_sgn [Fintype X] [DecidableEq X] (σ : Perm X) : OddPerm σ ↔ sgn σ = -1 := by
  rw [oddPerm_iff, sgn_eq_sign]

end

/-- Source: grp.permutations.sign-formulas.proof-evaluate-on-a-cycle. -/
theorem threeFormulas (n : ℕ) (σ : Perm (Fin n)) [Fintype (Cyc σ)] :
    ∑ o : Cyc σ, len o = n ∧
    sgn σ = ∏ o : Cyc σ, (-1) ^ (len o - 1) ∧
    sgn σ = (-1) ^ (n - cycles σ) ∧
    sgn σ = (-1) ^ inv σ ∧
    (OddPerm σ ↔ Odd (Nat.card {o : Cyc σ // Even (len o)})) ∧
    (OddPerm σ ↔ Odd (n - cycles σ)) ∧
    (OddPerm σ ↔ Odd (inv σ)) := by
  have first := sgn_eq_prod_cycles (SignOfCycle.byTranspositions n) σ
  have second : sgn σ = (-1) ^ (n - cycles σ) := by
    rw [first, prod_eq_pow, Fintype.card_fin]
  have third : sgn σ = (-1) ^ inv σ := by
    -- the sign homomorphism on a word of `inv σ` adjacent transpositions
    obtain ⟨w, adj, prod, length⟩ := AdjacentLength.exists_word σ
    conv_lhs => rw [← prod]
    rw [sgn_prod part_two_known fun t ht => (adj t ht).isSwap, length]
  refine ⟨by rw [sum_len, Fintype.card_fin], first, second, third, ?_, ?_, ?_⟩
  · rw [oddPerm_iff_sgn, first, prod_eq_neg_one_iff]
  · rw [oddPerm_iff_sgn, second]; exact neg_one_pow_eq_neg_one_iff_odd (by decide)
  · rw [oddPerm_iff_sgn, third]; exact neg_one_pow_eq_neg_one_iff_odd (by decide)

end Arche.Lessons.CertFour.PermSign.SignFormulas
