import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-! # The automorphism groups of `C_{pⁿ}` and `C_p × C_p` -/

namespace Arche.Lessons.PGroups.AutOfCyclicAndRankTwo

open Subgroup

/-- `U(2ⁿ) = ⟨-1⟩ × ⟨5⟩ ≅ C₂ × C_{2^{n-2}}` for `n ≥ 3`. -/
theorem units_two_pow {n : ℕ} (hn : 3 ≤ n) : Nonempty ((ZMod (2 ^ n))ˣ ≃*
    Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 2)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : Nontrivial (ZMod (2 ^ (m + 2))) := ZMod.nontrivial_iff.mpr (by grind)
  rw [Nat.add_sub_cancel]
  have h1 : Nat.card (zpowers (-1 : (ZMod (2 ^ (m + 2)))ˣ)) = 2 := by
    rw [Nat.card_zpowers, Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by grind)]
  have h5 : Nat.card (zpowers (ZMod.unitFive : (ZMod (2 ^ (m + 2)))ˣ)) = 2 ^ m := by
    rw [Nat.card_zpowers, ZMod.orderOf_unitFive, Nat.add_sub_cancel]
  have hz (k : ℕ) : Nat.card (Multiplicative (ZMod k)) = k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let f : zpowers (-1 : (ZMod (2 ^ (m + 2)))ˣ) × zpowers (ZMod.unitFive : (ZMod (2 ^ (m + 2)))ˣ) →*
      (ZMod (2 ^ (m + 2)))ˣ := (Subgroup.subtype _).coprod (Subgroup.subtype _)
  have hf : Function.Bijective f := (ZMod.isComplement'_zpowers_unitFive_neg_one (m + 2)).symm
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans
    ((mulEquivOfCyclicCardEq (h1.trans (hz 2).symm)).prodCongr
      (mulEquivOfCyclicCardEq (h5.trans (hz (2 ^ m)).symm)))⟩

/-- The automorphisms of `V₄` are the permutations of its three elements other than `1`. -/
theorem aut_V4 (h6 : Nat.card (MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 6) :
    Nonempty (MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      Equiv.Perm (Fin 3)) := by
  let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let X := {x : V // x ≠ 1}
  have hX : Fintype.card X = 3 := by decide
  let F : MulAut V →* Equiv.Perm X :=
    { toFun := fun α => α.toEquiv.subtypeEquiv fun x => (map_ne_one_iff α α.injective).symm
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hF : Function.Injective F := fun α β h => MulEquiv.ext fun x => by
    by_cases hx : x = 1
    · rw [hx, map_one, map_one]
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
  have hc : Nat.card (Equiv.Perm X) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hX]; rfl
  have hb : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).2 ⟨hF, h6.trans hc.symm⟩
  exact ⟨(MulEquiv.ofBijective F hb).trans (Fintype.equivFinOfCardEq hX).permCongrHom⟩

/-- `grp.pgroups.aut-of-small-p-groups.proof-cyclic-and-rank-two-by-citation`. The cyclic group is any
cyclic group with `pⁿ` elements, `n ≥ 1`; the group `C_p × C_p` is a product of two copies of `ℤ/p`. -/
theorem cyclic_and_rank_two {p : ℕ} (hp : p.Prime) :
    (∀ (n : ℕ) (C : Type*) [Group C] [IsCyclic C], 1 ≤ n → Nat.card C = p ^ n →
      (∃ e : (ZMod (p ^ n))ˣ ≃* MulAut C,
        ∀ (u : (ZMod (p ^ n))ˣ) (x : C), e u x = x ^ (u : ZMod (p ^ n)).val) ∧
      Nat.card (MulAut C) = p ^ (n - 1) * (p - 1) ∧
      (p ≠ 2 → IsCyclic (MulAut C)) ∧
      (p = 2 → n = 1 → Subsingleton (MulAut C)) ∧
      (p = 2 → n = 2 → IsCyclic (MulAut C) ∧ Nat.card (MulAut C) = 2) ∧
      (p = 2 → 3 ≤ n → Nonempty (MulAut C ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 2)))))) ∧
    Nonempty (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* GL (Fin 2) (ZMod p)) ∧
    Nat.card (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p))) =
      (p ^ 2 - 1) * (p ^ 2 - p) ∧
    (p = 2 → Nonempty (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃*
      Equiv.Perm (Fin 3))) := by
  have := Fact.mk hp
  refine ⟨fun n C _ _ hn hC => ?_, ?_⟩
  · have hcard : Nat.card (MulAut C) = p ^ (n - 1) * (p - 1) := by
      have : Finite C := Nat.finite_of_card_ne_zero (hC ▸ (pow_pos hp.pos n).ne')
      rw [IsCyclic.card_mulAut, hC, Nat.totient_prime_pow hp hn]
    have he : ∃ e : (ZMod (p ^ n))ˣ ≃* MulAut C,
        ∀ (u : (ZMod (p ^ n))ˣ) (x : C), e u x = x ^ (u : ZMod (p ^ n)).val := by
      rw [← hC]
      have : NeZero (Nat.card C) := ⟨hC ▸ (pow_pos hp.pos n).ne'⟩
      refine ⟨(IsCyclic.mulAutMulEquiv C).symm, fun u x => ?_⟩
      let z : Multiplicative (ZMod (Nat.card C)) ≃* C := zmodCyclicMulEquiv ‹_›
      obtain ⟨y, rfl⟩ := z.surjective x
      have h1 : (IsCyclic.mulAutMulEquiv C).symm u (z y) =
          z (.ofAdd ((u : ZMod (Nat.card C)) * (z.symm (z y)).toAdd)) := rfl
      rw [h1, z.symm_apply_apply, ← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    refine ⟨he, hcard, ?_⟩
    obtain ⟨e, -⟩ := he
    refine ⟨fun h => ?_, ?_, ?_, ?_⟩
    · have := ZMod.isCyclic_units_of_prime_pow p hp h n
      exact isCyclic_of_surjective e e.surjective
    · rintro rfl rfl
      exact (Nat.card_eq_one_iff_unique.1 (by simpa using hcard)).1
    · rintro rfl rfl
      have h2 : Nat.card (MulAut C) = 2 := by simpa using hcard
      exact ⟨isCyclic_of_prime_card h2, h2⟩
    · rintro rfl h
      obtain ⟨f⟩ := units_two_pow h
      exact ⟨e.symm.trans f⟩
  · -- coordinates
    let c : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* Multiplicative (Fin 2 → ZMod p) :=
      { toFun := fun x => .ofAdd ![x.1.toAdd, x.2.toAdd]
        invFun := fun v => (.ofAdd (v.toAdd 0), .ofAdd (v.toAdd 1))
        left_inv := fun x => rfl
        right_inv := fun v => by
          apply Multiplicative.toAdd.injective
          ext i; fin_cases i <;> rfl
        map_mul' := fun x y => by
          apply Multiplicative.toAdd.injective
          ext i; fin_cases i <;> rfl }
    obtain ⟨e, -⟩ := AutOnFrattiniQuotient.linear c
    have hcard : Nat.card (MulAut (Multiplicative (ZMod p) × Multiplicative (ZMod p))) =
        (p ^ 2 - 1) * (p ^ 2 - p) := by
      rw [Nat.card_congr e.toEquiv, Matrix.card_GL_field, Fin.prod_univ_two]
      simp
    refine ⟨⟨e⟩, hcard, ?_⟩
    rintro rfl
    exact aut_V4 (by simpa using hcard)

end Arche.Lessons.PGroups.AutOfCyclicAndRankTwo
