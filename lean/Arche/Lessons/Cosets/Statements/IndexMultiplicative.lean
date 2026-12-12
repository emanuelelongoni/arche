import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexMultiplicative

open scoped Cardinal

variable {G : Type*} [Group G]

private theorem cardinalTower (H K : Subgroup G) (hKH : K ≤ H) :
    Cardinal.mk (G ⧸ K) = Cardinal.mk (G ⧸ H) * Cardinal.mk (H ⧸ K.subgroupOf H) := by
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
    Cardinal.mk_congr (Subgroup.quotientEquivProdOfLE hKH)

private def relativeIndexInsideLargerSubgroup (A B C : Subgroup G) (hBC : B ≤ C) :
    (B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C)) ≃ (B ⧸ A.subgroupOf B) where
  toFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC) (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  invFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC).symm (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  left_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk ((Subgroup.subgroupOfEquivOfLe hBC).symm
      (Subgroup.subgroupOfEquivOfLe hBC x)) = QuotientGroup.mk x
    rw [MulEquiv.symm_apply_apply]
  right_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk (Subgroup.subgroupOfEquivOfLe hBC
      ((Subgroup.subgroupOfEquivOfLe hBC).symm x)) = QuotientGroup.mk x
    rw [MulEquiv.apply_symm_apply]

private theorem relativeTowerByRefinement (A B C : Subgroup G) (hAB : A ≤ B) (hBC : B ≤ C) :
    Cardinal.mk (C ⧸ A.subgroupOf C) =
      Cardinal.mk (C ⧸ B.subgroupOf C) * Cardinal.mk (B ⧸ A.subgroupOf B) := by
  rw [cardinalTower (B.subgroupOf C) (A.subgroupOf C) (Subgroup.subgroupOf_mono C hAB)]
  rw [Cardinal.mk_congr (relativeIndexInsideLargerSubgroup A B C hBC)]

private theorem cardinalChain (chain : ℕ → Subgroup G) (n : ℕ)
    (descending : AntitoneOn chain (Set.Iic n)) :
    Cardinal.mk (chain 0 ⧸ (chain n).subgroupOf (chain 0)) =
      ∏ i ∈ Finset.range n, Cardinal.mk (chain i ⧸ (chain (i + 1)).subgroupOf (chain i)) := by
  induction n with
  | zero =>
    rw [Subgroup.subgroupOf_self, Finset.range_zero, Finset.prod_empty]
    let : Subsingleton (chain 0 ⧸ (⊤ : Subgroup (chain 0))) :=
      QuotientGroup.subsingleton_quotient_top
    exact Cardinal.mk_eq_one _
  | succ n ih =>
    have early : AntitoneOn chain (Set.Iic n) :=
      fun _ hi _ hj hij => descending (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) hij
    have last : chain (n + 1) ≤ chain n :=
      descending (Nat.le_succ n) (Set.mem_Iic.mpr (le_refl _)) (Nat.le_succ n)
    have first : chain n ≤ chain 0 :=
      descending (Nat.zero_le _) (Nat.le_succ n) (Nat.zero_le n)
    rw [Finset.prod_range_succ, ← ih early]
    exact relativeTowerByRefinement _ _ _ last first

/-- Source: grp.cosets.index-multiplicative. The cardinal tower law, including
finite index and positive integer multiplication, finite chains, group order,
and the finite-group division formula. -/
theorem indexMultiplicative (H K : Subgroup G) (hKH : K ≤ H) :
    Cardinal.mk (G ⧸ K) = Cardinal.mk (G ⧸ H) * Cardinal.mk (H ⧸ K.subgroupOf H) ∧
    (Finite (G ⧸ K) ↔ Finite (G ⧸ H) ∧ Finite (H ⧸ K.subgroupOf H)) ∧
    (Finite (G ⧸ K) →
      0 < K.index ∧ 0 < H.index ∧ 0 < K.relIndex H ∧ K.index = H.index * K.relIndex H) ∧
    (∀ (chain : ℕ → Subgroup G) (n : ℕ), AntitoneOn chain (Set.Iic n) →
      Cardinal.mk (chain 0 ⧸ (chain n).subgroupOf (chain 0)) =
        ∏ i ∈ Finset.range n, Cardinal.mk (chain i ⧸ (chain (i + 1)).subgroupOf (chain i))) ∧
    (Cardinal.mk G = Cardinal.mk (G ⧸ H) * Cardinal.mk H) ∧
    (Finite G → Nat.card G / Nat.card K =
      (Nat.card G / Nat.card H) * (Nat.card H / Nat.card K)) := by
  let e := Subgroup.quotientEquivProdOfLE hKH
  have tower := (Subgroup.relIndex_mul_index hKH).symm.trans (mul_comm _ _)
  have both : Finite (G ⧸ K) ↔ Finite (G ⧸ H) ∧ Finite (H ⧸ K.subgroupOf H) := by
    constructor
    · intro fin
      let : Finite (G ⧸ K) := fin
      let : Finite ((G ⧸ H) × (H ⧸ K.subgroupOf H)) := Finite.of_injective _ e.symm.injective
      exact ⟨Finite.of_injective (fun q : G ⧸ H => (q, (QuotientGroup.mk (1 : H) : H ⧸ K.subgroupOf H)))
          (fun _ _ eq => congrArg Prod.fst eq),
        Finite.of_injective (fun q : H ⧸ K.subgroupOf H => ((QuotientGroup.mk (1 : G) : G ⧸ H), q))
          (fun _ _ eq => congrArg Prod.snd eq)⟩
    · rintro ⟨finH, finK⟩
      let : Finite (G ⧸ H) := finH
      let : Finite (H ⧸ K.subgroupOf H) := finK
      exact Finite.of_injective _ e.injective
  refine ⟨cardinalTower H K hKH, both, ?_, cardinalChain, ?_, ?_⟩
  · intro fin
    let : Finite (G ⧸ K) := fin
    let : Finite (G ⧸ H) := (both.mp fin).1
    let : Finite (H ⧸ K.subgroupOf H) := (both.mp fin).2
    exact ⟨Nat.card_pos, Nat.card_pos, Nat.card_pos, tower⟩
  · have eq : (⊥ : Subgroup G).subgroupOf H = ⊥ := by simp
    simpa only [eq, Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv] using
      cardinalTower H ⊥ bot_le
  · intro fin
    let : Finite G := fin
    have eq : Nat.card (K.subgroupOf H) = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
    change K.index = H.index * (K.subgroupOf H).index at tower
    simpa only [Subgroup.index_eq_card_div, eq] using tower

end Arche.Lessons.Cosets.Statements.IndexMultiplicative
