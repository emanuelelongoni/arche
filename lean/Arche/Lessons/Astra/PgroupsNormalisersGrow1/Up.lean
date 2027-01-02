import Mathlib
import Arche.Lessons.Catalogue.Actions.NormalisersGrow

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Up

/-- One step of the climb. In the normaliser quotient, take a power of a nonidentity
element, then pull the cyclic subgroup it generates back to the normaliser. -/
theorem step {G : Type*} [Group G] [Finite G] {p n k : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p^n) (H : Subgroup G) (hH : Nat.card H = p^k) (hlt : k < n) :
    ∃ K : Subgroup G, H < K ∧ (H.subgroupOf K).Normal ∧ Nat.card K = p^(k+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have pg := IsPGroup.of_card hG
  have proper : H < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    rw [e, Subgroup.card_top, hG] at hH
    exact (pow_lt_pow_right₀ hp hlt).ne hH.symm
  let N := Subgroup.normalizer (H : Set G)
  have grow : H < N := (Arche.Lessons.Catalogue.Actions.NormalisersGrow.step Fact.out hG proper.ne).1
  let B := H.subgroupOf N
  have : B.Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
  have sizeB : Nat.card B = p^k :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe grow.le).toEquiv).trans hH
  have hQ : IsPGroup p (N ⧸ B) := (pg.to_subgroup N).to_quotient B
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset grow
  let y : N ⧸ B := QuotientGroup.mk' B ⟨x,hx⟩
  have ne : y ≠ 1 := fun e => hx' ((QuotientGroup.eq_one_iff (N := B) ⟨x,hx⟩).mp e)
  let z := y ^ (orderOf y / p)
  have hz : orderOf z = p := orderOf_pow_orderOf_div (orderOf_pos y).ne' (hQ.dvd_orderOf ne)
  let C := Subgroup.zpowers z
  have sizeC : Nat.card C = p := (Nat.card_zpowers z).trans hz
  let L := C.comap (QuotientGroup.mk' B)
  have indexL : L.index = C.index :=
    C.index_comap_of_surjective (QuotientGroup.mk'_surjective B)
  have sizeL : Nat.card L = p^(k+1) := by
    apply Nat.eq_of_mul_eq_mul_left L.index_pos
    calc
      _ = Nat.card N := L.index_mul_card
      _ = Nat.card (N ⧸ B) * Nat.card B := B.index_mul_card.symm
      _ = L.index * p^(k+1) := by
        rw [← C.index_mul_card, indexL, sizeC, sizeB, pow_succ', mul_assoc]
  let K := L.map N.subtype
  have sizeK : Nat.card K = p^(k+1) := (Subgroup.card_subtype N L).trans sizeL
  have lower : H ≤ K := by
    intro g hg
    let a : N := ⟨g,grow.le hg⟩
    refine ⟨a, ?_, rfl⟩
    change QuotientGroup.mk' B a ∈ C
    rw [show QuotientGroup.mk' B a = 1 from (QuotientGroup.eq_one_iff (N := B) a).mpr hg]
    exact C.one_mem
  have upper : K ≤ N := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  refine ⟨K, lt_of_le_of_ne lower ?_, Subgroup.normal_subgroupOf_of_le_normalizer upper, sizeK⟩
  intro e
  rw [e, sizeK] at hH
  exact (pow_lt_pow_right₀ hp (Nat.lt_succ_self k)).ne hH.symm

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Up
