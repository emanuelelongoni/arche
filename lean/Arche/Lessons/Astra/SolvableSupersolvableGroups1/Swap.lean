import Mathlib
import Arche.Lessons.Solvable.SupersolvableChiefFactors

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Swap

open Subgroup Arche.Lessons.Solvable.SupersolvableChiefFactors

theorem swap {G : Type*} [Group G] {p q : ℕ} (A B C : Subgroup G) [A.Normal] [C.Normal]
    (hCB : C ≤ B) (hBA : B ≤ A) (hqA : B.relIndex A = q) (hpB : C.relIndex B = p)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    ∃ D : Subgroup G, D.Normal ∧ C ≤ D ∧ D ≤ A ∧ D.relIndex A = p ∧ C.relIndex D = q := by
  let π := QuotientGroup.mk' C
  let X := A.map π
  have xn : X.Normal := (show A.Normal from inferInstance).map π (QuotientGroup.mk'_surjective C)
  have size : C.relIndex A = p*q := by
    rw [← relIndex_mul_relIndex C B A hCB hBA,hpB,hqA]
  have card : Nat.card X = p*q := (relIndex_eq_card_map C A).symm.trans size
  have : Finite X := Nat.finite_of_card_ne_zero (card ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := X) q (card ▸ dvd_mul_left q p)
  let Q := zpowers x
  have hQ : Nat.card Q = q := (Nat.card_zpowers x).trans hx
  have idx : Q.index = p := by
    have e := Q.index_mul_card
    rw [card,hQ] at e
    exact Nat.mul_right_cancel hq.pos e
  have smallest : (p*q).minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) ?_
    have prime := Nat.minFac_prime (n := p*q) (fun h => hp.ne_one (Nat.eq_one_of_mul_eq_one_right h))
    rcases prime.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq prime hp).mp h).ge
    · exact lt.le.trans ((Nat.prime_dvd_prime_iff_eq prime hq).mp h).ge
  have normal : Q.Normal := normal_of_index_eq_minFac_card (by rw [idx,card,smallest])
  have isq : IsPGroup q Q := IsPGroup.of_card (n := 1) (by rw [hQ,pow_one])
  have nd : ¬q ∣ Q.index := by rw [idx]; exact Nat.not_dvd_of_pos_of_lt hp.pos lt
  have char : Q.Characteristic := (isq.toSylow nd).characteristic_of_normal normal
  let Y := Q.map X.subtype
  have yn : Y.Normal := inferInstance
  let D := Y.comap π
  have low : C ≤ D := by
    have e : π.ker = C := QuotientGroup.ker_mk' C
    exact e ▸ ker_le_comap π Y
  have high : D ≤ A := by
    have le : Y ≤ X := map_subtype_le Q
    have h := Subgroup.comap_mono (f := π) le
    change D ≤ (A.map π).comap π at h
    rw [comap_map_eq, show π.ker = C from QuotientGroup.ker_mk' C,
      sup_eq_left.mpr (hCB.trans hBA)] at h
    exact h
  have order : C.relIndex D = q := by
    rw [relIndex_eq_card_map]
    change Nat.card ((Y.comap π).map π) = q
    rw [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)]
    exact (card_map_of_injective X.subtype_injective).trans hQ
  refine ⟨D,yn.comap π,low,high,?_,order⟩
  apply Nat.mul_left_cancel hq.pos
  rw [← order,relIndex_mul_relIndex C D A low high,order,size,mul_comm]

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Swap
