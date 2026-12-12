import Mathlib

namespace Arche.Lessons.Cosets.Statements.DoubleCosetCounting

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private abbrev DoubleClasses (H K : Subgroup G) := DoubleCoset.Quotient (H : Set G) (K : Set G)

private def toDoubleClass (H K : Subgroup G) : (G ⧸ K) → DoubleClasses H K :=
  Quotient.lift (DoubleCoset.mk H K) fun a b hab => by
    have mem : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    exact DoubleCoset.eq.mpr ⟨1, H.one_mem, a⁻¹ * b, mem, by simp⟩

private abbrev intersection (H K : Subgroup G) (x : G) : Subgroup G :=
  H ⊓ K.map (MulAut.conj x).toMonoidHom

private theorem sameLeftCoset (H K : Subgroup G) (x : G) (a b : H) :
    (QuotientGroup.mk ((a : G) * x) : G ⧸ K) = QuotientGroup.mk ((b : G) * x) ↔
      a⁻¹ * b ∈ (intersection H K x).subgroupOf H := by
  rw [QuotientGroup.eq]
  change ((a : G) * x)⁻¹ * ((b : G) * x) ∈ K ↔
    (a : G)⁻¹ * (b : G) ∈ H ⊓ K.map (MulAut.conj x).toMonoidHom
  rw [mem_inf, and_iff_right (H.mul_mem (H.inv_mem a.property) b.property)]
  rw [mem_map_equiv]
  simp [MulAut.conj_symm_apply, mul_assoc]

private noncomputable def fibreEquiv (H K : Subgroup G) (x : G) (d : DoubleClasses H K)
    (hx : DoubleCoset.mk H K x = d) :
    (H ⧸ (intersection H K x).subgroupOf H) ≃ {q : G ⧸ K // toDoubleClass H K q = d} := by
  let f : (H ⧸ (intersection H K x).subgroupOf H) → {q : G ⧸ K // toDoubleClass H K q = d} :=
    Quotient.lift (fun a : H => ⟨QuotientGroup.mk ((a : G) * x), DoubleCoset.mk_mem_mul a x |>.trans hx⟩)
      fun a b hab => Subtype.ext ((sameLeftCoset H K x a b).mpr (QuotientGroup.leftRel_apply.mp hab))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b (fun u v h => QuotientGroup.eq.mpr ?_)
    exact (sameLeftCoset H K x u v).mp (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change DoubleCoset.mk H K g = d at hq
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.mp (hx.trans hq.symm)
    refine ⟨QuotientGroup.mk (⟨a, ha⟩ : H), Subtype.ext (QuotientGroup.eq.mpr ?_)⟩
    convert hb using 1
    group

/-- Source: grp.cosets.double-coset-counting. -/
theorem doubleCosetCounting (H K : Subgroup G)
    (rep : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hrep : ∀ d, DoubleCoset.mk H K (rep d) = d) :
    (Finite G → Nat.card G =
      ∑ᶠ d, Nat.card H * Nat.card K / Nat.card (H ⊓ K.map (MulAut.conj (rep d)).toMonoidHom : Subgroup G)) ∧
    (K.FiniteIndex → K.index =
      ∑ᶠ d, ((H ⊓ K.map (MulAut.conj (rep d)).toMonoidHom).subgroupOf H).index) := by
  have count (finiteK : K.FiniteIndex) : K.index =
      ∑ᶠ d, ((intersection H K (rep d)).subgroupOf H).index := by
    let _ := finiteK
    let _ : Finite (DoubleClasses H K) := Finite.of_surjective (toDoubleClass H K) (by
      intro d
      exact ⟨QuotientGroup.mk (rep d), hrep d⟩)
    let _ := Fintype.ofFinite (DoubleClasses H K)
    rw [finsum_eq_sum_of_fintype, index_eq_card,
      ← Nat.card_congr (Equiv.sigmaFiberEquiv (toDoubleClass H K)), Nat.card_sigma]
    exact Finset.sum_congr rfl fun d _ => Nat.card_congr (fibreEquiv H K (rep d) d (hrep d)).symm
  refine ⟨?_, count⟩
  intro finiteG
  let _ := finiteG
  rw [← K.index_mul_card, count inferInstance, finsum_mul]
  congr 1
  funext d
  let I := intersection H K (rep d)
  let J := I.subgroupOf H
  have card_eq : Nat.card J = Nat.card I :=
    Nat.card_congr (subgroupOfEquivOfLe (show I ≤ H from inf_le_left)).toEquiv
  change J.index * Nat.card K = Nat.card H * Nat.card K / Nat.card I
  rw [← J.index_mul_card, card_eq, mul_right_comm, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Cosets.Statements.DoubleCosetCounting
