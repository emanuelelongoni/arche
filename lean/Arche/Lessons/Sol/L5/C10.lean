import Arche.Lessons.Catalogue.Sylow.OrderSixtySylowNumbers
import Arche.Lessons.Catalogue.Sylow.OrderSixtySeveralSylowFive
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrder168
import Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups
import Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty
import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared
import Arche.Lessons.ModularRepresentations.FalseDegree
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Worked solutions: groups of order `60` and `168` -/

namespace Arche.Lessons.Sol.L5.C10

open Subgroup Equiv
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared (card2 card3 card5 six ten)
open Arche.Lessons.Catalogue.Sylow

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev A5 := alternatingGroup (Fin 5)

/-! ## Exercise 5 -/

lemma card_subgroups {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card {H : Subgroup G // Nat.card H = p} = Nat.card (Sylow p G) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun P : Sylow p G => ⟨P.toSubgroup, h P⟩) ⟨?_, ?_⟩)
  · intro P Q e
    exact Sylow.ext (congrArg Subtype.val e)
  · rintro ⟨H, hH⟩
    obtain ⟨P, hP⟩ := SharedS04.eqOfCard (p := p) (k := 1) (by simpa using h) H (by simpa using hH)
    exact ⟨P, Subtype.ext hP⟩

lemma ten_iso {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 60)
    (h10 : Nat.card (Sylow 3 G) = 10) : Nonempty (G ≃* A5) := by
  have sev := OrderSixtySeveralSylowFive.severalSylowFive.1 G hG
  by_cases hs : IsSimpleGroup G
  · exact sev.2.2.2 hs
  exfalso
  obtain ⟨H, cH, nH, -⟩ := sev.2.1 hs
  obtain ⟨T⟩ := Sylow.nonempty (p := 3) (G := G)
  have cT : Nat.card T.toSubgroup = 3 := card3 hG T
  have : IsCyclic H := isCyclic_of_prime_card (p := 5) cH
  have cAut : Nat.card (MulAut H) = 4 := by
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv H).toEquiv, cH, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  have triv : ∀ t ∈ T.toSubgroup, MulAut.conjNormal (H := H) t = 1 := by
    intro t ht
    have d3 : orderOf (MulAut.conjNormal (H := H) t) ∣ 3 := by
      refine (orderOf_map_dvd _ t).trans ?_
      rw [← cT]
      exact Subgroup.orderOf_dvd_natCard _ ht
    have d4 : orderOf (MulAut.conjNormal (H := H) t) ∣ 4 := cAut ▸ _root_.orderOf_dvd_natCard _
    have := Nat.dvd_gcd d3 d4
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 this)
  have HN : H ≤ normalizer (T.toSubgroup : Set G) := by
    intro x hx
    refine centralizer_le_normalizer _ (mem_centralizer_iff.2 fun t ht => ?_)
    have e := congrArg Subtype.val (DFunLike.congr_fun (triv t ht) ⟨x, hx⟩)
    rw [MulAut.conjNormal_apply] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have d5 : 5 ∣ Nat.card (normalizer (T.toSubgroup : Set G)) := cH ▸ card_dvd_of_le HN
  have d3 : 3 ∣ Nat.card (normalizer (T.toSubgroup : Set G)) :=
    (dvd_of_eq cT.symm).trans (card_dvd_of_le le_normalizer)
  have d15 : 15 ∣ Nat.card (normalizer (T.toSubgroup : Set G)) := by omega
  have m := normaliserCard T
  change Nat.card (Sylow 3 G) * Nat.card (normalizer (T.toSubgroup : Set G)) = Nat.card G at m
  rw [h10, hG] at m
  omega

lemma n3_iso {G H : Type*} [Group G] [Group H] [Finite G] (θ : G ≃* H) (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p G) = Nat.card (Sylow p H) :=
  OrderSixtySylowNumbers.sameNumber θ

/-- `x.grp.sylow.order-60-and-168.05.solution` -/
theorem solution05 :
    (∀ (G : Type*) [Group G], Nat.card G = 60 →
      Nat.card {H : Subgroup G // Nat.card H = 3} = 10 → Nonempty (G ≃* alternatingGroup (Fin 5))) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 60 →
      (Nonempty (G ≃* alternatingGroup (Fin 5)) ↔ Nat.card (Sylow 3 G) = 10) ∧
      (Nat.card (Sylow 3 G) = 10 ↔ Nat.card (Sylow 5 G) = 6)) ∧
    (Nat.card (Multiplicative (ZMod 60)) = 60 ∧
      Nat.card (Sylow 3 (Multiplicative (ZMod 60))) = 1) ∧
    (Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) = 60 ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 4) × Multiplicative (ZMod 5))) = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ hG h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    rw [card_subgroups 3 (card3 hG)] at h
    exact ten_iso hG h
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have fwd : Nonempty (G ≃* A5) → Nat.card (Sylow 3 G) = 10 := fun ⟨θ⟩ =>
      (n3_iso θ 3).trans SharedS04AlternatingFive.tenA5
    have iff1 : Nonempty (G ≃* A5) ↔ Nat.card (Sylow 3 G) = 10 := ⟨fwd, ten_iso hG⟩
    refine ⟨iff1, iff1.symm.trans ?_⟩
    have sev := OrderSixtySeveralSylowFive.severalSylowFive.1 G hG
    refine ⟨fun ⟨θ⟩ => (n3_iso θ 5).trans SharedS04AlternatingFive.sixA5, fun h => ?_⟩
    exact sev.2.2.2 (sev.2.2.1.2 h)
  · refine ⟨by simp, ?_⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := Multiplicative (ZMod 60))
    have := Sylow.unique_of_normal P inferInstance
    exact Nat.card_unique
  · have c : Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) = 60 := by
      rw [Nat.card_prod, nat_card_alternatingGroup]
      simp [Nat.factorial]
    refine ⟨c, ?_⟩
    have h := elementsOfOrder (p := 3) (G := alternatingGroup (Fin 4) × Multiplicative (ZMod 5))
      (card3 c)
    have e : {g : alternatingGroup (Fin 4) × Multiplicative (ZMod 5) | orderOf g = 3} =
        ↑(Finset.univ.filter fun g : alternatingGroup (Fin 4) × Multiplicative (ZMod 5) =>
          g ^ 3 = 1 ∧ g ≠ 1) := by
      ext g
      simp [orderOf_eq_prime_iff]
    rw [e, Set.ncard_coe_finset] at h
    have k : (Finset.univ.filter fun g : alternatingGroup (Fin 4) × Multiplicative (ZMod 5) =>
          g ^ 3 = 1 ∧ g ≠ 1).card = 8 := by decide +kernel
    omega

/-! ## Exercise 6 -/

lemma a5_orders : (∀ x : A5, x ^ 6 = 1 → x ^ 2 = 1 ∨ x ^ 3 = 1) ∧
    (∀ x : A5, x ^ 4 = 1 → x ^ 2 = 1) := by
  constructor <;> decide +kernel

/-- `x.grp.sylow.order-60-and-168.06.solution` -/
theorem solution06 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    (∃ H : Subgroup G, Nat.card H = 12) ∧
    (¬ ∃ H : Subgroup G, Nat.card H = 15) ∧
    (¬ ∃ H : Subgroup G, Nat.card H = 20) ∧
    (¬ ∃ g : G, orderOf g = 6) ∧
    (¬ ∃ g : G, orderOf g = 4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have st := OrderSixtySylowNumbers.byNormalisingAnIntersection G hG
  obtain ⟨θ⟩ := SharedS04AlternatingFive.isoA5 G hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := G)
    exact ⟨_, st.2.2.2.2 S⟩
  · rintro ⟨H, h⟩
    have m := H.card_mul_index
    rw [h, hG] at m
    exact (st.1 H).2.2 (by omega)
  · rintro ⟨H, h⟩
    have m := H.card_mul_index
    rw [h, hG] at m
    exact (st.1 H).2.1 (by omega)
  · rintro ⟨g, h⟩
    have o : orderOf (θ g) = 6 := (MulEquiv.orderOf_eq θ g).trans h
    rcases a5_orders.1 (θ g) (o ▸ pow_orderOf_eq_one _) with e | e
    all_goals
      have := orderOf_dvd_of_pow_eq_one e
      rw [o] at this
      omega
  · rintro ⟨g, h⟩
    have o : orderOf (θ g) = 4 := (MulEquiv.orderOf_eq θ g).trans h
    have := orderOf_dvd_of_pow_eq_one (a5_orders.2 (θ g) (o ▸ pow_orderOf_eq_one _))
    rw [o] at this
    omega

/-! ## Exercise 9 -/

/-- `x.grp.sylow.order-60-and-168.09.solution` -/
theorem solution09 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nat.card (Sylow 5 G) = 6 ∧
    {g : G | orderOf g = 5}.ncard = 24 ∧
    ((∀ S T : Sylow 2 G, S ≠ T → (S : Subgroup G) ⊓ T = ⊥) →
      Nat.card (Sylow 2 G) * 3 + 24 + 1 ≤ 60) ∧
    (Nat.card (Sylow 2 G) = 15 →
      ∃ S T : Sylow 2 G, S ≠ T ∧ Nat.card ((S : Subgroup G) ⊓ T : Subgroup G) = 2) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h24 : {g : G | orderOf g = 5}.ncard = 24 := by
    rw [elementsOfOrder (card5 hG), six hG]
  refine ⟨six hG, h24, fun h => ?_, fun fifteen => ?_⟩
  · let := Fintype.ofFinite G
    let := Fintype.ofFinite (Sylow 2 G)
    let A : Set G := {g | orderOf g ≠ 1 ∧ orderOf g ∣ 4}
    let B : Set G := {g | orderOf g = 5}
    have cB : B.ncard = 24 := h24
    let f : (Σ P : Sylow 2 G, {x : P // x ≠ 1}) → A := fun s => ⟨s.2.1,
      fun e => s.2.2 (Subtype.ext (orderOf_eq_one_iff.mp e)), by
        rw [Subgroup.orderOf_coe]
        exact (_root_.orderOf_dvd_natCard _).trans (dvd_of_eq (card2 hG s.1))⟩
    have inj : Function.Injective f := by
      rintro ⟨P, ⟨⟨x, hx⟩, hx1⟩⟩ ⟨Q, ⟨⟨y, hy⟩, hy1⟩⟩ e
      have e : x = y := congrArg Subtype.val e
      subst e
      have PQ : P = Q := by
        by_contra ne
        have m : x ∈ (P : Subgroup G) ⊓ Q := ⟨hx, hy⟩
        rw [h P Q ne, mem_bot] at m
        exact hx1 (Subtype.ext m)
      subst PQ
      rfl
    have each : ∀ P : Sylow 2 G, Nat.card {x : P // x ≠ 1} = 3 := by
      intro P
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card]
      exact congrArg (· - 1) (card2 hG P)
    have cA := Nat.card_le_card_of_injective f inj
    rw [Nat.card_coe_set_eq, Nat.card_sigma, Finset.sum_congr rfl fun P _ => each P,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul] at cA
    have d : Disjoint A B := Set.disjoint_left.2 fun g (h : _ ∧ orderOf g ∣ 4) (h' : orderOf g = 5) => by
      rw [h'] at h; exact absurd h.2 (by decide)
    have d1 : Disjoint (A ∪ B) {1} := by
      rw [Set.disjoint_singleton_right]
      rintro (h | h)
      · exact h.1 orderOf_one
      · have h : orderOf (1 : G) = 5 := h
        rw [orderOf_one] at h; omega
    have u := Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _)
    rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), cB, Set.ncard_singleton] at u
    have le := Set.ncard_le_card (A ∪ B ∪ {1})
    rw [hG] at le
    omega
  · obtain ⟨S, T, ne, hD⟩ := SimpleOfOrderSixty.overlap hG fifteen
    refine ⟨S, T, ne, ?_⟩
    have cS : Nat.card (S : Subgroup G) = 4 := card2 hG S
    have cT : Nat.card (T : Subgroup G) = 4 := card2 hG T
    have d : Nat.card ((S : Subgroup G) ⊓ T : Subgroup G) ∣ 4 := cS ▸ card_dvd_of_le inf_le_left
    have key : ∀ k ∈ List.range 5, k ∣ 4 → k = 1 ∨ k = 2 ∨ k = 4 := by decide
    rcases key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d; omega)) d with h | h | h
    · exact absurd (card_eq_one.1 h) hD
    · exact h
    · have eS := eq_of_le_of_card_ge (inf_le_left : (S : Subgroup G) ⊓ T ≤ S) (by rw [h, cS])
      have eT := eq_of_le_of_card_ge (inf_le_right : (S : Subgroup G) ⊓ T ≤ T) (by rw [h, cT])
      exact absurd (Sylow.ext (eS.symm.trans eT)) ne

/-! ## Exercise 10 -/

/-- `x.grp.sylow.order-60-and-168.10.solution` -/
theorem solution10 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nat.card {H : Subgroup G // Nat.card H = 12} = 5 ∧
    (∀ H K : Subgroup G, Nat.card H = 12 → Nat.card K = 12 →
      ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) ∧
    (∀ H : Subgroup G, Nat.card H = 12 → Nonempty (H ≃* alternatingGroup (Fin 4))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have st := OrderSixtySylowNumbers.byNormalisingAnIntersection G hG
  have key : ∀ H : Subgroup G, Nat.card H = 12 →
      Nonempty (H ≃* alternatingGroup (Fin 4)) ∧ Nat.card (Sylow 2 H) = 1 ∧
      ∃ P : Sylow 2 G, H = normalizer (P : Set G) := by
    intro H hH
    have t := OrderTwelve.byFourSylows H hH
    have n3 : Nat.card (Sylow 3 H) ≠ 1 := by
      intro one
      obtain ⟨R⟩ := Sylow.nonempty (p := 3) (G := H)
      have nR := normalOfOne one R
      let T := R.toSubgroup.map H.subtype
      have cT : Nat.card T = 3 :=
        (card_map_of_injective H.subtype_injective).trans (OrderTwelve.card3 hH R)
      have HT : H ≤ normalizer (T : Set G) := by
        have h := le_normalizer_map (H := R.toSubgroup) H.subtype
        rw [normalizer_eq_top_iff.mpr nR, ← MonoidHom.range_eq_map, range_subtype] at h
        exact h
      obtain ⟨P, hP⟩ := SharedS04.eqOfCard (p := 3) (k := 1) (G := G) (by simpa using card3 hG) T
        (by simpa using cT)
      have le := card_le_of_le (show H ≤ normalizer (P : Set G) from by
        rw [show (P : Set G) = (T : Set G) from congrArg SetLike.coe hP]; exact HT)
      rw [st.2.2.2.1 P, hH] at le
      omega
    have n2 : Nat.card (Sylow 2 H) = 1 := t.1.resolve_right n3
    obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := H)
    have nS := normalOfOne n2 S
    have cS : Nat.card S.toSubgroup = 4 := by
      simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [hH]; rfl) (by decide) S
    let U := S.toSubgroup.map H.subtype
    have cU : Nat.card U = 4 := (card_map_of_injective H.subtype_injective).trans cS
    have HU : H ≤ normalizer (U : Set G) := by
      have h := le_normalizer_map (H := S.toSubgroup) H.subtype
      rw [normalizer_eq_top_iff.mpr nS, ← MonoidHom.range_eq_map, range_subtype] at h
      exact h
    obtain ⟨P, hP⟩ := SharedS04.eqOfCard (p := 2) (k := 2) (G := G) (by simpa using card2 hG) U
      (by simpa using cU)
    refine ⟨(t.2 n3).2.2.2, n2, P, eq_of_le_of_card_ge ?_ ?_⟩
    · rw [show (P : Set G) = (U : Set G) from congrArg SetLike.coe hP]; exact HU
    · rw [st.2.2.2.2 P, hH]
  refine ⟨?_, ?_, fun H hH => (key H hH).1⟩
  · rw [← st.2.1.2.2]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun P : Sylow 2 G =>
      (⟨normalizer (P : Set G), st.2.2.2.2 P⟩ : {H : Subgroup G // Nat.card H = 12})) ⟨?_, ?_⟩)
    · intro P Q e
      have e : normalizer (P : Set G) = normalizer (Q : Set G) := congrArg Subtype.val e
      have hP : P.toSubgroup ≤ normalizer (P : Set G) := le_normalizer
      have hQ : Q.toSubgroup ≤ normalizer (P : Set G) := e ▸ le_normalizer
      have n2 := (key _ (st.2.2.2.2 P)).2.1
      have := (Nat.card_eq_one_iff_unique.mp n2).1
      exact Sylow.subtype_injective (Subsingleton.elim (P.subtype hP) (Q.subtype hQ))
    · rintro ⟨H, hH⟩
      obtain ⟨P, hP⟩ := (key H hH).2.2
      exact ⟨P, Subtype.ext hP.symm⟩
  · intro H K hH hK
    obtain ⟨P, hP⟩ := (key H hH).2.2
    obtain ⟨Q, hQ⟩ := (key K hK).2.2
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    refine ⟨g, ?_⟩
    have e : Q.toSubgroup = P.toSubgroup.map (MulAut.conj g).toMonoidHom := by rw [← hg]; rfl
    rw [hP, hQ]
    refine (map_equiv_normalizer_eq P.toSubgroup (MulAut.conj g)).trans ?_
    exact congrArg (fun L : Subgroup G => normalizer (L : Set G)) e.symm

/-! ## Exercise 11 -/

/-- `x.grp.sylow.order-60-and-168.11.solution` -/
theorem solution11 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 360) :
    Nat.card (Sylow 5 G) = 36 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have c5 : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 72) (by rw [hG]; rfl) (by decide) P
  have several := severalOfSimple (G := G) (p := 5) (hG ▸ by decide) fun P e => by
    rw [c5 P, hG] at e; omega
  have dvd : Nat.card (Sylow 5 G) ∣ 72 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
    have i : (P : Subgroup G).index = 72 := by
      have h := (P : Subgroup G).card_mul_index
      rw [show Nat.card (P : Subgroup G) = 5 from c5 P, hG] at h
      omega
    exact i ▸ P.card_dvd_index
  have key : ∀ k ∈ List.range 73, k ∣ 72 → k % 5 = 1 → 1 < k → k = 6 ∨ k = 36 := by decide
  rcases key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) dvd; omega)) dvd
    (allowed (p := 5) (G := G)).2 several with h6 | h
  swap
  · exact h
  exfalso
  have nonab : ∃ a b : G, a * b ≠ b * a := by
    by_contra! h
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
    have n : (P : Subgroup G).Normal := ⟨fun x hx g => by rwa [h g x, mul_inv_cancel_right]⟩
    rcases n.eq_bot_or_eq_top with e | e
    · have := c5 P
      change Nat.card (P : Subgroup G) = 5 at this
      rw [e, card_bot] at this; omega
    · have := c5 P
      change Nat.card (P : Subgroup G) = 5 at this
      rw [e, card_top, hG] at this; omega
  have act := (SimpleInAlternating.signOfTheAction nonab).2.1 5 (by decide) (by omega)
  rw [h6] at act
  obtain ⟨φ, hφ, -⟩ := act.2.2.1 act.2.1.some
  have cA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have θ : G ≃* alternatingGroup (Fin 6) := MulEquiv.ofBijective φ
    ((Nat.bijective_iff_injective_and_card φ).2 ⟨hφ, by rw [hG, cA]⟩)
  have c5' : ∀ P : Sylow 5 (alternatingGroup (Fin 6)), Nat.card P = 5 := fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 72) (by rw [cA]; rfl) (by decide) P
  have h := elementsOfOrder (p := 5) (G := alternatingGroup (Fin 6)) c5'
  have e : {g : alternatingGroup (Fin 6) | orderOf g = 5} =
      ↑(Finset.univ.filter fun g : alternatingGroup (Fin 6) => g ^ 5 = 1 ∧ g ≠ 1) := by
    ext g
    simp [orderOf_eq_prime_iff]
  rw [e, Set.ncard_coe_finset] at h
  have k : (Finset.univ.filter fun g : alternatingGroup (Fin 6) => g ^ 5 = 1 ∧ g ≠ 1).card
      = 144 := by
    set_option maxRecDepth 20000 in decide +kernel
  have n := n3_iso θ 5
  omega

/-! ## Exercise 13 -/

abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)
abbrev L3 := GL (Fin 3) (ZMod 2)

def A : L3 := Matrix.GeneralLinearGroup.mkOfDetNeZero
  (!![0, 0, 1; 1, 0, 1; 0, 1, 0] : Mat) (by decide)
def B : L3 := Matrix.GeneralLinearGroup.mkOfDetNeZero
  (!![1, 0, 0; 0, 0, 1; 0, 1, 1] : Mat) (by decide)

/-- The non-zero vector with number `i + 1 = x₁ + 2 x₂ + 4 x₃`. -/
def vec (i : Fin 7) : Fin 3 → ZMod 2 := fun j => if (i.val + 1).testBit j.val then 1 else 0

lemma vec_number : ∀ i : Fin 7, (vec i 0).val + 2 * (vec i 1).val + 4 * (vec i 2).val = i.val + 1 := by
  decide

lemma A7 : A ^ 7 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val]; decide +kernel
lemma B3 : B ^ 3 = 1 := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val]; decide +kernel
lemma A1 : A ≠ 1 := fun h => absurd (congrArg Units.val h) (by decide +kernel)
lemma B1 : B ≠ 1 := fun h => absurd (congrArg Units.val h) (by decide +kernel)
lemma oA : orderOf A = 7 := orderOf_eq_prime A7 A1
lemma oB : orderOf B = 3 := orderOf_eq_prime B3 B1
lemma BAB : B * A * B⁻¹ = A ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
  decide +kernel
lemma BA_ne : B * A * B⁻¹ ≠ A := by
  rw [BAB]
  intro h
  rw [pow_two] at h
  exact A1 (mul_right_cancel (b := A) (by rw [one_mul]; exact h))

lemma card_AB : Nat.card (Subgroup.closure {A, B} : Subgroup L3) = 21 := by
  let x : (Subgroup.closure {A, B} : Subgroup L3) := ⟨A, subset_closure (Or.inl rfl)⟩
  let y : (Subgroup.closure {A, B} : Subgroup L3) := ⟨B, subset_closure (Or.inr rfl)⟩
  have gen : Subgroup.closure {x, y} = ⊤ := by
    refine Eq.trans (congrArg Subgroup.closure ?_)
      (Subgroup.closure_closure_coe_preimage (k := {A, B}))
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, x, y, Subtype.ext_iff]
    exact Iff.rfl
  have ox : orderOf x = 7 := (Subgroup.orderOf_mk A _).trans oA
  have oy : orderOf y = 3 := (Subgroup.orderOf_mk B _).trans oB
  have h : y * x * y⁻¹ = x ^ 2 := Subtype.ext BAB
  rw [← Nat.card_congr (Equiv.ofBijective _ (SimpleOfOrder168.el_bijective ox oy h gen))]
  simp

def permA : Perm (Fin 7) := c[0, 1, 3, 2, 5, 6, 4]
def permB : Perm (Fin 7) := c[1, 3, 5] * c[2, 4, 6]

/-- `x.grp.sylow.order-60-and-168.13.solution`. The points `0, …, 6` of `Fin 7` stand for the
numbers `1, …, 7`. -/
theorem solution13 :
    (∀ i, (A : Mat).mulVec (vec i) = vec (permA i)) ∧
    (∀ i, (B : Mat).mulVec (vec i) = vec (permB i)) ∧
    (∀ i, ((B * A * B⁻¹ : L3) : Mat).mulVec (vec i) = vec (c[0, 3, 5, 4, 1, 2, 6] i)) ∧
    (∀ i, ((A ^ 2 : L3) : Mat).mulVec (vec i) = vec (c[0, 3, 5, 4, 1, 2, 6] i)) ∧
    permB * permA * permB⁻¹ = c[0, 3, 5, 4, 1, 2, 6] ∧
    permA ^ 2 = c[0, 3, 5, 4, 1, 2, 6] ∧
    B * A * B⁻¹ = A ^ 2 ∧
    orderOf A = 7 ∧ orderOf B = 3 ∧
    zpowers A ⊓ zpowers B = ⊥ ∧
    ((Subgroup.closure {A, B} : Subgroup L3) : Set L3) =
      {g | ∃ a ∈ zpowers A, ∃ b ∈ zpowers B, a * b = g} ∧
    Nat.card (Subgroup.closure {A, B} : Subgroup L3) = 21 ∧
    (¬ ∀ g ∈ Subgroup.closure {A, B}, ∀ h ∈ Subgroup.closure {A, B}, g * h = h * g) ∧
    normalizer (zpowers A : Set L3) = Subgroup.closure {A, B} := by
  have : IsSimpleGroup L3 := Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared.simple3
  have cG : Nat.card L3 = 168 := Arche.Lessons.SmallSimple.OneSixtyEight.card_GL3
  have disj : zpowers A ⊓ zpowers B = ⊥ := by
    refine disjoint_iff.1 (disjoint_of_coprime_natCard ?_)
    rw [Nat.card_zpowers, Nat.card_zpowers, oA, oB]
    decide
  have AH : A ∈ Subgroup.closure {A, B} := subset_closure (Or.inl rfl)
  have BH : B ∈ Subgroup.closure {A, B} := subset_closure (Or.inr rfl)
  have prod : ((Subgroup.closure {A, B} : Subgroup L3) : Set L3) =
      {g | ∃ a ∈ zpowers A, ∃ b ∈ zpowers B, a * b = g} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro g ⟨a, ha, b, hb, rfl⟩
      exact mul_mem (zpowers_le.2 AH ha) (zpowers_le.2 BH hb)
    · have inj : Function.Injective (fun p : zpowers A × zpowers B =>
          (⟨p.1 * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩ :
            ({g | ∃ a ∈ zpowers A, ∃ b ∈ zpowers B, a * b = g} : Set L3))) := by
        intro p q e
        exact mul_injective_of_disjoint (disjoint_iff.2 disj) (congrArg Subtype.val e)
      have le := Nat.card_le_card_of_injective _ inj
      rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, oA, oB, Nat.card_coe_set_eq] at le
      rw [← Nat.card_coe_set_eq]
      change Nat.card (Subgroup.closure {A, B} : Subgroup L3) ≤ _
      rw [card_AB]
      exact le
  have norm : normalizer (zpowers A : Set L3) = Subgroup.closure {A, B} := by
    obtain ⟨P, hP⟩ := SharedS04.eqOfCard (p := 7) (k := 1) (G := L3)
      (fun P => by
        simpa using sylowCard (p := 7) (n := 1) (m := 24) (by rw [cG]; rfl) (by decide) P)
      (zpowers A) (by rw [Nat.card_zpowers, oA]; rfl)
    have cN := (SimpleOfOrder168.factorialsAndEightPoints L3 cG P).2.1.2.1
    rw [show ((P : Subgroup L3) : Set L3) = (zpowers A : Set L3) from
      congrArg SetLike.coe hP] at cN
    symm
    refine eq_of_le_of_card_ge ((closure_le _).2 ?_) (by rw [cN, card_AB])
    rintro g (rfl | rfl)
    · exact le_normalizer (mem_zpowers _)
    · have h7 : Nat.card (zpowers A) = 7 := by rw [Nat.card_zpowers, oA]
      have le : (zpowers A).map (MulAut.conj B).toMonoidHom ≤ zpowers A := by
        rw [MonoidHom.map_zpowers, zpowers_le]
        change B * A * B⁻¹ ∈ zpowers A
        rw [BAB]; exact pow_mem (mem_zpowers _) 2
      have eq := eq_of_le_of_card_ge le
        (card_map_of_injective (MulAut.conj B).injective).ge
      refine mem_normalizer_iff.2 fun k => ⟨fun hk => le ⟨k, hk, rfl⟩, fun hk => ?_⟩
      change B * k * B⁻¹ ∈ zpowers A at hk
      rw [← eq] at hk
      obtain ⟨j, hj, e⟩ := hk
      have : j = k := (MulAut.conj B).injective e
      exact this ▸ hj
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, BAB,
    oA, oB, disj, prod, card_AB, fun h => ?_, norm⟩
  · rw [BAB, pow_two, Units.val_mul]; decide +kernel
  · rw [pow_two, Units.val_mul]; decide +kernel
  · exact BA_ne (by rw [h B BH A AH, mul_inv_cancel_right])

/-! ## Exercise 8 -/

/-- `x.grp.sylow.order-60-and-168.08.solution` -/
theorem solution08 :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 168 → ∀ P : Sylow 7 G,
      Nat.card (Sylow 7 G) = 8 ∧
      Nat.card (normalizer ((P : Subgroup G) : Set G)) = 21 ∧
      (¬ ∀ g h : normalizer ((P : Subgroup G) : Set G), g * h = h * g) ∧
      ∃ f : G →* Perm (Fin 8), Function.Injective f ∧ f.range ≤ alternatingGroup (Fin 8)) ∧
    (∀ σ : Perm (Fin 8), orderOf σ ≠ 21) ∧
    (alternatingGroup (Fin 8)).index = 2 ∧
    (∃ H : Type, ∃ _ : CommGroup H, Nat.card H = 21 ∧ IsCyclic H) ∧
    (∃ H : Type, ∃ _ : Group H, Nat.card H = 21 ∧ ¬ ∀ g h : H, g * h = h * g) := by
  refine ⟨?_, fun σ => SimpleOfOrder168.no_order_21 (Fintype.card_fin 8) σ,
    alternatingGroup.index_eq_two, ⟨Multiplicative (ZMod 21), inferInstance, by simp,
      inferInstance⟩, ⟨(Subgroup.closure {A, B} : Subgroup L3), inferInstance, card_AB, fun h => ?_⟩⟩
  · intro G _ _ hG P
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have t := SimpleOfOrder168.factorialsAndEightPoints G hG P
    have n7 := t.2.1.1
    refine ⟨n7, t.2.1.2.1, t.2.2.1.1, ?_⟩
    have nonab : ∃ a b : G, a * b ≠ b * a := by
      by_contra! h
      exact t.2.2.1.1 fun x y => Subtype.ext (h x y)
    have act := (SimpleInAlternating.signOfTheAction nonab).2.1 7 (by decide) (by omega)
    rw [n7] at act
    obtain ⟨φ, hφ, -⟩ := act.2.2.1 act.2.1.some
    refine ⟨(alternatingGroup (Fin 8)).subtype.comp φ, Subtype.val_injective.comp hφ, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (φ g).2
  · exact BA_ne (by
      have := congrArg Subtype.val (h ⟨B, subset_closure (Or.inr rfl)⟩ ⟨A, subset_closure (Or.inl rfl)⟩)
      change B * A = A * B at this
      rw [this, mul_inv_cancel_right])

/-! ## Exercise 14 -/

/-- `x.grp.sylow.order-60-and-168.14.solution` -/
theorem solution14 :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 168 →
      (¬ ∃ g : G, orderOf g = 14) ∧ (¬ ∃ H : Subgroup G, Nat.card H = 56) ∧
      (¬ ∃ H : Subgroup G, Nat.card H = 42) ∧ {g : G | orderOf g = 7}.ncard = 48 ∧
      Nat.card (Sylow 7 G) = 8) ∧
    (∃ G : Type, ∃ _ : Group G, IsSimpleGroup G ∧ Nat.card G = 168 ∧
      ∃ H : Subgroup G, Nat.card H = 24) := by
  constructor
  · intro G _ _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨P⟩ := Sylow.nonempty (p := 7) (G := G)
    have t := SimpleOfOrder168.factorialsAndEightPoints G hG P
    refine ⟨fun ⟨g, h⟩ => (t.2.2.1.2.2.2 g).1 h, ?_, ?_, t.2.1.2.2, t.2.1.1⟩
    · rintro ⟨H, h⟩
      have m := H.card_mul_index
      rw [h, hG] at m
      have i : H.index = 3 := by omega
      exact t.1 H (by omega)
    · rintro ⟨H, h⟩
      have m := H.card_mul_index
      rw [h, hG] at m
      have i : H.index = 4 := by omega
      exact t.1 H (by omega)
  · have cG : Nat.card L3 = 168 := Arche.Lessons.SmallSimple.OneSixtyEight.card_GL3
    refine ⟨L3, inferInstance,
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared.simple3, cG, ?_⟩
    let act : MulAction L3 (Fin 3 → ZMod 2) :=
      { smul := fun g v => (g : Mat).mulVec v
        one_smul := fun v => by
          change (1 : Mat).mulVec v = v
          rw [Matrix.one_mulVec]
        mul_smul := fun g h v => by
          change ((g : Mat) * (h : Mat)).mulVec v = (g : Mat).mulVec ((h : Mat).mulVec v)
          rw [Matrix.mulVec_mulVec] }
    have orbit : MulAction.orbit L3 (vec 0) = Set.range vec := by
      ext v
      constructor
      · rintro ⟨g, rfl⟩
        change (g : Mat).mulVec (vec 0) ∈ Set.range vec
        have key : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → ∃ i, vec i = w := by decide
        refine key _ fun h => ?_
        have := congrArg ((g⁻¹ : L3) : Mat).mulVec h
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact absurd this (by decide)
      · rintro ⟨i, rfl⟩
        have key : ∀ i : Fin 7, ∃ n : Fin 7,
            ((!![0, 0, 1; 1, 0, 1; 0, 1, 0] : Mat) ^ n.val).mulVec (vec 0) = vec i := by
          decide +kernel
        obtain ⟨n, hn⟩ := key i
        refine ⟨A ^ n.val, ?_⟩
        change ((A ^ n.val : L3) : Mat).mulVec (vec 0) = vec i
        rw [Units.val_pow_eq_pow_val]
        exact hn
    refine ⟨MulAction.stabilizer L3 (vec 0), ?_⟩
    have inj : Function.Injective vec := by decide
    have c : (MulAction.stabilizer L3 (vec 0)).index = 7 := by
      rw [MulAction.index_stabilizer, orbit, ← Nat.card_coe_set_eq,
        Nat.card_range_of_injective inj, Nat.card_fin]
    have m := (MulAction.stabilizer L3 (vec 0)).card_mul_index
    rw [c, cG] at m
    omega

/-! ## Exercise 12 -/

/-- A permutation group on at least three points has trivial centre. -/
lemma center_perm {α : Type*} [Fintype α] [DecidableEq α] (h : 2 < Fintype.card α) :
    center (Perm α) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Equiv.ext fun a => ?_
  rw [Perm.one_apply]
  by_contra ne
  obtain ⟨c, ca, cx⟩ : ∃ c, c ≠ a ∧ c ≠ x a := by
    by_contra! all
    have : (Finset.univ : Finset α) ⊆ {a, x a} := fun c _ => by
      by_cases hc : c = a
      · simp [hc]
      · simp [all c hc]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  have e := Equiv.congr_fun (mem_center_iff.1 hx (swap (x a) c)) a
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne (Ne.symm ne) (Ne.symm ca)] at e
  exact cx e

section Twelve
variable {G : Type*} [Group G]

/-- The kernel of the conjugation action on the Sylow `5`-subgroups. -/
abbrev K5 (G : Type*) [Group G] : Subgroup G := (MulAction.toPermHom G (Sylow 5 G)).ker

lemma mem_K5 {g : G} : g ∈ K5 G ↔ ∀ P : Sylow 5 G, g ∈ normalizer (P : Set G) := by
  rw [K5, MonoidHom.mem_ker]
  constructor
  · intro h P
    exact Sylow.smul_eq_iff_mem_normalizer.1 (Equiv.congr_fun h P)
  · intro h
    ext1 P
    exact Sylow.smul_eq_iff_mem_normalizer.2 (h P)

variable [Finite G]

lemma sylow5_card (hG : Nat.card G = 120) (P : Sylow 5 G) : Nat.card P = 5 := by
  simpa using sylowCard (p := 5) (n := 1) (m := 24) (by rw [hG]; rfl) (by decide) P

lemma norm20 (hG : Nat.card G = 120) (h6 : Nat.card (Sylow 5 G) = 6) (P : Sylow 5 G) :
    Nat.card (normalizer (P : Set G)) = 20 := by
  have h := normaliserCard P
  rw [h6, hG] at h
  omega

lemma K_dvd4 (hG : Nat.card G = 120) (h6 : Nat.card (Sylow 5 G) = 6) :
    Nat.card (K5 G) ∣ 4 := by
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
  have KN : ∀ R : Sylow 5 G, K5 G ≤ normalizer (R : Set G) := fun R g hg => mem_K5.1 hg R
  have d20 : Nat.card (K5 G) ∣ 20 := norm20 hG h6 P ▸ card_dvd_of_le (KN P)
  have n5 : ¬ 5 ∣ Nat.card (K5 G) := by
    intro h5
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K5 G) 5 h5
    obtain ⟨Q, hQ⟩ := SharedS04.eqOfCard (p := 5) (k := 1) (G := G)
      (by simpa using sylow5_card hG) (zpowers (x : G))
      (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]; rfl)
    have QK : Q.toSubgroup ≤ K5 G := by rw [hQ, zpowers_le]; exact x.2
    have all : ∀ R : Sylow 5 G, R.toSubgroup ≤ K5 G := by
      intro R
      obtain ⟨g, rfl⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy Q R
      intro y hy
      rw [Sylow.coe_subgroup_smul] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      exact (inferInstance : (K5 G).Normal).conj_mem q (QK hq) g
    have one : ∀ R : Sylow 5 G, R = P := by
      intro R
      have hR : R.toSubgroup ≤ normalizer (P : Set G) := (all R).trans (KN P)
      have hP : P.toSubgroup ≤ normalizer (P : Set G) := le_normalizer
      have : (P.subtype hP).toSubgroup.Normal := by
        change (P.toSubgroup.subgroupOf (normalizer (P.toSubgroup : Set G))).Normal
        exact normal_in_normalizer
      have := Sylow.unique_of_normal (P.subtype hP) this
      exact Sylow.subtype_injective (Subsingleton.elim (R.subtype hR) (P.subtype hP))
    have : Subsingleton (Sylow 5 G) := ⟨fun a b => (one a).trans (one b).symm⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have key : ∀ k ∈ List.range 21, k ∣ 20 → ¬ 5 ∣ k → k ∣ 4 := by decide
  exact key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d20; omega)) d20 n5

lemma quotient_count (hG : Nat.card G = 120) (N : Subgroup G) [N.Normal] (hN : Nat.card N ∣ 4) :
    Nat.card (Sylow 5 (G ⧸ N)) = Nat.card (Sylow 5 G) := by
  have onto : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  refine (Nat.card_congr (Equiv.ofBijective (Sylow.mapSurjective onto)
    ⟨fun P Q h => ?_, Sylow.mapSurjective_surjective onto 5⟩)).symm
  have e : P.toSubgroup.map (QuotientGroup.mk' N) = Q.toSubgroup.map (QuotientGroup.mk' N) :=
    congrArg Sylow.toSubgroup h
  have e' := congrArg (comap (QuotientGroup.mk' N)) e
  rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at e'
  have PH : P.toSubgroup ≤ P.toSubgroup ⊔ N := le_sup_left
  have QH : Q.toSubgroup ≤ P.toSubgroup ⊔ N := e' ▸ le_sup_left
  have cH : Nat.card (P.toSubgroup ⊔ N : Subgroup G) ∣ 20 := by
    have h1 := card_mul_index (N.subgroupOf (P.toSubgroup ⊔ N))
    rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv] at h1
    have h2 : (N.subgroupOf (P.toSubgroup ⊔ N)).index ∣ 5 := by
      change N.relIndex (P.toSubgroup ⊔ N) ∣ 5
      rw [relIndex_sup_right]
      have h3 := relIndex_dvd_card N P.toSubgroup
      rwa [show Nat.card P.toSubgroup = 5 from sylow5_card hG P] at h3
    rw [← h1]
    exact Nat.mul_dvd_mul hN h2
  have one : Nat.card (Sylow 5 (P.toSubgroup ⊔ N : Subgroup G)) = 1 := by
    have c : Nat.card (P.subtype PH) = 5 :=
      (Nat.card_congr (subgroupOfEquivOfLe PH).toEquiv).trans (sylow5_card hG P)
    have i := (P.subtype PH).card_dvd_index
    have m := card_mul_index (P.subtype PH).toSubgroup
    change Nat.card (P.subtype PH) * _ = _ at m
    rw [c] at m
    have i4 : (P.subtype PH).toSubgroup.index ∣ 4 := by
      rw [← m, show (20 : ℕ) = 5 * 4 by norm_num] at cH
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) cH
    have d := i.trans i4
    have a := (allowed (p := 5) (G := (P.toSubgroup ⊔ N : Subgroup G))).2
    have key : ∀ k ∈ List.range 5, k ∣ 4 → k % 5 = 1 → k = 1 := by decide
    exact key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d; omega)) d a
  have := (Nat.card_eq_one_iff_unique.mp one).1
  exact Sylow.subtype_injective (Subsingleton.elim (P.subtype PH) (Q.subtype QH))

lemma K_dvd2 (hG : Nat.card G = 120) (h6 : Nat.card (Sylow 5 G) = 6) : Nat.card (K5 G) ∣ 2 := by
  have d4 := K_dvd4 hG h6
  have key : ∀ k ∈ List.range 5, k ∣ 4 → k ≠ 4 → k ∣ 2 := by decide
  refine key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d4; omega)) d4 fun h4 => ?_
  have c := quotient_count hG (K5 G) d4
  rw [h6] at c
  have m := card_mul_index (K5 G)
  rw [h4, hG, index_eq_card] at m
  have c30 : Nat.card (G ⧸ K5 G) = 30 := by omega
  have := (OrderThirty.byCounting _ c30).2.1
  omega

end Twelve

lemma central_of_card_dvd_two {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : Nat.card N ∣ 2) : N ≤ center G := by
  have : Finite N := Nat.finite_of_card_ne_zero fun z => by rw [z] at h; omega
  intro x hx
  rw [mem_center_iff]
  intro g
  by_cases hx1 : x = 1
  · simp [hx1]
  have hy : g * x * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem x hx g
  have hy1 : g * x * g⁻¹ ≠ 1 := fun e => hx1 (conj_eq_one_iff.1 e)
  suffices g * x * g⁻¹ = x from mul_inv_eq_iff_eq_mul.1 this
  by_contra ne
  classical
  have := Fintype.ofFinite N
  have big : 2 < Fintype.card N := Fintype.two_lt_card_iff.2
    ⟨1, ⟨x, hx⟩, ⟨_, hy⟩, fun e => hx1 (congrArg Subtype.val e).symm,
      fun e => hy1 (congrArg Subtype.val e).symm, fun e => ne (congrArg Subtype.val e).symm⟩
  rw [← Nat.card_eq_fintype_card] at big
  have := Nat.le_of_dvd (by decide) h
  omega

lemma six_of_noncommuting {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 120) (x y : G)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (ne : x * y ≠ y * x) : Nat.card (Sylow 5 G) = 6 := by
  have hx1 : x ≠ 1 := fun e => ne (by simp [e])
  have hy1 : y ≠ 1 := fun e => ne (by simp [e])
  have ox : orderOf x = 5 ^ 1 := by rw [pow_one]; exact orderOf_eq_prime hx hx1
  have oy : orderOf y = 5 ^ 1 := by rw [pow_one]; exact orderOf_eq_prime hy hy1
  have not1 : Nat.card (Sylow 5 G) ≠ 1 := by
    intro one
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
    have xP := memOnly one P ox
    have yP := memOnly one P oy
    have c : IsCyclic P := isCyclic_of_prime_card (p := 5) (sylow5_card hG P)
    exact ne (congrArg Subtype.val
      ((IsCyclic.commGroup (α := P)).mul_comm ⟨x, xP⟩ ⟨y, yP⟩))
  have dvd : Nat.card (Sylow 5 G) ∣ 24 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
    have i : (P : Subgroup G).index = 24 := by
      have h := (P : Subgroup G).card_mul_index
      rw [show Nat.card (P : Subgroup G) = 5 from sylow5_card hG P, hG] at h
      omega
    exact i ▸ P.card_dvd_index
  have key : ∀ k ∈ List.range 25, k ∣ 24 → k % 5 = 1 → k ≠ 1 → k = 6 := by decide
  exact key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) dvd; omega)) dvd
    (allowed (p := 5) (G := G)).2 not1

lemma iso_S5 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 120)
    (h6 : Nat.card (Sylow 5 G) = 6) (hK : K5 G = ⊥) : Nonempty (G ≃* Perm (Fin 5)) := by
  classical
  have e6 : Sylow 5 G ≃ Fin 6 := Finite.equivFinOfCardEq h6
  let φ : G →* Perm (Fin 6) := e6.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 5 G))
  have hφ : Function.Injective φ :=
    e6.permCongrHom.injective.comp ((MonoidHom.ker_eq_bot_iff _).1 hK)
  let J := φ.range
  have eJ : G ≃* J := MonoidHom.ofInjective hφ
  have cJ : Nat.card J = 120 := by rw [← hG, Nat.card_congr eJ.toEquiv]
  have cS : Nat.card (Perm (Fin 6)) = 720 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have iJ : J.index = 6 := by
    have := J.index_mul_card
    rw [cJ, cS] at this
    omega
  have core : J.normalCore = ⊥ := by
    set N := J.normalCore with hN
    have le : Nat.card N ≤ 120 := cJ ▸ card_le_of_le (normalCore_le J)
    have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
    have nN : (N.subgroupOf (alternatingGroup (Fin 6))).Normal :=
      Normal.subgroupOf inferInstance _
    rcases nN.eq_bot_or_eq_top with h | h
    · have inj : Function.Injective (fun x : N => Perm.sign (x : Perm (Fin 6))) := by
        intro x y e
        have m : (x : Perm (Fin 6)) * (y : Perm (Fin 6))⁻¹ ∈ alternatingGroup (Fin 6) := by
          rw [Perm.mem_alternatingGroup, map_mul, map_inv]
          exact mul_inv_eq_one.2 e
        have m' : (⟨_, m⟩ : alternatingGroup (Fin 6)) ∈ N.subgroupOf (alternatingGroup (Fin 6)) :=
          mem_subgroupOf.2 (mul_mem x.2 (inv_mem y.2))
        rw [h, mem_bot] at m'
        exact Subtype.ext (mul_inv_eq_one.1 (congrArg Subtype.val m'))
      have two := Nat.card_le_card_of_injective _ inj
      rw [show Nat.card ℤˣ = 2 by simp] at two
      have : Nonempty N := ⟨1⟩
      have pos : 0 < Nat.card N := Nat.card_pos
      have d : Nat.card N ∣ 2 := by
        have key : ∀ k ∈ List.range 3, 0 < k → k ∣ 2 := by decide
        exact key _ (List.mem_range.2 (by omega)) pos
      have := central_of_card_dvd_two N d
      rw [center_perm (by simp)] at this
      exact le_bot_iff.1 this
    · exfalso
      have sub : alternatingGroup (Fin 6) ≤ N := subgroupOf_eq_top.1 h
      have := card_le_of_le sub
      rw [nat_card_alternatingGroup, Nat.card_fin] at this
      have : 360 ≤ Nat.card N := this
      omega
  have inj' : Function.Injective (MulAction.toPermHom (Perm (Fin 6)) (Perm (Fin 6) ⧸ J)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← normalCore_eq_ker]
    exact core
  let k : Perm (Fin 6) ⧸ J := ((1 : Perm (Fin 6)) : _ ⧸ J)
  have e₀ : Perm (Fin 6) ⧸ J ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [← index_eq_card, iJ])
  let e : Perm (Fin 6) ⧸ J ≃ Fin 6 := e₀.trans (swap (e₀ k) 5)
  have ek : e k = 5 := by simp [e]
  let ψ : Perm (Fin 6) →* Perm (Fin 6) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (Perm (Fin 6)) (Perm (Fin 6) ⧸ J))
  have hψ : Function.Injective ψ := e.permCongrHom.injective.comp inj'
  have surj : Function.Surjective ψ := Finite.surjective_of_injective hψ
  have fix : ∀ x, (ψ x) 5 = 5 ↔ x ∈ J := by
    intro x
    have h : ψ x (e k) = e (x • k) := by
      simp [ψ, Equiv.permCongrHom, Equiv.permCongr_apply]
    rw [ek] at h
    rw [h, ← ek, e.injective.eq_iff]
    change ((x * 1 : Perm (Fin 6)) : _ ⧸ J) = ((1 : Perm (Fin 6)) : _ ⧸ J) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  let o : Perm {a : Fin 6 // a ≠ 5} →* Perm (Fin 6) := Perm.ofSubtype
  have image : J.map ψ = o.range := by
    ext y
    have mem : y ∈ o.range ↔ y 5 = 5 := by
      constructor
      · rintro ⟨z, rfl⟩
        exact Perm.ofSubtype_apply_of_not_mem z (by simp)
      · intro hy
        have h1 : ∀ a, a ≠ 5 ↔ y a ≠ 5 := fun a => by
          constructor
          · intro ha h
            exact ha (y.injective (h.trans hy.symm))
          · intro ha h
            exact ha (h ▸ hy)
        refine ⟨y.subtypePerm fun a => (h1 a).symm, Perm.ofSubtype_subtypePerm _ fun a ha h => ?_⟩
        exact ha (h ▸ hy)
    rw [mem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (fix x).2 hx
    · intro hy
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨x, (fix x).1 hy, rfl⟩
  have five : {a : Fin 6 // a ≠ 5} ≃ Fin 5 :=
    Finite.equivFinOfCardEq (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; rfl)
  exact ⟨eJ.trans <| (J.equivMapOfInjective ψ hψ).trans <| (MulEquiv.subgroupCongr image).trans <|
    (MonoidHom.ofInjective Perm.ofSubtype_injective).symm.trans five.permCongrHom⟩

/-! ### The three witnesses -/

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

lemma cardS : Nat.card S = 120 := by
  rw [Arche.Lessons.ModularRepresentations.FalseDegree.card_sl, Nat.card_zmod]
  rfl

def u : S := ⟨!![1, 1; 0, 1], by decide⟩
def l : S := ⟨!![1, 0; 1, 1], by decide⟩
def m1 : S := ⟨!![-1, 0; 0, -1], by decide⟩

lemma m1_central : ∀ g : S, g * m1 = m1 * g := by
  intro g
  apply Subtype.ext
  have e : (m1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 := by decide
  change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (m1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
    = (m1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * g
  rw [e, mul_neg_one, neg_one_mul]

lemma m1_ne : m1 ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by decide)

lemma central_mem_K {G : Type*} [Group G] (z : G) (h : ∀ g : G, g * z = z * g) : z ∈ K5 G := by
  refine mem_K5.2 fun P => mem_normalizer_iff.2 fun k => ?_
  rw [← h k, mul_inv_cancel_right]

lemma two_of_central {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 120)
    (h6 : Nat.card (Sylow 5 G) = 6) (z : G) (hz : z ≠ 1) (h : ∀ g : G, g * z = z * g) :
    Nat.card (K5 G) = 2 := by
  have d := K_dvd2 hG h6
  have big : K5 G ≠ ⊥ := fun e => hz (mem_bot.1 (e ▸ central_mem_K z h))
  have := (Nat.dvd_prime Nat.prime_two).1 d
  exact this.resolve_left fun c => big (card_eq_one.1 c)

lemma witnessS : Nat.card (Sylow 5 S) = 6 ∧ Nat.card (K5 S) = 2 ∧ m1 ∈ K5 S := by
  have h6 : Nat.card (Sylow 5 S) = 6 := by
    refine six_of_noncommuting cardS u l ?_ ?_ ?_
    · apply Subtype.ext; decide +kernel
    · apply Subtype.ext; decide +kernel
    · exact fun h => absurd (congrArg Subtype.val h) (by decide +kernel)
  exact ⟨h6, two_of_central cardS h6 m1 m1_ne m1_central, central_mem_K m1 m1_central⟩

abbrev AC := A5 × Multiplicative (ZMod 2)

lemma five_cycles :
    (c[0, 1, 2, 3, 4] : Perm (Fin 5)) ^ 5 = 1 ∧ (c[0, 2, 1, 3, 4] : Perm (Fin 5)) ^ 5 = 1 ∧
    (c[0, 1, 2, 3, 4] * c[0, 2, 1, 3, 4] : Perm (Fin 5)) ≠
      c[0, 2, 1, 3, 4] * c[0, 1, 2, 3, 4] ∧
    Perm.sign (c[0, 1, 2, 3, 4] : Perm (Fin 5)) = 1 ∧
    Perm.sign (c[0, 2, 1, 3, 4] : Perm (Fin 5)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma two_in_A5 : ∃ x y : A5, x ^ 5 = 1 ∧ y ^ 5 = 1 ∧ x * y ≠ y * x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := five_cycles
  refine ⟨⟨_, Perm.mem_alternatingGroup.2 h4⟩, ⟨_, Perm.mem_alternatingGroup.2 h5⟩,
    Subtype.ext ?_, Subtype.ext ?_, fun h => h3 (congrArg Subtype.val h)⟩
  · rw [SubmonoidClass.coe_pow]; exact h1
  · rw [SubmonoidClass.coe_pow]; exact h2

lemma witnessAC : Nat.card AC = 120 ∧ Nat.card (Sylow 5 AC) = 6 ∧ Nat.card (K5 AC) = 2 := by
  have c : Nat.card AC = 120 := by
    rw [Nat.card_prod, SharedS04AlternatingFive.cardA5]; simp
  obtain ⟨x, y, hx, hy, ne⟩ := two_in_A5
  have h6 : Nat.card (Sylow 5 AC) = 6 :=
    six_of_noncommuting c (x, 1) (y, 1) (Prod.ext hx (one_pow 5)) (Prod.ext hy (one_pow 5))
      fun h => ne (congrArg Prod.fst h)
  have z1 : ((1, Multiplicative.ofAdd 1) : AC) ≠ 1 := fun h =>
    absurd (congrArg Prod.snd h) (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
  have zc : ∀ g : AC, g * (1, Multiplicative.ofAdd 1) = (1, Multiplicative.ofAdd 1) * g := by
    rintro ⟨a, b⟩
    exact Prod.ext ((mul_one a).trans (one_mul a).symm) (mul_comm b _)
  exact ⟨c, h6, two_of_central c h6 _ z1 zc⟩

lemma witnessS5 : Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (Sylow 5 (Perm (Fin 5))) = 6 ∧
    K5 (Perm (Fin 5)) = ⊥ := by
  have c : Nat.card (Perm (Fin 5)) = 120 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have h6 : Nat.card (Sylow 5 (Perm (Fin 5))) = 6 :=
    six_of_noncommuting c c[0, 1, 2, 3, 4] c[0, 2, 1, 3, 4] (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  refine ⟨c, h6, ?_⟩
  have := central_of_card_dvd_two _ (K_dvd2 c h6)
  rw [center_perm (by simp)] at this
  exact le_bot_iff.1 this

/-- `x.grp.sylow.order-60-and-168.12.solution` -/
theorem solution12 :
    (∀ (G : Type*) [Group G], Nat.card G = 120 → Nat.card (Sylow 5 G) = 6 →
      (Nat.card (MulAction.toPermHom G (Sylow 5 G)).ker = 1 ∨
        Nat.card (MulAction.toPermHom G (Sylow 5 G)).ker = 2) ∧
      ((MulAction.toPermHom G (Sylow 5 G)).ker = ⊥ → Nonempty (G ≃* Perm (Fin 5))) ∧
      (Nat.card (MulAction.toPermHom G (Sylow 5 G)).ker = 2 →
        (MulAction.toPermHom G (Sylow 5 G)).ker ≤ center G ∧
        Nat.card (Sylow 5 (G ⧸ (MulAction.toPermHom G (Sylow 5 G)).ker)) = 6 ∧
        Nonempty (G ⧸ (MulAction.toPermHom G (Sylow 5 G)).ker ≃* alternatingGroup (Fin 5)))) ∧
    (Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (Sylow 5 (Perm (Fin 5))) = 6 ∧
      (MulAction.toPermHom (Perm (Fin 5)) (Sylow 5 (Perm (Fin 5)))).ker = ⊥) ∧
    (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
      Nat.card (Sylow 5 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = 6 ∧
      Nat.card (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
        (Sylow 5 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)))).ker = 2) ∧
    (Nat.card (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) = 120 ∧
      Nat.card (Sylow 5 (alternatingGroup (Fin 5) × Multiplicative (ZMod 2))) = 6 ∧
      Nat.card (MulAction.toPermHom (alternatingGroup (Fin 5) × Multiplicative (ZMod 2))
        (Sylow 5 (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)))).ker = 2) := by
  refine ⟨?_, witnessS5, ⟨cardS, witnessS.1, witnessS.2.1⟩, witnessAC⟩
  intro G _ hG h6
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have d := K_dvd2 hG h6
  refine ⟨(Nat.dvd_prime Nat.prime_two).1 d, iso_S5 hG h6, fun h2 => ?_⟩
  have q := (quotient_count hG (K5 G) (d.trans (by decide))).trans h6
  have m := card_mul_index (K5 G)
  rw [h2, hG, index_eq_card] at m
  have c60 : Nat.card (G ⧸ K5 G) = 60 := by omega
  have sev := OrderSixtySeveralSylowFive.severalSylowFive.1 _ c60
  exact ⟨central_of_card_dvd_two _ d, q, sev.2.2.2 (sev.2.2.1.2 q)⟩

/-! ## Exercise 7 -/

def klein : Finset (Perm (Fin 4)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

def eight : Finset (Perm (Fin 4)) :=
  klein ∪ {swap 0 1, swap 2 3, swap 0 2 * swap 2 1 * swap 1 3, swap 0 3 * swap 3 1 * swap 1 2}

def ofFinset (s : Finset (Perm (Fin 4))) (h1 : (1 : Perm (Fin 4)) ∈ s)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hi : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup (Perm (Fin 4)) where
  carrier := s
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

lemma card_ofFinset (s : Finset (Perm (Fin 4))) (h1 hm hi) :
    Nat.card (ofFinset s h1 hm hi) = s.card := by
  change Nat.card {x // x ∈ s} = _
  simp

lemma klein_witness : ∃ N H : Subgroup (Perm (Fin 4)),
    N.Normal ∧ Nat.card N = 4 ∧ Nat.card H = 8 ∧ N ≤ H := by
  refine ⟨ofFinset klein (by decide) (by decide +kernel) (by decide +kernel),
    ofFinset eight (by decide) (by decide +kernel) (by decide +kernel), ⟨fun n hn g => ?_⟩,
    ?_, ?_, fun x hx => ?_⟩
  · have key : ∀ n ∈ klein, ∀ g : Perm (Fin 4), g * n * g⁻¹ ∈ klein := by decide +kernel
    exact key n hn g
  · rw [card_ofFinset]; decide +kernel
  · rw [card_ofFinset]; decide +kernel
  · exact Finset.mem_union_left _ hx

/-- `x.grp.sylow.order-60-and-168.07.solution` -/
theorem solution07 :
    -- the principle used in step (d) is false
    (∃ N H : Subgroup (Perm (Fin 4)),
      N.Normal ∧ Nat.card N = 4 ∧ Nat.card H = 8 ∧ N ≤ H) ∧
    -- and so is its conclusion, in `SL₂(F₅)`
    (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
      Nat.card (Sylow 5 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = 6 ∧
      (∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
        (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 ∨ (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 →
        ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)), x ∈ normalizer (H : Set _)) ∧
      (∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5),
        x ∈ (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
          (Sylow 5 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)))).ker ↔
        (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 ∨ (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1) ∧
      Nat.card (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
        (Sylow 5 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)))).ker = 2) ∧
    -- steps (a) to (c) are correct, and (e) to (g) are correct once `K` is trivial
    (∀ (G : Type*) [Group G], Nat.card G = 120 → Nat.card (Sylow 5 G) = 6 →
      (∃ φ : G →* Perm (Fin 6), φ.ker ≠ ⊤ ∧
        φ.ker = ⨅ P : Sylow 5 G, normalizer ((P : Subgroup G) : Set G) ∧
        (∀ P : Sylow 5 G, Nat.card (normalizer ((P : Subgroup G) : Set G)) = 20) ∧
        (φ.ker = ⊥ → Function.Injective φ ∧ Nat.card φ.range = 120 ∧ φ.range.index = 6 ∧
          Nonempty (G ≃* Perm (Fin 5)))) ) := by
  have central : ∀ x : S, (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 ∨
      (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 → x = 1 ∨ x = m1 := by
    rintro x (h | h)
    · exact Or.inl (Subtype.ext h)
    · have e : (m1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 := by decide
      exact Or.inr (Subtype.ext (h.trans e.symm))
  have norm : ∀ x : S, (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 ∨
      (x : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -1 → ∀ H : Subgroup S, x ∈ normalizer (H : Set S) := by
    intro x hx H
    rcases central x hx with rfl | rfl
    · exact one_mem _
    · refine mem_normalizer_iff.2 fun k => ?_
      rw [← m1_central k, mul_inv_cancel_right]
  refine ⟨klein_witness, ⟨cardS, witnessS.1, norm, fun x => ?_, witnessS.2.1⟩, ?_⟩
  · constructor
    · intro hx
      have two := witnessS.2.1
      by_contra h
      rw [not_or] at h
      have big : 2 < Nat.card (K5 S) := by
        classical
        have := Fintype.ofFinite (K5 S)
        rw [Nat.card_eq_fintype_card]
        refine Fintype.two_lt_card_iff.2 ⟨1, ⟨m1, witnessS.2.2⟩, ⟨x, hx⟩,
          fun e => m1_ne (congrArg Subtype.val e).symm, fun e => ?_, fun e => ?_⟩
        · exact h.1 (by rw [← show (1 : S) = x from congrArg Subtype.val e]; rfl)
        · exact h.2 (by
            rw [← show m1 = x from congrArg Subtype.val e]; decide)
      omega
    · intro hx
      exact mem_K5.2 fun P => norm x hx _
  · intro G _ hG h6
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have e : Sylow 5 G ≃ Fin 6 := Finite.equivFinOfCardEq h6
    obtain ⟨ψ, -, -, -, hker, -, htop, -, -⟩ :=
      FewSylowSubgroups.few_sylow_subgroups (p := 5) (by decide) e
    refine ⟨ψ, htop, hker, norm20 hG h6, fun h => ?_⟩
    have inj := (MonoidHom.ker_eq_bot_iff _).1 h
    have c : Nat.card ψ.range = 120 := by
      rw [← hG, Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    refine ⟨inj, c, ?_, iso_S5 hG h6 ?_⟩
    · have := ψ.range.index_mul_card
      rw [c, Nat.card_perm, Nat.card_fin] at this
      change _ * 120 = 720 at this
      omega
    · refine le_bot_iff.1 fun g hg => ?_
      rw [← h, hker, mem_iInf]
      exact mem_K5.1 hg

end Arche.Lessons.Sol.L5.C10
