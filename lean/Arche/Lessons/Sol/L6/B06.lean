import Arche.Lessons.PGroups.UniqueInvolution
import Arche.Lessons.PGroups.PairWithACentralSubgroup
import Arche.Lessons.PGroups.CyclicByMaximalSubgroups
import Arche.Lessons.PGroups.CyclicIndexModels
import Arche.Lessons.PGroups.ModularGroupProperties
import Arche.Lessons.PGroups.SubgroupCounts
import Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification

/-! Certificates for the solutions about `p`-groups with one subgroup of order `p`. -/

namespace Arche.Lessons.Sol.L6.B06

open Subgroup Finset
open Arche.Lessons.PGroups
open CyclicIndexModels CyclicIndexNormalForm
open Arche.Lessons.Astra.PgroupsOrderPSquared1
open Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1

/-! ### Helpers -/

/-- The number of subgroups of order `p`. -/
noncomputable abbrev nsub (G : Type*) [Group G] (p : ℕ) : ℕ :=
  Nat.card {H : Subgroup G // Nat.card H = p}

lemma nsub_of_elements {G : Type*} [Group G] [Finite G] {p c : ℕ} (hp : p.Prime)
    (h : Nat.card {g : G // orderOf g = p} = c * (p - 1)) : nsub G p = c := by
  have b := Subgroups.blocks G hp
  change Nat.card {g : G // orderOf g = p} = nsub G p * (p - 1) at b
  rw [h] at b
  exact (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) b).symm

lemma elements_of_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G] (p : ℕ) (hp : p.Prime) :
    Nat.card {g : G // orderOf g = p} = (univ.filter fun g : G => g ^ p = 1 ∧ g ≠ 1).card := by
  have := Fact.mk hp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext g
  simp [orderOf_eq_prime_iff]

lemma unique_iff_nsub {G : Type*} [Group G] {p : ℕ} :
    (∃! H : Subgroup G, Nat.card H = p) ↔ nsub G p = 1 := by
  unfold nsub
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨P, hP⟩⟩⟩
  · rintro ⟨hs, ⟨⟨P, hP⟩⟩⟩
    exact ⟨P, hP, fun Q hQ => congrArg Subtype.val (hs.elim ⟨Q, hQ⟩ ⟨P, hP⟩)⟩

/-- A subgroup other than `1` of a group with one subgroup of order `p` has one too. -/
lemma unique_in_subgroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (h : ∃! P : Subgroup G, Nat.card P = p) (H : Subgroup G) (hH : H ≠ ⊥) :
    ∃! P : Subgroup H, Nat.card P = p := by
  have : Nontrivial H := (nontrivial_iff_ne_bot H).2 hH
  obtain ⟨k, hk, hc⟩ := (hG.to_subgroup H).nontrivial_iff_card.1 this
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p (hc ▸ dvd_pow_self p hk.ne')
  refine ⟨zpowers x, (Nat.card_zpowers x).trans hx, fun Q hQ => ?_⟩
  have key (R : Subgroup H) (hR : Nat.card R = p) : Nat.card (R.map H.subtype) = p :=
    (card_map_of_injective H.subtype_injective).trans hR
  exact map_injective H.subtype_injective
    (h.unique (key Q hQ) (key _ ((Nat.card_zpowers x).trans hx)))

/-! ### A step that fails: normality is not transitive -/

/-- x.grp.pgroups.subgroups-of-every-order.17.solution -/
theorem subgroups_of_every_order_17 :
    (∃ N M : Subgroup (DihedralGroup 4),
      (∀ g, g ∈ N ↔ g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) ∧
      N.index = 2 ∧ N.Normal ∧ M = zpowers (.sr 0) ∧ M ≤ N ∧ (M.subgroupOf N).index = 2 ∧
      (M.subgroupOf N).Normal ∧ ¬ M.Normal ∧
      DihedralGroup.r 1 * .sr 0 * (DihedralGroup.r 1)⁻¹ = (.sr 2 : DihedralGroup 4) ∧
      Nat.card N = 2 ^ 2 ∧ Nat.card M = 2 ^ 1) ∧
    (∀ (p n k : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ n →
      ∀ N : Subgroup G, N.Normal → Nat.card N = p ^ k → 1 ≤ k →
      ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ Nat.card M = p ^ (k - 1)) := by
  constructor
  · let N : Subgroup (DihedralGroup 4) :=
      { carrier := {g | g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have key : ∀ a b : DihedralGroup 4,
              (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
              (b = 1 ∨ b = .r 2 ∨ b = .sr 0 ∨ b = .sr 2) →
              (a * b = 1 ∨ a * b = .r 2 ∨ a * b = .sr 0 ∨ a * b = .sr 2) := by decide
          exact fun {a b} ha hb => key a b ha hb
        inv_mem' := by
          have key : ∀ a : DihedralGroup 4,
              (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
              (a⁻¹ = 1 ∨ a⁻¹ = .r 2 ∨ a⁻¹ = .sr 0 ∨ a⁻¹ = .sr 2) := by decide
          exact fun {a} ha => key a ha }
    have hN : ∀ g, g ∈ N ↔ g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := fun _ => Iff.rfl
    have cN : Nat.card N = 4 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hN), Nat.card_eq_fintype_card]; decide
    have cM : Nat.card (zpowers (.sr 0 : DihedralGroup 4)) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    have le : zpowers (.sr 0 : DihedralGroup 4) ≤ N := zpowers_le.2 (by rw [hN]; decide)
    have iN : N.index = 2 := by
      have h := N.index_mul_card
      rw [cN, DihedralGroup.nat_card] at h; omega
    have iM : ((zpowers (.sr 0 : DihedralGroup 4)).subgroupOf N).index = 2 := by
      have h := ((zpowers (.sr 0 : DihedralGroup 4)).subgroupOf N).index_mul_card
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, cM, cN] at h; omega
    refine ⟨N, _, hN, iN, normal_of_index_eq_two iN, rfl, le, iM, normal_of_index_eq_two iM,
      ?_, by decide, by rw [cN]; rfl, by rw [cM]; rfl⟩
    intro h
    have c := h.conj_mem (.sr 0) (mem_zpowers _) (.r 1)
    rw [show DihedralGroup.r 1 * .sr 0 * (DihedralGroup.r 1)⁻¹ = (.sr 2 : DihedralGroup 4) by
      decide] at c
    have two : ∀ g ∈ zpowers (.sr 0 : DihedralGroup 4), g = 1 ∨ g = .sr 0 := by
      intro g hg
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
      have o : orderOf (.sr 0 : DihedralGroup 4) = 2 := orderOf_eq_prime (by decide) (by decide)
      rw [← zpow_mod_orderOf, o]
      rcases Int.emod_two_eq_zero_or_one k with e | e
      · left; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_zero]
      · right; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_one]
    exact absurd (two _ c) (by decide)
  · intro p n k _ G _ hG N hN hk h1
    have : Finite G := Nat.finite_of_card_ne_zero
      (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    exact (Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around.certificate hG N hk).1
      (k - 1) (Nat.sub_le _ _)

/-! ### Counting subgroups of order `p` -/

/-- x.grp.pgroups.unique-subgroup-of-order-p.01.solution -/
theorem unique_subgroup_01 :
    (nsub (Multiplicative (ZMod 32)) 2 = 1 ∧
     nsub (Multiplicative (ZMod 16) × Multiplicative (ZMod 2)) 2 = 3 ∧
     nsub (DihedralGroup 16) 2 = 17 ∧
     nsub (QuaternionGroup 8) 2 = 1 ∧
     nsub (Semidihedral 5 (by omega)) 2 = 9 ∧
     nsub (Modular 2 5 (by omega)) 2 = 3) ∧
    (nsub (Multiplicative (ZMod 27)) 3 = 1 ∧
     nsub (Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) 3 = 4 ∧
     nsub (Modular 3 3 (by omega)) 3 = 4 ∧
     (∀ (H : Type) [Group H], Nat.card H = 27 → (∀ h : H, h ^ 3 = 1) → nsub H 3 = 13)) := by
  have two := Nat.prime_two
  have three := Nat.prime_three
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply nsub_of_elements two
    rw [elements_of_filter _ (by norm_num)]; decide +kernel
  · apply nsub_of_elements two
    rw [elements_of_filter _ (by norm_num)]; decide +kernel
  · apply nsub_of_elements two
    have h := involutions_dihedral (n := 5) (by omega)
    exact h
  · apply nsub_of_elements two
    have h := involutions_quaternion (n := 5) (by omega)
    exact h
  · have : Finite (Semidihedral 5 (by omega)) := Nat.finite_of_card_ne_zero
      (by rw [show Nat.card (Semidihedral 5 (by omega)) = 2 ^ 5 from card_model (by omega) _]
          norm_num)
    apply nsub_of_elements two
    have h := involutions_semidihedral (n := 5) (by omega)
    exact h
  · have : Finite (Modular 2 5 (by omega)) := Nat.finite_of_card_ne_zero
      (by rw [(ModularGroupProperties.exists_pair (p := 2) (n := 5) (by omega)).1]; norm_num)
    apply nsub_of_elements two
    have h := involutions_modular (n := 5) (by omega)
    exact h
  · apply nsub_of_elements three
    rw [elements_of_filter _ (by norm_num)]; decide +kernel
  · apply nsub_of_elements three
    rw [elements_of_filter _ (by norm_num)]; decide +kernel
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨size, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 3) (n := 3) (by omega)
    have : Finite (Modular 3 3 (by omega)) := Nat.finite_of_card_ne_zero (by rw [size]; norm_num)
    obtain ⟨Ω, mem, _, cΩ, _⟩ :=
      ModularGroupProperties.part_three (p := 3) (n := 3) (by omega) (by omega) size hy
    apply nsub_of_elements three
    have e : {g : Modular 3 3 (by omega) // orderOf g = 3} ≃ {g : Ω // g ≠ 1} :=
      { toFun := fun g => ⟨⟨g.1, (mem _).2 (orderOf_eq_prime_iff.1 g.2).1⟩,
          fun h => (orderOf_eq_prime_iff.1 g.2).2 (congrArg Subtype.val h)⟩
        invFun := fun g => ⟨g.1.1, orderOf_eq_prime ((mem _).1 g.1.2)
          fun h => g.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Subgroups.others, cΩ]
    norm_num
  · intro H _ hc he
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    apply nsub_of_elements three
    rw [Subgroups.all_others three fun x hx => orderOf_eq_prime (he x) hx, hc]

/-! ### Missing step -/

/-- x.grp.pgroups.unique-subgroup-of-order-p.04.solution -/
theorem unique_subgroup_04 {G : Type*} [Group G] [Finite G] (even : 2 ∣ Nat.card G)
    (t : G) (ht : orderOf t = 2) (only : ∀ u : G, orderOf u = 2 → u = t) :
    t ∈ center G ∧ ∀ S : Sylow 2 G,
      (S : Subgroup G) ≠ ⊥ ∧ t ∈ (S : Subgroup G) ∧
      (∀ u ∈ (S : Subgroup G), orderOf u = 2 → u = t) ∧
      (∃! P : Subgroup (S : Subgroup G), Nat.card P = 2) ∧
      (IsCyclic (S : Subgroup G) ∨
        ∃ m, 3 ≤ m ∧ Nonempty ((S : Subgroup G) ≃* QuaternionGroup (2 ^ (m - 2)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rw [mem_center_iff]
    intro g
    have : g * t * g⁻¹ = t := only _ (by
      rw [← ht]; exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t)
    exact mul_inv_eq_iff_eq_mul.1 this
  intro S
  have ne : (S : Subgroup G) ≠ ⊥ := S.ne_bot_of_dvd_card even
  have : Nontrivial (S : Subgroup G) := (nontrivial_iff_ne_bot _).2 ne
  obtain ⟨k, hk, hc⟩ := S.isPGroup.nontrivial_iff_card.1 this
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := (S : Subgroup G)) 2
    (hc ▸ dvd_pow_self 2 hk.ne')
  have xt : (x : G) = t := only _ (by rw [orderOf_coe]; exact hx)
  have tS : t ∈ (S : Subgroup G) := xt ▸ x.2
  have uniq : ∃! P : Subgroup (S : Subgroup G), Nat.card P = 2 := by
    refine ⟨zpowers x, (Nat.card_zpowers x).trans hx, fun Q hQ => ?_⟩
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    have q1 : (q : (S : Subgroup G)) ≠ 1 := fun h => hq (Subtype.ext h)
    obtain ⟨o, z⟩ := Subgroups.generator Nat.prime_two hQ q.2 q1
    have : (q : (S : Subgroup G)) = x := Subtype.ext ((only _ (by rw [orderOf_coe]; exact o)).trans xt.symm)
    rw [← z, this]
  refine ⟨ne, tS, fun u _ hu => only u hu, uniq, ?_⟩
  rcases UniqueInvolution.ofUniqueSubgroup hc (by omega) uniq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨k, h⟩

/-! ### At least `p + 1` subgroups -/

/-- x.grp.pgroups.unique-subgroup-of-order-p.05.solution -/
theorem unique_subgroup_05 (p : ℕ) [hp : Fact p.Prime] :
    (∀ (G : Type*) [Group G] [Finite G], IsPGroup p G → ¬ IsCyclic G →
      (p = 2 → ∀ m, 3 ≤ m → ¬ Nonempty (G ≃* QuaternionGroup (2 ^ (m - 2)))) →
      p + 1 ≤ nsub G p ∧
      ∃ E : Subgroup G, Nonempty (E ≃* PairWithACentralSubgroup.Square p)) ∧
    (¬ IsCyclic (Subgroups.C p × Subgroups.C p) ∧
      nsub (Subgroups.C p × Subgroups.C p) p = p + 1 ∧
      Nat.card (Subgroups.C p × Subgroups.C p) = p ^ 2) ∧
    (¬ IsCyclic (Subgroups.C (p ^ 2) × Subgroups.C p) ∧
      nsub (Subgroups.C (p ^ 2) × Subgroups.C p) p = p + 1 ∧
      Nat.card (Subgroups.C (p ^ 2) × Subgroups.C p) = p ^ 3) := by
  have pr := hp.out
  have : NeZero p := ⟨pr.ne_zero⟩
  refine ⟨fun G _ _ pg nc nq => ?_, ?_, ?_⟩
  · have : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact absurd (inferInstance : IsCyclic G) nc
      · exact h
    obtain ⟨n, hn, card⟩ := pg.nontrivial_iff_card.1 this
    have nu : ¬ ∃! P : Subgroup G, Nat.card P = p := by
      intro h
      rcases (Classification.equivalence hn card).1 h with c | ⟨e, m, q⟩
      · exact nc c
      · exact nq e n m q
    constructor
    · have m := (SubgroupCounts.pairs_with_maximal_subgroups pr n G card).1 1 hn
      rw [pow_one] at m
      change nsub G p ≡ 1 [MOD p] at m
      have ne1 : nsub G p ≠ 1 := fun h => nu (unique_iff_nsub.2 h)
      have ne0 : nsub G p ≠ 0 := by
        intro h
        rw [h] at m
        exact pr.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 m.symm))
      have d : p ∣ nsub G p - 1 := (Nat.modEq_iff_dvd' (by omega)).1 m.symm
      have := Nat.le_of_dvd (by omega) d
      omega
    · have t := PairWithACentralSubgroup.pair_with_a_central_subgroup pr pg
      by_contra h
      exact nu ((t.out 1 3).2 h)
  · have s := (Subgroups.certificate.{0} p pr).2.1.2.1
    refine ⟨PairWithACentralSubgroup.not_isCyclic_square pr, s, ?_⟩
    rw [Nat.card_prod, show Nat.card (Subgroups.C p) = p from Nat.card_zmod p, sq]
  · have c2 : Nat.card (Subgroups.C (p ^ 2)) = p ^ 2 := Nat.card_zmod _
    have c1 : Nat.card (Subgroups.C p) = p := Nat.card_zmod _
    have card : Nat.card (Subgroups.C (p ^ 2) × Subgroups.C p) = p ^ 3 := by
      rw [Nat.card_prod, c2, c1]; ring
    refine ⟨fun h => ?_, ?_, card⟩
    · have : IsCyclic (Subgroups.C p × Subgroups.C p) := by
        let f : Subgroups.C (p ^ 2) →* Subgroups.C p :=
          (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom.toMultiplicative
        have sf : Function.Surjective (f.prodMap (MonoidHom.id (Subgroups.C p))) := by
          rintro ⟨a, b⟩
          obtain ⟨c, hc⟩ := ZMod.ringHom_surjective
            (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) a.toAdd
          exact ⟨(Multiplicative.ofAdd c, b), Prod.ext (congrArg Multiplicative.ofAdd hc) rfl⟩
        exact isCyclic_of_surjective _ sf
      exact PairWithACentralSubgroup.not_isCyclic_square pr this
    · have roots : Nat.card {a : Subgroups.C (p ^ 2) // a ^ p = 1} = p := by
        have h := IsCyclic.card_powMonoidHom_ker (G := Subgroups.C (p ^ 2)) p
        rw [c2, Nat.gcd_eq_right (dvd_pow_self p two_ne_zero)] at h
        exact h
      have killed (x : Subgroups.C p) : x ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have all : Nat.card {g : Subgroups.C (p ^ 2) × Subgroups.C p // g ^ p = 1} = p ^ 2 := by
        let e : {g : Subgroups.C (p ^ 2) × Subgroups.C p // g ^ p = 1} ≃
            {a : Subgroups.C (p ^ 2) // a ^ p = 1} × Subgroups.C p :=
          { toFun := fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, g.1.2)
            invFun := fun g => ⟨(g.1.1, g.2), Prod.ext g.1.2 (killed _)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_prod, roots, c1, sq]
      apply nsub_of_elements pr
      let e : {g : Subgroups.C (p ^ 2) × Subgroups.C p // orderOf g = p} ≃
          {g : {g : Subgroups.C (p ^ 2) × Subgroups.C p // g ^ p = 1} // g ≠ ⟨(1 : Subgroups.C (p ^ 2) × Subgroups.C p), one_pow p⟩} :=
        { toFun := fun g => ⟨⟨g.1, (orderOf_eq_prime_iff.1 g.2).1⟩,
            fun h => (orderOf_eq_prime_iff.1 g.2).2 (congrArg Subtype.val h)⟩
          invFun := fun g => ⟨g.1.1, orderOf_eq_prime g.1.2 fun h => g.2 (Subtype.ext h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Subgroups.others, all]
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := pr.pos; omega⟩
      rw [hq, Nat.add_sub_cancel]
      have : (q + 1) ^ 2 = (q + 1 + 1) * q + 1 := by ring
      omega

/-! ### True or false -/

lemma coatom_index {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {M : Subgroup G} (hM : IsCoatom M) : M.index = p := by
  obtain ⟨f, hf, e⟩ := SubgroupCounts.exists_ker hG hM
  rw [← e]; exact SubgroupCounts.index_ker hf

/-- A quotient of a generalised quaternion group by a normal subgroup other than `1` has at most one
involution only when its order is at most two. -/
lemma quaternion_quotient {n m : ℕ} (hn : 3 ≤ n) (hm : m = 2 ^ (n - 2))
    (N : Subgroup (QuaternionGroup m)) [N.Normal] (hN : N ≠ ⊥) (t : QuaternionGroup m ⧸ N)
    (only : ∀ u : QuaternionGroup m ⧸ N, orderOf u = 2 → u = t) :
    Nat.card (QuaternionGroup m ⧸ N) ≤ 2 := by
  have : NeZero m := ⟨by rw [hm]; positivity⟩
  have card : Nat.card (QuaternionGroup m) = 2 ^ n := by rw [hm]; exact card_quaternion (n := n) (by omega)
  have pg : IsPGroup 2 (QuaternionGroup m) := IsPGroup.of_card card
  have : Nontrivial N := (nontrivial_iff_ne_bot N).2 hN
  obtain ⟨k, hk, hc⟩ := (pg.to_subgroup N).nontrivial_iff_card.1 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (hc ▸ dvd_pow_self 2 hk.ne')
  have inv : Nat.card {g : QuaternionGroup m // orderOf g = 2} = 1 := by
    rw [hm]; exact involutions_quaternion (n := n) (by omega)
  have half : orderOf (QuaternionGroup.xa 0 * QuaternionGroup.xa 0 : QuaternionGroup m) = 2 := by
    have e : (QuaternionGroup.xa 0 * QuaternionGroup.xa 0 : QuaternionGroup m) =
        QuaternionGroup.a m := by
      rw [QuaternionGroup.xa_mul_xa]; simp
    have mpos : 0 < m := by rw [hm]; positivity
    rw [e, ← QuaternionGroup.a_one_pow, orderOf_pow_of_dvd mpos.ne' (by
      rw [QuaternionGroup.orderOf_a_one]; exact dvd_mul_left _ _), QuaternionGroup.orderOf_a_one,
      Nat.mul_div_cancel _ mpos]
  have zN : (QuaternionGroup.xa 0 * QuaternionGroup.xa 0 : QuaternionGroup m) ∈ N := by
    have s := (Nat.card_eq_one_iff_unique.1 inv).1
    have := congrArg Subtype.val (s.elim ⟨(z : QuaternionGroup m), by rw [orderOf_coe]; exact hz⟩
      ⟨_, half⟩)
    have e : (z : QuaternionGroup m) = QuaternionGroup.xa 0 * QuaternionGroup.xa 0 := this
    rw [← e]; exact z.2
  have sqxa (i : ZMod (2 * m)) : (QuaternionGroup.xa i * QuaternionGroup.xa i : QuaternionGroup m) =
      QuaternionGroup.xa 0 * QuaternionGroup.xa 0 := by
    rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa]; congr 1; ring
  let q : QuaternionGroup m →* QuaternionGroup m ⧸ N := QuotientGroup.mk' N
  have qsq (i) : q (.xa i) ^ 2 = 1 := by
    rw [pow_two, ← map_mul, sqxa]; exact (QuotientGroup.eq_one_iff _).2 zN
  have mem (i) : q (.xa i) ∈ zpowers t := by
    by_cases h : q (.xa i) = 1
    · rw [h]; exact one_mem _
    · rw [only _ (orderOf_eq_prime (qsq i) h)]; exact mem_zpowers _
  have top : ∀ u : QuaternionGroup m ⧸ N, u ∈ zpowers t := by
    intro u
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N u
    cases g with
    | a i =>
      have e : (QuaternionGroup.a i : QuaternionGroup m) =
          (QuaternionGroup.xa 0)⁻¹ * QuaternionGroup.xa i := by
        rw [eq_inv_mul_iff_mul_eq, QuaternionGroup.xa_mul_a, zero_add]
      have h : q (.a i) ∈ zpowers t := by
        rw [e, map_mul, map_inv]; exact mul_mem (inv_mem (mem _)) (mem _)
      exact h
    | xa i => exact mem i
  have ot : orderOf t ≤ 2 := by
    by_cases h : ∃ i, q (.xa i) ≠ 1
    · obtain ⟨i, hi⟩ := h
      have o := orderOf_eq_prime (qsq i) hi
      exact (only _ o ▸ o).le
    · push Not at h
      have all : ∀ u : QuaternionGroup m ⧸ N, u = 1 := by
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N u
        cases g with
        | a i =>
          have e : (QuaternionGroup.a i : QuaternionGroup m) =
              (QuaternionGroup.xa 0)⁻¹ * QuaternionGroup.xa i := by
            rw [eq_inv_mul_iff_mul_eq, QuaternionGroup.xa_mul_a, zero_add]
          change q (.a i) = 1
          rw [e, map_mul, map_inv, h, h, inv_one, one_mul]
        | xa i => exact h i
      rw [all t, orderOf_one]; omega
  have : zpowers t = ⊤ := eq_top_iff.2 fun u _ => top u
  rw [← card_top, ← this, Nat.card_zpowers]; exact ot

/-- x.grp.pgroups.unique-subgroup-of-order-p.03.solution -/
theorem unique_subgroup_03 :
    -- (a) false
    (IsPGroup 2 (QuaternionGroup 2) ∧ ¬ IsCyclic (QuaternionGroup 2) ∧
      (∀ H : Subgroup (QuaternionGroup 2), (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsCyclic H) ∧
      (∀ H : Subgroup (QuaternionGroup 2), (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ↔ H ≠ ⊤) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // H ≠ ⊤} = 5) ∧
    -- (b) true
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ n → 1 ≤ n →
      (∃! M : Subgroup G, M.index = p) → IsCyclic G) ∧
    -- (c) false
    ((Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ IsCyclic (center (DihedralGroup 4)) ∧
        (∀ g, g ∈ center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2) ∧
        nsub (DihedralGroup 4) 2 = 5) ∧
      (Nat.card (Modular 2 4 (by omega)) = 2 ^ 4 ∧ IsCyclic (center (Modular 2 4 (by omega))) ∧
        Nat.card (center (Modular 2 4 (by omega))) = 4 ∧ nsub (Modular 2 4 (by omega)) 2 = 3)) ∧
    -- (d) true
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] [Nontrivial G], IsPGroup p G →
      ((∃! P : Subgroup G, Nat.card P = p) ↔
        IsCyclic (center G) ∧ ∀ g : G, orderOf g = p → g ∈ center G)) ∧
    -- (e) false: true for subgroups, false for quotients
    ((∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G →
        (∃! P : Subgroup G, Nat.card P = p) → ∀ H : Subgroup G, H ≠ ⊥ →
        ∃! P : Subgroup H, Nat.card P = p) ∧
      (∃! P : Subgroup (QuaternionGroup 2), Nat.card P = 2) ∧
      (∃ (N : Subgroup (QuaternionGroup 2)) (_ : N.Normal),
        (∀ g, g ∈ N ↔ g = 1 ∨ g = .a 2) ∧
        Nonempty (QuaternionGroup 2 ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
        nsub (QuaternionGroup 2 ⧸ N) 2 = 3) ∧
      (∀ n, 3 ≤ n → ∀ (N : Subgroup (QuaternionGroup (2 ^ (n - 2)))) [N.Normal], N ≠ ⊥ →
        (∃! P : Subgroup (QuaternionGroup (2 ^ (n - 2)) ⧸ N), Nat.card P = 2) →
        Nat.card (QuaternionGroup (2 ^ (n - 2)) ⧸ N) ≤ 2)) := by
  have q8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := card_quaternion (n := 3) (by omega)
  have pg8 : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card q8
  have u8 : ∃! P : Subgroup (QuaternionGroup 2), Nat.card P = 2 :=
    unique_iff_nsub.2 (nsub_of_elements Nat.prime_two
      (involutions_quaternion (n := 3) (by omega)))
  have nc8 : ¬ IsCyclic (QuaternionGroup 2) := by
    rw [isCyclic_iff_exists_orderOf_eq_natCard]
    rintro ⟨g, hg⟩
    rw [q8] at hg
    have key : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (key g))
    rw [hg] at this; omega
  have nab8 : ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by decide
  have ab8 (H : Subgroup (QuaternionGroup 2)) (ab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
      H ≠ ⊤ := by
    intro h; subst h
    exact nab8 fun a b => ab a (mem_top _) b (mem_top _)
  have cyc8 (H : Subgroup (QuaternionGroup 2)) (h : H ≠ ⊤) : IsCyclic H := by
    by_cases hb : H = ⊥
    · subst hb; infer_instance
    obtain ⟨k, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (q8 ▸ H.card_subgroup_dvd_card)
    have k3 : k ≠ 3 := by
      rintro rfl
      exact h (eq_of_le_of_card_ge le_top (by rw [card_top, q8, hc]))
    have k0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · exact absurd (Subgroup.card_eq_one.1 (by simpa using hc)) hb
      · exact h
    rcases UniqueInvolution.ofUniqueSubgroup hc k0 (unique_in_subgroup pg8 u8 H hb) with c | ⟨m, _⟩
    · exact c
    · omega
  refine ⟨⟨pg8, nc8, fun H ab => cyc8 H (ab8 H ab), fun H => ⟨ab8 H, fun h => ?_⟩, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · have := cyc8 H h
    intro a ha b hb
    let := IsCyclic.commGroup (α := H)
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : H) ⟨b, hb⟩)
  · let T : Finset (Finset (QuaternionGroup 2)) :=
      univ.powerset.filter fun s => (1 : QuaternionGroup 2) ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧
        s ≠ univ
    have cT : T.card = 5 := by decide +kernel
    have key (s : Finset (QuaternionGroup 2)) (hs : s ∈ T) :
        ∃ H : Subgroup (QuaternionGroup 2), (∀ g, g ∈ H ↔ g ∈ s) ∧ H ≠ ⊤ := by
      obtain ⟨_, h1, hm, hu⟩ := mem_filter.1 hs
      let H : Submonoid (QuaternionGroup 2) :=
        { carrier := s, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb }
      let K : Subgroup (QuaternionGroup 2) :=
        { H with
          inv_mem' := fun {x} hx => by
            have : x⁻¹ = x ^ (orderOf x - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
            rw [this]; exact H.pow_mem hx _ }
      refine ⟨K, fun _ => Iff.rfl, fun h => hu ?_⟩
      ext g
      simp only [mem_univ, iff_true]
      change g ∈ K
      rw [h]; trivial
    have e : {H : Subgroup (QuaternionGroup 2) // H ≠ ⊤} ≃ T := by
      classical
      refine Equiv.ofBijective (fun H => ⟨univ.filter (· ∈ H.1), ?_⟩) ⟨?_, ?_⟩
      · refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_, ?_, ?_⟩
        · simp [one_mem]
        · intro a ha b hb
          simp only [mem_filter, mem_univ, true_and] at ha hb ⊢
          exact mul_mem ha hb
        · intro h
          exact H.2 (eq_top_iff.2 fun g _ => by
            have : g ∈ univ.filter (· ∈ H.1) := by rw [h]; exact mem_univ g
            exact (mem_filter.1 this).2)
      · intro H K h
        apply Subtype.ext
        ext g
        have := Finset.ext_iff.1 (congrArg Subtype.val h) g
        simpa using this
      · rintro ⟨s, hs⟩
        obtain ⟨H, hH, ht⟩ := key s hs
        refine ⟨⟨H, ht⟩, Subtype.ext ?_⟩
        ext g
        simp [hH]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, cT]
  · intro p n _ G _ hG _ h
    have : Finite G := Nat.finite_of_card_ne_zero
      (by rw [hG]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have pg := IsPGroup.of_card hG
    obtain ⟨M, _, hu⟩ := h
    apply CyclicByMaximalSubgroups.cyclic_of_one_maximal
    exact Finite.card_le_one_iff_subsingleton.2 ⟨fun A B => Subtype.ext
      ((hu _ (coatom_index pg A.2)).trans (hu _ (coatom_index pg B.2)).symm)⟩
  · have d4 : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl
    have z4 : ∀ g : DihedralGroup 4, (∀ h, h * g = g * h) ↔ g = 1 ∨ g = .r 2 := by decide
    have z (g) : g ∈ center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2 := by
      rw [mem_center_iff]; exact z4 g
    have cz : Nat.card (center (DihedralGroup 4)) = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight z), Nat.card_eq_fintype_card]; decide
    refine ⟨⟨d4, isCyclic_of_prime_card cz, z, ?_⟩, ?_⟩
    · apply nsub_of_elements Nat.prime_two
      exact involutions_dihedral (n := 3) (by omega)
    obtain ⟨size, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    have : Finite (Modular 2 4 (by omega)) := Nat.finite_of_card_ne_zero (by rw [size]; norm_num)
    obtain ⟨-, -, ⟨hz, hc, -⟩, -⟩ := ModularGroupProperties.part_one (p := 2) (by omega) size hy
    refine ⟨size, ?_, hc, ?_⟩
    · rw [hz]; infer_instance
    · apply nsub_of_elements Nat.prime_two
      exact involutions_modular (n := 4) (by omega)
  · intro p _ G _ _ _ pg
    have pr : p.Prime := Fact.out
    have : Nontrivial (center G) := pg.center_nontrivial
    obtain ⟨k, hk, hc⟩ := (pg.to_subgroup (center G)).nontrivial_iff_card.1 this
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center G) p (hc ▸ dvd_pow_self p hk.ne')
    have cz : Nat.card (zpowers (z : G)) = p := by rw [Nat.card_zpowers, orderOf_coe, hz]
    constructor
    · intro h
      have t := PairWithACentralSubgroup.pair_with_a_central_subgroup pr pg
      have q : ∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsCyclic H :=
        (t.out 1 2).1 h
      refine ⟨q (center G) fun a ha b _ => ?_, fun g hg => ?_⟩
      · exact (mem_center_iff.1 ha b).symm
      · have : zpowers g = zpowers (z : G) := h.unique ((Nat.card_zpowers g).trans hg) cz
        have m : g ∈ zpowers (z : G) := this ▸ mem_zpowers g
        exact zpowers_le.2 z.2 m
    · rintro ⟨cyc, inz⟩
      refine ⟨zpowers (z : G), cz, fun Q hQ => ?_⟩
      have le (R : Subgroup G) (hR : Nat.card R = p) : R ≤ center G := by
        intro g hg
        by_cases g1 : g = 1
        · rw [g1]; exact one_mem _
        exact inz g (Subgroups.generator pr hR hg g1).1
      have size (R : Subgroup G) (hR : Nat.card R = p) : Nat.card (R.subgroupOf (center G)) = p :=
        (Nat.card_congr (subgroupOfEquivOfLe (le R hR)).toEquiv).trans hR
      have := CyclicByMaximalSubgroups.unique_of_order (G := center G)
        ((size Q hQ).trans (size _ cz).symm)
      have := congrArg (Subgroup.map (center G).subtype) this
      rwa [map_subgroupOf_eq_of_le (le Q hQ), map_subgroupOf_eq_of_le (le _ cz)] at this
  · refine ⟨fun p _ G _ _ pg h H hH => unique_in_subgroup pg h H hH, u8, ?_, ?_⟩
    · have cen : ∀ g : QuaternionGroup 2, (g = 1 ∨ g = .a 2) → ∀ h, h * g = g * h := by decide
      let N : Subgroup (QuaternionGroup 2) := zpowers (.a 2)
      have o : orderOf (.a 2 : QuaternionGroup 2) = 2 := orderOf_eq_prime (by decide) (by decide)
      have cN : Nat.card N = 2 := (Nat.card_zpowers _).trans o
      have mem (g) : g ∈ N ↔ g = 1 ∨ g = .a 2 := by
        constructor
        · intro hg
          obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
          rw [← zpow_mod_orderOf, o]
          rcases Int.emod_two_eq_zero_or_one k with e | e
          · left; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_zero]
          · right; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, e, zpow_one]
        · rintro (rfl | rfl)
          exacts [one_mem _, mem_zpowers _]
      have nN : N.Normal := ⟨fun g hg h => by
        rw [cen g ((mem g).1 hg), mul_inv_cancel_right]; exact hg⟩
      have cQ : Nat.card (QuaternionGroup 2 ⧸ N) = 4 := by
        have h := N.card_eq_card_quotient_mul_card_subgroup
        rw [q8, cN] at h; omega
      have sq (u : QuaternionGroup 2 ⧸ N) : u ^ 2 = 1 := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem]
        revert g; decide
      have : Finite (QuaternionGroup 2 ⧸ N) := Nat.finite_of_card_ne_zero (by rw [cQ]; omega)
      have ncQ : ¬ IsCyclic (QuaternionGroup 2 ⧸ N) := by
        rw [isCyclic_iff_exists_orderOf_eq_natCard]
        rintro ⟨g, hg⟩
        have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (sq g))
        omega
      refine ⟨N, nN, mem,
        PairWithACentralSubgroup.square_of_not_isCyclic Nat.prime_two (by rw [cQ]; rfl) ncQ, ?_⟩
      apply nsub_of_elements Nat.prime_two
      rw [Subgroups.all_others Nat.prime_two fun x hx => orderOf_eq_prime (sq x) hx, cQ]
    · intro n hn N _ hN h
      obtain ⟨P, hP, hu⟩ := h
      have : NeZero (2 ^ (n - 2)) := ⟨by positivity⟩
      have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨t, ht⟩ := exists_ne (1 : P)
      have t1 : (t : QuaternionGroup (2 ^ (n - 2)) ⧸ N) ≠ 1 := fun h => ht (Subtype.ext h)
      refine quaternion_quotient hn rfl N hN t fun u hu2 => ?_
      have e : zpowers u = P := hu _ ((Nat.card_zpowers u).trans hu2)
      have m : u ∈ P := e ▸ mem_zpowers u
      have u1 : u ≠ 1 := fun h => by rw [h, orderOf_one] at hu2; omega
      by_contra ne
      have c : Nat.card {x : P // x ≠ 1} = 1 := by rw [Subgroups.others, hP]
      have s := (Nat.card_eq_one_iff_unique.1 c).1
      have := s.elim ⟨⟨u, m⟩, fun h => u1 (congrArg Subtype.val h)⟩ ⟨t, ht⟩
      exact ne (congrArg (fun w : {x : P // x ≠ 1} => (w.1.1 : QuaternionGroup (2 ^ (n - 2)) ⧸ N)) this)

/-! ### The subgroups of `Q₃₂` -/

/-- Counting subgroups through a list of their underlying sets. -/
lemma count_by_sets {G : Type*} [Group G] [Fintype G] [DecidableEq G] (T : Finset (Finset G))
    (sub : ∀ s ∈ T, (1 : G) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s)
    (all : ∀ H : Subgroup G, ∃ s ∈ T, ∀ g, g ∈ H ↔ g ∈ s)
    (P : Finset G → Prop) [DecidablePred P] (Q : Subgroup G → Prop)
    (PQ : ∀ (H : Subgroup G) (s : Finset G), (∀ g, g ∈ H ↔ g ∈ s) → (Q H ↔ P s)) :
    Nat.card {H : Subgroup G // Q H} = (T.filter P).card := by
  classical
  have key (s : Finset G) (hs : s ∈ T) : ∃ H : Subgroup G, ∀ g, g ∈ H ↔ g ∈ s := by
    obtain ⟨h1, hm⟩ := sub s hs
    let H : Submonoid G := { carrier := s, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb }
    refine ⟨{ H with inv_mem' := fun {x} hx => ?_ }, fun _ => Iff.rfl⟩
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [this]; exact H.pow_mem hx _
  have mem (H : Subgroup G) : univ.filter (· ∈ H) ∈ T := by
    obtain ⟨s, hs, h⟩ := all H
    have : univ.filter (· ∈ H) = s := by ext g; simp [h]
    rwa [this]
  have e : {H : Subgroup G // Q H} ≃ T.filter P := by
    refine Equiv.ofBijective (fun H => ⟨univ.filter (· ∈ H.1), mem_filter.2
      ⟨mem _, (PQ _ _ (fun g => by simp)).1 H.2⟩⟩) ⟨?_, ?_⟩
    · intro H K h
      apply Subtype.ext
      ext g
      have := Finset.ext_iff.1 (congrArg Subtype.val h) g
      simpa using this
    · rintro ⟨s, hs⟩
      obtain ⟨hT, hP⟩ := mem_filter.1 hs
      obtain ⟨H, hH⟩ := key s hT
      refine ⟨⟨H, (PQ H s hH).2 hP⟩, Subtype.ext ?_⟩
      ext g
      simp [hH]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

abbrev Q32 := QuaternionGroup 8

/-- The set `{a^(mk)} ∪ {xa (j + mk)}`. -/
def qset (k : ZMod 16) (o : Option (ZMod 16)) : Finset Q32 :=
  (univ.image fun m : ZMod 16 => (QuaternionGroup.a (m * k) : Q32)) ∪
    o.elim ∅ fun j => univ.image fun m : ZMod 16 => (QuaternionGroup.xa (j + m * k) : Q32)

def qlist : Finset (Finset Q32) :=
  ((({0, 1, 2, 4, 8} : Finset (ZMod 16)) ×ˢ (univ : Finset (Option (ZMod 16)))).image
    fun w => qset w.1 w.2).filter fun s => (1 : Q32) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

lemma qlist_all (H : Subgroup Q32) : ∃ s ∈ qlist, ∀ g, g ∈ H ↔ g ∈ s := by
  classical
  let I : AddSubgroup (ZMod 16) :=
    { carrier := {i | (QuaternionGroup.a i : Q32) ∈ H}
      zero_mem' := H.one_mem
      add_mem' := fun {i j} hi hj => by
        change (QuaternionGroup.a (i + j) : Q32) ∈ H
        rw [← QuaternionGroup.a_mul_a]; exact H.mul_mem hi hj
      neg_mem' := fun {i} hi => by
        change (QuaternionGroup.a (-i) : Q32) ∈ H
        exact H.inv_mem hi }
  have hI (i) : i ∈ I ↔ (QuaternionGroup.a i : Q32) ∈ H := Iff.rfl
  obtain ⟨k0, hk0⟩ : ∃ k0, AddSubgroup.zmultiples k0 = I := by
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := I)
    refine ⟨g.1, le_antisymm (AddSubgroup.zmultiples_le.2 g.2) fun i hi => ?_⟩
    obtain ⟨z, hz⟩ := hg ⟨i, hi⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  have red : ∀ k0 : ZMod 16, ∃ k ∈ ({0, 1, 2, 4, 8} : Finset (ZMod 16)),
      ∀ i : ZMod 16, (∃ m : ZMod 16, m * k = i) ↔ ∃ m : ZMod 16, m * k0 = i := by
    decide +kernel
  obtain ⟨k, hk, hkk⟩ := red k0
  have inI (i) : (QuaternionGroup.a i : Q32) ∈ H ↔ ∃ m : ZMod 16, m * k = i := by
    rw [← hI, ← hk0, hkk, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz⟩; exact ⟨z, by rw [← zsmul_eq_mul]; exact hz⟩
    · rintro ⟨m, hm⟩
      exact ⟨(m.val : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hm⟩
  obtain ⟨o, ho⟩ : ∃ o : Option (ZMod 16), ∀ j,
      (QuaternionGroup.xa j : Q32) ∈ H ↔ ∃ j0, o = some j0 ∧ ∃ m : ZMod 16, j0 + m * k = j := by
    by_cases h : ∃ j0, (QuaternionGroup.xa j0 : Q32) ∈ H
    · obtain ⟨j0, hj0⟩ := h
      refine ⟨some j0, fun j => ?_⟩
      have e : (QuaternionGroup.xa j : Q32) =
          QuaternionGroup.xa j0 * QuaternionGroup.a (j - j0) := by
        rw [QuaternionGroup.xa_mul_a, add_sub_cancel]
      rw [e, Subgroup.mul_mem_cancel_left H hj0, inI]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨j0, rfl, m, by rw [hm, add_sub_cancel]⟩
      · rintro ⟨_, h, m, hm⟩
        cases h
        exact ⟨m, by rw [← hm, add_sub_cancel_left]⟩
    · exact ⟨none, fun j => ⟨fun hj => (h ⟨j, hj⟩).elim, fun ⟨_, e, _⟩ => by cases e⟩⟩
  have eq (g : Q32) : g ∈ H ↔ g ∈ qset k o := by
    unfold qset
    cases g with
    | a i =>
      rw [inI, mem_union]
      cases o <;> simp
    | xa j =>
      rw [ho, mem_union]
      cases o <;> simp
  refine ⟨qset k o, mem_filter.2 ⟨mem_image.2 ⟨(k, o), mem_product.2 ⟨hk, mem_univ _⟩, rfl⟩,
    (eq 1).1 H.one_mem, fun a ha b hb => (eq _).1 (H.mul_mem ((eq a).2 ha) ((eq b).2 hb))⟩, eq⟩

lemma q_count (P : Finset Q32 → Prop) [DecidablePred P] (Q : Subgroup Q32 → Prop)
    (PQ : ∀ (H : Subgroup Q32) (s : Finset Q32), (∀ g, g ∈ H ↔ g ∈ s) → (Q H ↔ P s)) :
    Nat.card {H : Subgroup Q32 // Q H} = (qlist.filter P).card :=
  count_by_sets qlist (fun _ h => (mem_filter.1 h).2) qlist_all P Q PQ

lemma card_of_set {G : Type*} [Group G] {H : Subgroup G} {s : Finset G}
    (h : ∀ g, g ∈ H ↔ g ∈ s) : Nat.card H = s.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma cyclic_of_set {G : Type*} [Group G] [Finite G] {H : Subgroup G} {s : Finset G}
    (h : ∀ g, g ∈ H ↔ g ∈ s) :
    IsCyclic H ↔ ∃ g ∈ s, ∀ m ∈ range s.card, 0 < m → g ^ m ≠ 1 := by
  rw [isCyclic_iff_exists_orderOf_eq_natCard, card_of_set h]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.1, (h _).1 g.2, fun m hm m0 e => ?_⟩
    rw [← orderOf_coe] at hg
    have := Nat.le_of_dvd m0 (orderOf_dvd_of_pow_eq_one e)
    rw [mem_range] at hm; omega
  · rintro ⟨g, hg, hn⟩
    refine ⟨⟨g, (h _).2 hg⟩, ?_⟩
    rw [orderOf_mk]
    have le : orderOf g ≤ s.card := by
      have := _root_.orderOf_le_card (x := (⟨g, (h _).2 hg⟩ : H))
      rwa [orderOf_mk, card_of_set h] at this
    by_contra ne
    exact hn _ (mem_range.2 (by omega)) (orderOf_pos g) (pow_orderOf_eq_one g)

set_option maxHeartbeats 2000000 in
/-- x.grp.pgroups.unique-subgroup-of-order-p.02.solution -/
theorem unique_subgroup_02 :
    (Nat.card Q32 = 32 ∧
      Nat.card {g : Q32 // orderOf g = 1} = 1 ∧ Nat.card {g : Q32 // orderOf g = 2} = 1 ∧
      Nat.card {g : Q32 // orderOf g = 4} = 18 ∧ Nat.card {g : Q32 // orderOf g = 8} = 4 ∧
      Nat.card {g : Q32 // orderOf g = 16} = 8 ∧
      (∀ j, orderOf (QuaternionGroup.xa j : Q32) = 4)) ∧
    (Nat.card {H : Subgroup Q32 // Nat.card H = 1} = 1 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 2} = 1 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 4} = 9 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 8} = 5 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 16} = 3 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 32} = 1 ∧
      Nat.card (Subgroup Q32) = 20) ∧
    ((∀ H : Subgroup Q32, Nat.card H = 4 → IsCyclic H) ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 8 ∧ IsCyclic H} = 1 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 8 ∧ Nonempty (H ≃* QuaternionGroup 2)} = 4 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 16 ∧ IsCyclic H} = 1 ∧
      Nat.card {H : Subgroup Q32 // Nat.card H = 16 ∧ Nonempty (H ≃* QuaternionGroup 4)} = 2) := by
  have card : Nat.card Q32 = 32 := card_quaternion (n := 5) (by omega)
  have ord (k : ℕ) (hk : 0 < k) : Nat.card {g : Q32 // orderOf g = k} =
      (univ.filter fun g : Q32 => g ^ k = 1 ∧ ∀ m ∈ range k, 0 < m → g ^ m ≠ 1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp [orderOf_eq_iff hk]
  have cnt (m : ℕ) : Nat.card {H : Subgroup Q32 // Nat.card H = m} =
      (qlist.filter fun s => s.card = m).card :=
    q_count _ _ fun H s h => by rw [card_of_set h]
  have cyc (m : ℕ) : Nat.card {H : Subgroup Q32 // Nat.card H = m ∧ IsCyclic H} =
      (qlist.filter fun s => s.card = m ∧ ∃ g ∈ s, ∀ i ∈ range s.card, 0 < i → g ^ i ≠ 1).card :=
    q_count _ _ fun H s h => by rw [card_of_set h, cyclic_of_set h]
  have u2 : ∃! P : Subgroup Q32, Nat.card P = 2 :=
    unique_iff_nsub.2 (nsub_of_elements Nat.prime_two (involutions_quaternion (n := 5) (by omega)))
  have pg : IsPGroup 2 Q32 := IsPGroup.of_card (n := 5) card
  have quat (H : Subgroup Q32) (k : ℕ) (hk : 1 ≤ k) (hc : Nat.card H = 2 ^ k) :
      IsCyclic H ∨ Nonempty (H ≃* QuaternionGroup (2 ^ (k - 2))) := by
    have ne : H ≠ ⊥ := by
      intro h
      rw [h, card_bot] at hc
      have := Nat.one_lt_two_pow (n := k) (by omega)
      omega
    rcases UniqueInvolution.ofUniqueSubgroup hc hk (unique_in_subgroup pg u2 H ne) with c | ⟨_, q⟩
    exacts [Or.inl c, Or.inr q]
  have notcyc (k : ℕ) (hk : 2 ≤ k) : ¬ IsCyclic (QuaternionGroup (2 ^ (k + 1 - 2))) := by
    intro c
    have h1 : 2 ≤ 2 ^ (k + 1 - 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have : NeZero (2 ^ (k + 1 - 2)) := ⟨by positivity⟩
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.1 c
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card] at hg
    cases g with
    | a i =>
      have : orderOf (QuaternionGroup.a i : QuaternionGroup (2 ^ (k + 1 - 2))) ∣
          2 * 2 ^ (k + 1 - 2) := by
        apply orderOf_dvd_of_pow_eq_one
        rw [show (QuaternionGroup.a i : QuaternionGroup (2 ^ (k + 1 - 2))) =
          QuaternionGroup.a 1 ^ i.val by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]]
        have one : (QuaternionGroup.a 1 : QuaternionGroup (2 ^ (k + 1 - 2))) ^
            (2 * 2 ^ (k + 1 - 2)) = 1 := by
          have h := pow_orderOf_eq_one
            (QuaternionGroup.a 1 : QuaternionGroup (2 ^ (k + 1 - 2)))
          rwa [QuaternionGroup.orderOf_a_one] at h
        rw [pow_right_comm, one, one_pow]
      have := Nat.le_of_dvd (by positivity) this
      omega
    | xa i =>
      rw [QuaternionGroup.orderOf_xa] at hg
      omega
  have split (k : ℕ) (hk : 2 ≤ k) :
      Nat.card {H : Subgroup Q32 // Nat.card H = 2 ^ (k + 1) ∧
          Nonempty (H ≃* QuaternionGroup (2 ^ (k + 1 - 2)))} +
        Nat.card {H : Subgroup Q32 // Nat.card H = 2 ^ (k + 1) ∧ IsCyclic H} =
      Nat.card {H : Subgroup Q32 // Nat.card H = 2 ^ (k + 1)} := by
    classical
    have excl (H : Subgroup Q32) (c : IsCyclic H)
        (q : Nonempty (H ≃* QuaternionGroup (2 ^ (k + 1 - 2)))) : False := by
      obtain ⟨e⟩ := q
      exact notcyc k hk (e.isCyclic.1 c)
    rw [← Nat.card_sum]
    refine Nat.card_congr (Equiv.ofBijective
      (Sum.elim (fun H => ⟨H.1, H.2.1⟩) (fun H => ⟨H.1, H.2.1⟩)) ⟨?_, ?_⟩)
    · rintro (⟨H, h⟩ | ⟨H, h⟩) (⟨K, h'⟩ | ⟨K, h'⟩) e
      all_goals have e : H = K := congrArg Subtype.val e
      all_goals subst e
      · rfl
      · exact (excl H h'.2 h.2).elim
      · exact (excl H h.2 h'.2).elim
      · rfl
    · rintro ⟨H, h⟩
      rcases quat H (k + 1) (by omega) h with c | q
      · exact ⟨.inr ⟨H, h, c⟩, rfl⟩
      · exact ⟨.inl ⟨H, h, q⟩, rfl⟩
  have c8 : Nat.card {H : Subgroup Q32 // Nat.card H = 8} = 5 := by rw [cnt]; decide +kernel
  have c16 : Nat.card {H : Subgroup Q32 // Nat.card H = 16} = 3 := by rw [cnt]; decide +kernel
  have y8 : Nat.card {H : Subgroup Q32 // Nat.card H = 8 ∧ IsCyclic H} = 1 := by
    rw [cyc]; decide +kernel
  have y16 : Nat.card {H : Subgroup Q32 // Nat.card H = 16 ∧ IsCyclic H} = 1 := by
    rw [cyc]; decide +kernel
  refine ⟨⟨card, ?_, ?_, ?_, ?_, ?_, fun j => QuaternionGroup.orderOf_xa j⟩,
    ⟨by rw [cnt]; decide +kernel, by rw [cnt]; decide +kernel, by rw [cnt]; decide +kernel, c8, c16,
      by rw [cnt]; decide +kernel, ?_⟩, fun H h => ?_, y8, ?_, y16, ?_⟩
  · rw [ord _ (by omega)]; decide +kernel
  · rw [ord _ (by omega)]; decide +kernel
  · rw [ord _ (by omega)]; decide +kernel
  · rw [ord _ (by omega)]; decide +kernel
  · rw [ord _ (by omega)]; decide +kernel
  · have all : Nat.card {H : Subgroup Q32 // True} = qlist.card := by
      rw [q_count (fun _ => True) (fun _ => True) (fun _ _ _ => Iff.rfl),
        filter_true_of_mem (fun _ _ => trivial)]
    rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (α := Subgroup Q32) (p := fun _ => True)
      (fun _ => trivial)), all]
    decide +kernel
  · rcases quat H 2 (by omega) h with c | ⟨⟨e⟩⟩
    · exact c
    · have : IsCyclic (QuaternionGroup (2 ^ (2 - 2))) := by
        refine isCyclic_of_orderOf_eq_card (QuaternionGroup.xa 0) ?_
        rw [QuaternionGroup.orderOf_xa, Nat.card_eq_fintype_card, QuaternionGroup.card]
        rfl
      exact e.isCyclic.2 this
  · have h : Nat.card {H : Subgroup Q32 // Nat.card H = 8 ∧ Nonempty (H ≃* QuaternionGroup 2)} +
        Nat.card {H : Subgroup Q32 // Nat.card H = 8 ∧ IsCyclic H} =
        Nat.card {H : Subgroup Q32 // Nat.card H = 8} := split 2 le_rfl
    omega
  · have h : Nat.card {H : Subgroup Q32 // Nat.card H = 16 ∧ Nonempty (H ≃* QuaternionGroup 4)} +
        Nat.card {H : Subgroup Q32 // Nat.card H = 16 ∧ IsCyclic H} =
        Nat.card {H : Subgroup Q32 // Nat.card H = 16} := split 3 (by omega)
    omega

/-! ### Groups of order 16 -/

/-- The automorphisms by which `C₄` acts on `C₄`, a generator inverting. -/
def invAct : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) where
  toFun b := (MulEquiv.inv (Multiplicative (ZMod 4))) ^ b.toAdd.val
  map_one' := rfl
  map_mul' a b := by
    have four : (MulEquiv.inv (Multiplicative (ZMod 4))) ^ 4 = 1 := by
      refine MulEquiv.ext fun x => ?_
      change ((((x⁻¹)⁻¹)⁻¹)⁻¹ : Multiplicative (ZMod 4)) = x
      simp
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ four]

abbrev C4C4 := Multiplicative (ZMod 4) ⋊[invAct] Multiplicative (ZMod 4)

instance : Fintype C4C4 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
instance : DecidableEq C4C4 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => SemidirectProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- x.grp.pgroups.unique-subgroup-of-order-p.06.solution -/
theorem unique_subgroup_06 :
    -- (a)
    ((∀ (G : Type*) [Group G], Nat.card G = 16 →
        (Nat.card {g : G // orderOf g = 2} = 1 ↔
          IsCyclic G ∨ Nonempty (G ≃* QuaternionGroup 4))) ∧
      (Nat.card (Multiplicative (ZMod 16)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 16) // orderOf g = 2} = 1) ∧
      (Nat.card (QuaternionGroup 4) = 16 ∧ Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1) ∧
      ¬ IsCyclic (QuaternionGroup 4)) ∧
    -- (b): orders and involutions
    ((Nat.card (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) // orderOf g = 2} = 3) ∧
      (Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) // orderOf g = 2} = 3) ∧
      (Nat.card (Modular 2 4 (by omega)) = 16 ∧
        Nat.card {g : Modular 2 4 (by omega) // orderOf g = 2} = 3) ∧
      (Nat.card C4C4 = 16 ∧ Nat.card {g : C4C4 // orderOf g = 2} = 3 ∧
        Nat.card {g : C4C4 // orderOf g = 1} = 1 ∧ Nat.card {g : C4C4 // orderOf g = 4} = 12) ∧
      (Nat.card (Multiplicative (ZMod 2) × QuaternionGroup 2) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 2) × QuaternionGroup 2 // orderOf g = 2} = 3)) ∧
    -- (b): no two are isomorphic
    (IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* C4C4) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (C4C4 ≃* Multiplicative (ZMod 2) × QuaternionGroup 2)) ∧
    -- (c)
    (∀ (G : Type*) [Group G], IsPGroup 2 G → Nat.card {g : G // orderOf g = 2} = 3 →
      ∃ V : Subgroup G, V.Normal ∧ (∀ g, g ∈ V ↔ g = 1 ∨ orderOf g = 2) ∧ IsKleinFour V) := by
  have q16 : Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1 :=
    involutions_quaternion (n := 4) (by omega)
  have cq16 : Nat.card (QuaternionGroup 4) = 16 := card_quaternion (n := 4) (by omega)
  have el {G : Type} [Group G] [Fintype G] [DecidableEq G] (c : ℕ)
      (h : (univ.filter fun g : G => g ^ 2 = 1 ∧ g ≠ 1).card = c) :
      Nat.card {g : G // orderOf g = 2} = c := by
    rw [elements_of_filter 2 Nat.prime_two, h]
  have nc16 : ¬ IsCyclic (QuaternionGroup 4) := by
    rw [isCyclic_iff_exists_orderOf_eq_natCard]
    rintro ⟨g, hg⟩
    rw [cq16] at hg
    have key : ∀ g : QuaternionGroup 4, g ^ 8 = 1 := by decide
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (key g))
    rw [hg] at this; omega
  have c16 : Nat.card (Multiplicative (ZMod 16)) = 16 := Nat.card_zmod 16
  refine ⟨⟨fun G _ hG => ?_, ⟨c16, el _ (by decide +kernel)⟩, ⟨cq16, q16⟩, nc16⟩, ?_, ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have iff1 : Nat.card {g : G // orderOf g = 2} = 1 ↔ ∃! P : Subgroup G, Nat.card P = 2 := by
      have b := Subgroups.blocks G Nat.prime_two
      change Nat.card {g : G // orderOf g = 2} = nsub G 2 * (2 - 1) at b
      rw [unique_iff_nsub, b, show 2 - 1 = 1 from rfl, mul_one]
    rw [iff1, Classification.equivalence (p := 2) (n := 4) (by omega) hG]
    exact ⟨fun h => h.imp_right fun h => h.2.2, fun h => h.imp_right fun h => ⟨rfl, by omega, h⟩⟩
  · obtain ⟨size, -⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    refine ⟨⟨by rw [Nat.card_eq_fintype_card]; rfl, el _ (by decide +kernel)⟩,
      ⟨by rw [Nat.card_eq_fintype_card]; rfl, el _ (by decide +kernel)⟩,
      ⟨size, involutions_modular (n := 4) (by omega)⟩,
      ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, el _ (by decide +kernel), ?_, ?_⟩,
      ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, el _ (by decide +kernel)⟩⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : C4C4 => orderOf_eq_one_iff)]
      simp
    · have e (g : C4C4) : orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
        constructor
        · intro h
          refine ⟨(congrArg (g ^ ·) h).symm.trans (pow_orderOf_eq_one g), fun h2 => ?_⟩
          have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
          omega
        · rintro ⟨h4, h2⟩
          exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      decide +kernel
  · obtain ⟨_, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    have ox : orderOf x = 8 := hy.order
    have mx8 : ¬ ∀ g : Modular 2 4 (by omega), g ^ 4 = 1 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (h x))
      omega
    have mnc : ¬ ∀ a b : Modular 2 4 (Nat.le_succ 3), a * b = b * a := by
      intro h
      have e : (1 + ((2 : ℕ) : ℤ) ^ (4 - 2)) = ((5 : ℕ) : ℤ) := by norm_num
      have a := hy.act.trans ((congrArg (x ^ ·) e).trans (zpow_natCast x 5))
      rw [h y x, mul_inv_cancel_right] at a
      have : x ^ 4 = 1 := mul_right_cancel (b := x) (by rw [one_mul, ← pow_succ]; exact a.symm)
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
      omega
    have comm {A B : Type} [Group A] [Group B] (e : A ≃* B) (h : ∀ a b : A, a * b = b * a) :
        ∀ a b : B, a * b = b * a := by
      intro a b
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [← map_mul, ← map_mul, h]
    have four {A B : Type} [Group A] [Group B] (e : A ≃* B) (h : ∀ a : A, a ^ 4 = 1) :
        ∀ b : B, b ^ 4 = 1 := by
      intro b
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [← map_pow, h, map_one]
    have sq {A B : Type} [Group A] [Group B] (e : A ≃* B)
        (h : ∀ a b : A, a ^ 2 ≠ 1 → b ^ 2 ≠ 1 → a ^ 2 = b ^ 2) :
        ∀ a b : B, a ^ 2 ≠ 1 → b ^ 2 ≠ 1 → a ^ 2 = b ^ 2 := by
      intro a b
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      intro ha hb
      rw [← map_pow, ← map_pow, h a b (fun h => ha (by rw [← map_pow, h, map_one]))
        (fun h => hb (by rw [← map_pow, h, map_one]))]
    have a1 : ∀ a b : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), a * b = b * a :=
      fun a b => mul_comm a b
    have a2 : ∀ a b : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), a * b = b * a :=
      fun a b => mul_comm a b
    have n4 : ¬ ∀ a b : C4C4, a * b = b * a := by decide +kernel
    have n5 : ¬ ∀ a b : Multiplicative (ZMod 2) × QuaternionGroup 2, a * b = b * a := by
      decide +kernel
    have f1 : ¬ ∀ a : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), a ^ 4 = 1 := by
      decide +kernel
    have f2 : ∀ a : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), a ^ 4 = 1 := by
      decide +kernel
    have f4 : ∀ a : C4C4, a ^ 4 = 1 := by decide +kernel
    have f5 : ∀ a : Multiplicative (ZMod 2) × QuaternionGroup 2, a ^ 4 = 1 := by decide +kernel
    have s4 : ¬ ∀ a b : C4C4, a ^ 2 ≠ 1 → b ^ 2 ≠ 1 → a ^ 2 = b ^ 2 := by decide +kernel
    have s5 : ∀ a b : Multiplicative (ZMod 2) × QuaternionGroup 2,
        a ^ 2 ≠ 1 → b ^ 2 ≠ 1 → a ^ 2 = b ^ 2 := by decide +kernel
    exact ⟨⟨fun e => f1 (four e.symm f2)⟩, ⟨fun e => mnc (comm e a1)⟩, ⟨fun e => n4 (comm e a1)⟩,
      ⟨fun e => n5 (comm e a1)⟩, ⟨fun e => mnc (comm e a2)⟩, ⟨fun e => n4 (comm e a2)⟩,
      ⟨fun e => n5 (comm e a2)⟩, ⟨fun e => mx8 (four e.symm f4)⟩, ⟨fun e => mx8 (four e.symm f5)⟩,
      ⟨fun e => s4 (sq e.symm s5)⟩⟩
  · intro G _ pg h3
    have fin : Finite {g : G // orderOf g = 2} := Nat.finite_of_card_ne_zero (by omega)
    have sqone (g : G) : g ^ 2 = 1 ↔ g = 1 ∨ orderOf g = 2 := by
      constructor
      · intro h
        by_cases g1 : g = 1
        · exact Or.inl g1
        · exact Or.inr (orderOf_eq_prime h g1)
      · rintro (rfl | h)
        · exact one_pow _
        · exact (congrArg (g ^ ·) h).symm.trans (pow_orderOf_eq_one g)
    have commute (u v : G) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) : u * v = v * u := by
      rcases (sqone u).1 hu with rfl | ou
      · rw [one_mul, mul_one]
      have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hu])
      have vi : v⁻¹ = v := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hv])
      set w := u * v with hw
      have conj : u * w * u⁻¹ = w⁻¹ := by
        rw [hw, mul_inv_rev, ui, vi, ← mul_assoc u u v, ← pow_two, hu, one_mul]
      have w2 : w ^ 2 = 1 := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 pg w
        rcases Nat.lt_or_ge k 2 with h | h
        · apply orderOf_dvd_iff_pow_eq_one.1
          rw [hk]; exact pow_dvd_pow 2 (show k ≤ 1 by omega)
        exfalso
        have four : 4 ≤ orderOf w := by
          rw [hk]
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos h
        have inv (i : ℕ) : orderOf (u * w ^ i) = 2 := by
          refine orderOf_eq_prime ?_ fun e => ?_
          · have : u * w ^ i * u⁻¹ = (w ^ i)⁻¹ := by
              rw [← conj_pow, conj, inv_pow]
            rw [ui] at this
            rw [pow_two, ← mul_assoc, this, inv_mul_cancel]
          · have uw : u = (w ^ i)⁻¹ := eq_inv_of_mul_eq_one_left e
            have c : u * w * u⁻¹ = w := by
              rw [uw, inv_inv, ((Commute.refl w).pow_left i).inv_left.eq, mul_assoc,
                inv_mul_cancel, mul_one]
            have : w * w = 1 := by
              conv_lhs => arg 1; rw [← c, conj]
              rw [inv_mul_cancel]
            rw [← pow_two] at this
            have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
            omega
        let f : Fin 4 → {g : G // orderOf g = 2} := fun i => ⟨u * w ^ (i : ℕ), inv _⟩
        have finj : Function.Injective f := by
          intro i j e
          have e' := mul_left_cancel (congrArg Subtype.val e)
          exact Fin.ext (pow_injOn_Iio_orderOf (x := w) (Set.mem_Iio.2 (by omega))
            (Set.mem_Iio.2 (by omega)) e')
        have := Nat.card_le_card_of_injective f finj
        rw [Nat.card_fin, h3] at this
        omega
      have wi : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by rw [← pow_two, w2])
      calc u * v = w := rfl
        _ = w⁻¹ := wi.symm
        _ = v * u := by rw [hw, mul_inv_rev, ui, vi]
    let V : Subgroup G :=
      { carrier := {g | g ^ 2 = 1}
        one_mem' := one_pow 2
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ 2 = 1
          rw [(show Commute a b from commute a b ha hb).mul_pow, show a ^ 2 = 1 from ha,
            show b ^ 2 = 1 from hb, one_mul]
        inv_mem' := fun {a} ha => by
          change a⁻¹ ^ 2 = 1
          rw [inv_pow, show a ^ 2 = 1 from ha, inv_one] }
    have mem (g) : g ∈ V ↔ g = 1 ∨ orderOf g = 2 := sqone g
    have cV : Nat.card V = 4 := by
      have e : {g : G // orderOf g = 2} ≃ {g : V // g ≠ 1} :=
        { toFun := fun g => ⟨⟨g.1, (mem _).2 (Or.inr g.2)⟩, fun h => by
            have : g.1 = 1 := congrArg Subtype.val h
            have o := g.2
            rw [this, orderOf_one] at o
            omega⟩
          invFun := fun g => ⟨g.1.1, ((mem _).1 g.1.2).resolve_left
            fun h => g.2 (Subtype.ext h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Finite {g : V // g ≠ 1} := Finite.of_equiv _ e
      have : Finite V := by
        classical
        exact Finite.of_equiv _ (Equiv.optionSubtypeNe (1 : V))
      rw [Nat.card_congr e, Subgroups.others] at h3
      have := Nat.card_pos (α := V)
      omega
    have nV : V.Normal := ⟨fun a ha g => by
      change (g * a * g⁻¹) ^ 2 = 1
      rw [conj_pow, show a ^ 2 = 1 from ha, mul_one, mul_inv_cancel]⟩
    refine ⟨V, nV, mem, ?_⟩
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨cV, ?_⟩
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg => ?_
    refine orderOf_eq_prime (Subtype.ext ?_) hg
    rw [SubmonoidClass.coe_pow]; exact g.2

/-! ### Find or show that none exists -/

/-- In a dihedral group of order at least `16` no normal subgroup is a Klein group. -/
lemma dihedral_no_klein {n : ℕ} (hn : 8 ≤ n) (V : Subgroup (DihedralGroup n)) [V.Normal] :
    ¬ IsKleinFour V := by
  intro k
  by_cases le : V ≤ zpowers (DihedralGroup.r 1)
  · exact IsKleinFour.not_isCyclic (G := V) (Subgroup.isCyclic_of_le le)
  obtain ⟨g, gV, gr⟩ := not_le_iff_exists_mem_notMem.1 le
  cases g with
  | r i =>
    have : NeZero n := ⟨by omega⟩
    exact gr ⟨(i.val : ℤ), by simp⟩
  | sr j =>
    have m : DihedralGroup.r 1 * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ *
        (DihedralGroup.sr j)⁻¹ ∈ V :=
      V.mul_mem (‹V.Normal›.conj_mem _ gV _) (V.inv_mem gV)
    have sq : ∀ v ∈ V, v ^ 2 = 1 := by
      intro v hv
      have h := Monoid.pow_exponent_eq_one (⟨v, hv⟩ : V)
      rw [k.exponent_two] at h
      exact congrArg Subtype.val h
    have h := sq _ m
    rw [DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, pow_two, DihedralGroup.r_mul_r, DihedralGroup.one_def] at h
    injection h with h
    have h4 : ((4 : ℕ) : ZMod n) = 0 := by
      have : ((4 : ℕ) : ZMod n) = 0 := by
        push_cast
        linear_combination h
      exact this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 4 n).1 h4)
    omega

/-- x.grp.pgroups.unique-subgroup-of-order-p.07.solution -/
theorem unique_subgroup_07 :
    -- (a)
    ((Nat.card (DihedralGroup 8) = 16 ∧ Nat.card {g : DihedralGroup 8 // orderOf g = 2} = 9 ∧
        ¬ IsCyclic (DihedralGroup 8) ∧ (∀ m, IsEmpty (DihedralGroup 8 ≃* QuaternionGroup m)) ∧
        ∀ V : Subgroup (DihedralGroup 8), V.Normal → ¬ IsKleinFour V) ∧
      (Nat.card (Semidihedral 4 (by omega)) = 16 ∧ ¬ IsCyclic (Semidihedral 4 (by omega)) ∧
        (∀ m, IsEmpty (Semidihedral 4 (by omega) ≃* QuaternionGroup m)) ∧
        ∀ V : Subgroup (Semidihedral 4 (by omega)), V.Normal → ¬ IsKleinFour V) ∧
      (∀ n, 8 ≤ n → ∀ V : Subgroup (DihedralGroup n), V.Normal → ¬ IsKleinFour V) ∧
      (∃ V : Subgroup (DihedralGroup 4), V.Normal ∧ IsKleinFour V)) ∧
    -- (b)
    (∀ (n : ℕ) (G : Type*) [Group G], Nat.card G = 3 ^ n →
      (∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsCyclic H) → IsCyclic G) ∧
    -- (c)
    ((Nat.card (Multiplicative (ZMod 3) × QuaternionGroup 2) = 24 ∧
        (¬ ∀ a b : Multiplicative (ZMod 3) × QuaternionGroup 2, a * b = b * a) ∧
        nsub (Multiplicative (ZMod 3) × QuaternionGroup 2) 2 = 1 ∧
        nsub (Multiplicative (ZMod 3) × QuaternionGroup 2) 3 = 1) ∧
      (Nat.card (QuaternionGroup 6) = 24 ∧ (¬ ∀ a b : QuaternionGroup 6, a * b = b * a) ∧
        nsub (QuaternionGroup 6) 2 = 1 ∧ nsub (QuaternionGroup 6) 3 = 1) ∧
      (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
        nsub (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 2 = 1 ∧
        nsub (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 3 = 4)) := by
  have d8 : Nat.card (DihedralGroup 8) = 16 := by rw [DihedralGroup.nat_card]
  have i8 : Nat.card {g : DihedralGroup 8 // orderOf g = 2} = 9 :=
    involutions_dihedral (n := 4) (by omega)
  have notq (G : Type) [Group G] [Finite G] (c : Nat.card G = 16)
      (i : Nat.card {g : G // orderOf g = 2} ≠ 1) (m : ℕ) : IsEmpty (G ≃* QuaternionGroup m) := by
    refine ⟨fun e => i ?_⟩
    have h := (Nat.card_congr e.toEquiv).symm.trans c
    have m4 : m = 4 := by
      rcases Nat.eq_zero_or_pos m with rfl | mp
      · have : Finite (QuaternionGroup 0) := Finite.of_equiv _ e.toEquiv
        have : Finite (ZMod 0) := Finite.of_injective
          (fun i => (QuaternionGroup.a i : QuaternionGroup 0)) fun _ _ h => by injection h
        exact (not_finite (ZMod 0)).elim
      have : NeZero m := ⟨mp.ne'⟩
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card] at h
      omega
    subst m4
    rw [involutions_congr e]
    exact involutions_quaternion (n := 4) (by omega)
  have notc (G : Type) [Group G] [Finite G] (i : Nat.card {g : G // orderOf g = 2} ≠ 1)
      (i0 : Nat.card {g : G // orderOf g = 2} ≠ 0) : ¬ IsCyclic G := by
    intro c
    have : ∃! P : Subgroup G, Nat.card P = 2 := by
      have : Nonempty {g : G // orderOf g = 2} := (Nat.card_ne_zero.1 i0).1
      obtain ⟨⟨g, hg⟩⟩ := this
      refine ⟨zpowers g, (Nat.card_zpowers g).trans hg, fun Q hQ => ?_⟩
      exact CyclicByMaximalSubgroups.unique_of_order (hQ.trans ((Nat.card_zpowers g).trans hg).symm)
    have b := Subgroups.blocks G Nat.prime_two
    change Nat.card {g : G // orderOf g = 2} = nsub G 2 * (2 - 1) at b
    rw [unique_iff_nsub.1 this] at b
    exact i b
  refine ⟨?_, ?_, ?_⟩
  · have sdc : Nat.card (Semidihedral 4 (by omega)) = 16 :=
      card_model (by omega) (semidihedral_admissible (by omega : 3 ≤ 4))
    have : Finite (Semidihedral 4 (by omega)) := Nat.finite_of_card_ne_zero (by rw [sdc]; norm_num)
    have isd : Nat.card {g : Semidihedral 4 (by omega) // orderOf g = 2} = 5 :=
      involutions_semidihedral (n := 4) (by omega)
    refine ⟨⟨d8, i8, notc _ (by omega) (by omega), notq _ d8 (by omega),
        fun V _ => dihedral_no_klein le_rfl V⟩,
      ⟨sdc, notc _ (by omega) (by omega), notq _ sdc (by omega), fun V nV k => ?_⟩,
      fun n hn V _ => dihedral_no_klein hn V, ?_⟩
    · obtain ⟨x, y, hp⟩ : ∃ x y : Semidihedral 4 (by omega),
          IsPair 2 4 x y (-1 + (2 : ℤ) ^ (4 - 2)) 0 := ⟨_, _, isPair_model _⟩
      have ox : orderOf x = 8 := hp.order
      by_cases le : V ≤ zpowers x
      · have : IsCyclic (zpowers x) := Subgroup.isCyclic_zpowers x
        exact IsKleinFour.not_isCyclic (G := V) (Subgroup.isCyclic_of_le le)
      obtain ⟨g, gV, gx⟩ := not_le_iff_exists_mem_notMem.1 le
      have idx : (zpowers x).index = 2 := by
        have h := (zpowers x).index_mul_card
        rw [Nat.card_zpowers, ox] at h
        have h : (zpowers x).index * 8 = 16 := h.trans sdc
        omega
      have gy : g * y⁻¹ ∈ zpowers x := by
        rw [mul_mem_iff_of_index_two idx, inv_mem_iff]
        exact iff_of_false gx hp.out
      obtain ⟨c, hc⟩ := mem_zpowers_iff.1 gy
      have ge : g = x ^ c * y := by rw [hc, inv_mul_cancel_right]
      have act : y * x * y⁻¹ = x ^ (3 : ℤ) := by
        rw [hp.act]; norm_num
      have comm : x * g * x⁻¹ * g⁻¹ = x ^ (-2 : ℤ) := by
        have i : y * x⁻¹ * y⁻¹ = x ^ (-3 : ℤ) := by
          rw [zpow_neg, ← act]; group
        calc x * g * x⁻¹ * g⁻¹ = x * x ^ c * (y * x⁻¹ * y⁻¹) * (x ^ c)⁻¹ := by rw [ge]; group
          _ = x ^ (-2 : ℤ) := by rw [i]; group
      have m : x ^ (-2 : ℤ) ∈ V :=
        comm ▸ V.mul_mem (nV.conj_mem _ gV _) (V.inv_mem gV)
      have h := Monoid.pow_exponent_eq_one (⟨_, m⟩ : V)
      rw [k.exponent_two] at h
      have h : (x ^ (-2 : ℤ)) ^ 2 = 1 := congrArg Subtype.val h
      have : x ^ 4 = 1 := by
        rw [← inv_eq_one, ← h]; group
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
      omega
    · let V : Subgroup (DihedralGroup 4) :=
        { carrier := {g | g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2}
          one_mem' := Or.inl rfl
          mul_mem' := by
            have key : ∀ a b : DihedralGroup 4,
                (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
                (b = 1 ∨ b = .r 2 ∨ b = .sr 0 ∨ b = .sr 2) →
                (a * b = 1 ∨ a * b = .r 2 ∨ a * b = .sr 0 ∨ a * b = .sr 2) := by decide
            exact fun {a b} ha hb => key a b ha hb
          inv_mem' := by
            have key : ∀ a : DihedralGroup 4,
                (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
                (a⁻¹ = 1 ∨ a⁻¹ = .r 2 ∨ a⁻¹ = .sr 0 ∨ a⁻¹ = .sr 2) := by decide
            exact fun {a} ha => key a ha }
      have hV : ∀ g, g ∈ V ↔ g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := fun _ => Iff.rfl
      have cV : Nat.card V = 4 := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight hV), Nat.card_eq_fintype_card]; decide
      have iV : V.index = 2 := by
        have h := V.index_mul_card
        rw [cV, DihedralGroup.nat_card] at h; omega
      refine ⟨V, normal_of_index_eq_two iV, cV, ?_⟩
      have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      refine (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg => ?_
      refine orderOf_eq_prime (Subtype.ext ?_) hg
      have key : ∀ a : DihedralGroup 4,
          (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) → a ^ 2 = 1 := by decide
      rw [SubmonoidClass.coe_pow]; exact key _ g.2
  · intro n G _ hG h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hG)).1
      infer_instance
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
      (by rw [hG]; exact Nat.one_lt_pow (by omega) (by omega))
    have t := PairWithACentralSubgroup.pair_with_a_central_subgroup Nat.prime_three
      (IsPGroup.of_card hG)
    have u : ∃! P : Subgroup G, Nat.card P = 3 := (t.out 2 1).1 h
    rcases (Classification.equivalence (p := 3) hn hG).1 u with c | ⟨e, _⟩
    · exact c
    · omega
  · have cnt {G : Type} [Group G] [Fintype G] [DecidableEq G] (p c : ℕ) (hp : p.Prime)
        (h : (univ.filter fun g : G => g ^ p = 1 ∧ g ≠ 1).card = c * (p - 1)) : nsub G p = c :=
      nsub_of_elements hp (by rw [elements_of_filter p hp, h])
    exact ⟨⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, by decide +kernel,
        cnt 2 1 Nat.prime_two (by decide +kernel), cnt 3 1 Nat.prime_three (by decide +kernel)⟩,
      ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel, by decide +kernel,
        cnt 2 1 Nat.prime_two (by decide +kernel), cnt 3 1 Nat.prime_three (by decide +kernel)⟩,
      ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel,
        cnt 2 1 Nat.prime_two (by decide +kernel), cnt 3 4 Nat.prime_three (by decide +kernel)⟩⟩

end Arche.Lessons.Sol.L6.B06
