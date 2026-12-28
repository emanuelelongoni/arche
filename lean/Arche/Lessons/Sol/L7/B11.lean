import Arche.Lessons.Series.JoinOfSubnormals
import Arche.Lessons.Astra.SeriesMixedSheet1.Length
import Arche.Lessons.Astra.SeriesMixedSheet1.Characteristic
import Arche.Lessons.Astra.ClassificationListUpTo1.Cover
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty
import Arche.Lessons.GroupSeries.RefineToComposition
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
Certificates for ten worked solutions (batch L7 B11): exercises 20 to 23 of the mixed sheet on
series and exercises 1 to 6 on Schreier's refinement theorem.
-/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L7.B11

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SimplePowers (IsInternalProduct)
open Arche.Lessons.Astra.SeriesMixedSheet1
open Arche.Lessons.GroupSeries
open Subgroup
open scoped Pointwise

universe u v

/-! ### Exercise 20: completely reducible groups -/

/-- A direct product of simple groups: an internal product of finitely many simple subgroups. -/
abbrev CR (G : Type u) [Group G] : Prop := Length.SimpleProduct G

/-- The normal simple subgroups generate. -/
def Gen (G : Type u) [Group G] : Prop :=
  ∀ K : Subgroup G, (∀ M : Subgroup G, M.Normal → IsSimpleGroup M → M ≤ K) → K = ⊤

theorem gen_of_cr {G : Type u} [Group G] (h : CR G) : Gen G := by
  obtain ⟨k, T, hT, hs⟩ := h
  intro K hK
  exact top_unique (hT.generate ▸ iSup_le fun i => hK _ (hT.normal i) (hs i))

theorem inf_simple {G : Type u} [Group G] {M N : Subgroup G} [N.Normal] (hs : IsSimpleGroup M)
    [M.Normal] : M ⊓ N = ⊥ ∨ M ≤ N := by
  have : (N.subgroupOf M).Normal := inferInstance
  rcases this.eq_bot_or_eq_top with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx.1⟩ : M) ∈ N.subgroupOf M := hx.2
    rw [h, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.2 (congrArg Subtype.val this)
  · exact Or.inr (Subgroup.subgroupOf_eq_top.1 h)

theorem cr_of_gen {G : Type u} [Group G] [Finite G] (h : Gen G) : CR G := by
  classical
  let P : Finset (Subgroup G) → Prop := fun s =>
    (∀ M ∈ s, M.Normal ∧ IsSimpleGroup M) ∧ s.sup id = ⊤
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  have ex : ∃ n s, P s ∧ s.card = n := by
    refine ⟨_, Finset.univ.filter fun M : Subgroup G => M.Normal ∧ IsSimpleGroup M, ⟨?_, ?_⟩, rfl⟩
    · exact fun M hM => (Finset.mem_filter.1 hM).2
    · refine h _ fun M hn hs => ?_
      exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, hs⟩)
  obtain ⟨s, ⟨hs, htop⟩, hc⟩ := Nat.find_spec ex
  let e := s.equivFin.symm
  refine ⟨s.card, fun i => (e i).1, ⟨fun i => (hs _ (e i).2).1, ?_, ?_⟩,
    fun i => (hs _ (e i).2).2⟩
  · intro i
    rw [disjoint_iff]
    let M := (e i).1
    let R : Subgroup G := (s.erase M).sup id
    have hM := hs M (e i).2
    have hle : (⨆ (j) (_ : j ≠ i), (e j).1) ≤ R := by
      refine iSup₂_le fun j hj => Finset.le_sup (f := id)
        (Finset.mem_erase.2 ⟨?_, (e j).2⟩)
      exact fun he => hj (e.injective (Subtype.ext he))
    have hR : R.Normal := by
      refine Finset.sup_induction (p := fun K : Subgroup G => K.Normal) inferInstance
        (fun a ha b hb => ?_) fun b hb => (hs b (Finset.mem_of_mem_erase hb)).1
      have := ha
      have := hb
      infer_instance
    have := hM.1
    rcases inf_simple (N := R) hM.2 with h0 | h1
    · exact eq_bot_iff.2 (h0 ▸ inf_le_inf_left _ hle)
    · exfalso
      have : (s.erase M).sup id = ⊤ := by
        refine top_unique (htop ▸ Finset.sup_le fun N hN => ?_)
        by_cases hNM : N = M
        · subst hNM
          exact h1
        · exact Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hNM, hN⟩)
      have := Nat.find_min' ex ⟨s.erase M,
        ⟨fun N hN => hs N (Finset.mem_of_mem_erase hN), this⟩, rfl⟩
      have := Finset.card_erase_lt_of_mem (s := s) (a := M) (e i).2
      omega
  · refine top_unique (htop ▸ Finset.sup_le fun M hM => ?_)
    refine le_iSup_of_le (e.symm ⟨M, hM⟩) ?_
    simp

theorem cr_iff {G : Type u} [Group G] [Finite G] : CR G ↔ Gen G := ⟨gen_of_cr, cr_of_gen⟩

theorem gen_surj {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (h : Gen G) : Gen H := by
  intro K hK
  have : K.comap f = ⊤ := by
    refine h _ fun M hn hs => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    by_cases h0 : M.map f = ⊥
    · exact h0 ▸ bot_le
    · have : Nontrivial (M.map f) := (Subgroup.nontrivial_iff_ne_bot _).2 h0
      exact hK _ (hn.map f hf) (IsSimpleGroup.isSimpleGroup_of_surjective (f.subgroupMap M)
        (f.subgroupMap_surjective M))
  refine top_unique fun y _ => ?_
  obtain ⟨x, rfl⟩ := hf y
  have : x ∈ K.comap f := this ▸ Subgroup.mem_top x
  exact this

theorem complement {G : Type u} [Group G] [Finite G] (h : Gen G) (N : Subgroup G) [N.Normal] :
    ∃ K : Subgroup G, K.Normal ∧ N ⊓ K = ⊥ ∧ N ⊔ K = ⊤ := by
  obtain ⟨K, ⟨hK, hd⟩, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {K : Subgroup G | K.Normal ∧ N ⊓ K = ⊥}) ⟨⊥, inferInstance, inf_bot_eq _⟩
  refine ⟨K, hK, hd, h _ fun M hn hs => ?_⟩
  rcases inf_simple (N := N ⊔ K) hs with h0 | h1
  swap
  · exact h1
  have hd' : N ⊓ (K ⊔ M) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxN, hx⟩ := hx
    obtain ⟨k, hk, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    have : m ∈ M ⊓ (N ⊔ K) := by
      refine ⟨hm, ?_⟩
      change m ∈ N ⊔ K
      have : m = k⁻¹ * (k * m) := by group
      rw [this]
      exact mul_mem (inv_mem (Subgroup.mem_sup_right hk)) (Subgroup.mem_sup_left hxN)
    rw [h0, Subgroup.mem_bot] at this
    subst this
    rw [mul_one] at hxN ⊢
    rw [← hd]
    exact ⟨hxN, hk⟩
  have : K ⊔ M ≤ K := hmax ⟨inferInstance, hd'⟩ le_sup_left
  exact le_trans (le_trans le_sup_right this) le_sup_right

theorem cr_normal {G : Type u} [Group G] [Finite G] (h : CR G) (N : Subgroup G) [N.Normal] :
    CR N ∧ CR (G ⧸ N) := by
  have g := gen_of_cr h
  refine ⟨?_, cr_of_gen (gen_surj (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) g)⟩
  obtain ⟨K, hK, hd, ht⟩ := complement g N
  let f : N →* G ⧸ K := (QuotientGroup.mk' K).comp N.subtype
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      have : (x : G) ∈ N ⊓ K := ⟨x.2, (QuotientGroup.eq_one_iff _).1 hx⟩
      rw [hd, Subgroup.mem_bot] at this
      exact Subtype.ext this
    · intro y
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
      have : z ∈ N ⊔ K := ht ▸ Subgroup.mem_top z
      obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
      refine ⟨⟨n, hn⟩, ?_⟩
      change (QuotientGroup.mk' K) n = (QuotientGroup.mk' K) (n * k)
      rw [map_mul, show (QuotientGroup.mk' K) k = 1 from (QuotientGroup.eq_one_iff _).2 hk, mul_one]
  let e := MulEquiv.ofBijective f hb
  refine cr_of_gen (gen_surj (e.symm.toMonoidHom.comp (QuotientGroup.mk' K)) ?_ g)
  exact e.symm.surjective.comp (QuotientGroup.mk'_surjective K)

theorem cr_prod {H : Type u} {K : Type u} [Group H] [Group K] [Finite H] [Finite K]
    (hH : CR H) (hK : CR K) : CR (H × K) := by
  refine cr_of_gen fun L hL => ?_
  have left : L.comap (MonoidHom.inl H K) = ⊤ := by
    refine gen_of_cr hH _ fun M hn hs => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have normal : (M.map (MonoidHom.inl H K)).Normal := ⟨by
      rintro _ ⟨m, hm, rfl⟩ g
      exact ⟨g.1 * m * g.1⁻¹, hn.conj_mem m hm g.1, by ext <;> simp⟩⟩
    have e := M.equivMapOfInjective (MonoidHom.inl H K) (fun a b h => (Prod.mk.inj h).1)
    have : Nontrivial (M.map (MonoidHom.inl H K)) := e.symm.toEquiv.nontrivial
    exact hL _ normal (IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective)
  have right : L.comap (MonoidHom.inr H K) = ⊤ := by
    refine gen_of_cr hK _ fun M hn hs => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have normal : (M.map (MonoidHom.inr H K)).Normal := ⟨by
      rintro _ ⟨m, hm, rfl⟩ g
      exact ⟨g.2 * m * g.2⁻¹, hn.conj_mem m hm g.2, by ext <;> simp⟩⟩
    have e := M.equivMapOfInjective (MonoidHom.inr H K) (fun a b h => (Prod.mk.inj h).2)
    have : Nontrivial (M.map (MonoidHom.inr H K)) := e.symm.toEquiv.nontrivial
    exact hL _ normal (IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective)
  refine top_unique fun x _ => ?_
  have a : MonoidHom.inl H K x.1 ∈ L :=
    (left ▸ Subgroup.mem_top x.1 : x.1 ∈ L.comap (MonoidHom.inl H K))
  have b : MonoidHom.inr H K x.2 ∈ L :=
    (right ▸ Subgroup.mem_top x.2 : x.2 ∈ L.comap (MonoidHom.inr H K))
  have := mul_mem a b
  have e : MonoidHom.inl H K x.1 * MonoidHom.inr H K x.2 = x := by ext <;> simp
  rwa [e] at this

theorem cr_subnormal {G : Type u} [Group G] [Finite G] (h : CR G) {U : Subgroup G}
    (hU : U.IsSubnormal) : U.Normal := by
  induction hU with
  | top => infer_instance
  | step H K hle _ hn ih =>
    obtain ⟨L, hL, hd, ht⟩ := complement (gen_of_cr h) K
    refine ⟨fun x hx g => ?_⟩
    have : g ∈ K ⊔ L := ht ▸ Subgroup.mem_top g
    obtain ⟨k, hk, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
    have c : Commute x l := Subgroup.commute_of_normal_of_disjoint K L ih hL
      (disjoint_iff.2 hd) x l (hle hx) hl
    have e : k * l * x * (k * l)⁻¹ = k * x * k⁻¹ := by
      rw [mul_assoc k l x, ← c.eq]
      group
    rw [e]
    exact hn.conj_mem ⟨x, hle hx⟩ hx ⟨k, hk⟩

theorem cr_simple {G : Type u} [Group G] [Finite G] (h : IsSimpleGroup G) : CR G := by
  refine cr_of_gen fun K hK => top_unique ?_
  have : IsSimpleGroup (⊤ : Subgroup G) :=
    IsSimpleGroup.isSimpleGroup_of_surjective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
      (Subgroup.topEquiv (G := G)).symm.surjective
  exact hK ⊤ inferInstance this

theorem cr_equiv {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) (h : CR G) : CR H :=
  cr_of_gen (gen_surj e.toMonoidHom e.surjective (gen_of_cr h))

abbrev A4 : Type := alternatingGroup (Fin 4)

/-- The Klein subgroup of `A4`. -/
def V : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := mul_one 1
  mul_mem' := by
    have : ∀ a b : A4, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := by decide
    intro a b ha hb
    exact this a b ha hb
  inv_mem' := by
    have : ∀ a : A4, a * a = 1 → a⁻¹ * a⁻¹ = 1 := by decide
    intro a ha
    exact this a ha

instance : DecidablePred (· ∈ V) := fun x => inferInstanceAs (Decidable (x * x = 1))

instance V_normal : V.Normal := ⟨by
  have : ∀ a g : A4, a * a = 1 → g * a * g⁻¹ * (g * a * g⁻¹) = 1 := by decide
  exact fun a ha g => this a g ha⟩

theorem A4_not_cr : ¬ CR A4 := by
  intro h
  obtain ⟨K, hK, hd, ht⟩ := complement (gen_of_cr h) V
  have cent : ∀ x : A4, (∀ v : A4, v * v = 1 → v * x = x * v) → x * x = 1 := by decide
  have : K ≤ V := fun x hx => cent x fun v hv =>
    (Subgroup.commute_of_normal_of_disjoint V K inferInstance hK (disjoint_iff.2 hd) v x hv hx).eq
  rw [sup_eq_left.2 this] at ht
  have : ¬ ∀ x : A4, x * x = 1 := by decide
  exact this fun x => (ht ▸ Subgroup.mem_top x : x ∈ V)

/-- x.grp.series.mixed-sheet.20.solution -/
theorem ex20 :
    (∀ (G : Type u) [Group G] [Finite G], CR G → ∀ (N : Subgroup G) [N.Normal],
      CR N ∧ CR (G ⧸ N)) ∧
    (∀ (H K : Type u) [Group H] [Group K] [Finite H] [Finite K], CR H → CR K → CR (H × K)) ∧
    (∀ (G : Type u) [Group G] [Finite G], CR G → ∀ U : Subgroup G, U.IsSubnormal → U.Normal) ∧
    (CR (alternatingGroup (Fin 5)) ∧
      ∃ H : Subgroup (alternatingGroup (Fin 5)), Nonempty (H ≃* A4) ∧ ¬ CR H) ∧
    (∃ N : Subgroup (Multiplicative (ZMod 4)), ∃ _ : N.Normal, Nat.card N = 2 ∧
      CR N ∧ CR (Multiplicative (ZMod 4) ⧸ N) ∧ ¬ CR (Multiplicative (ZMod 4))) := by
  refine ⟨fun G _ _ h N _ => cr_normal h N, fun H K _ _ _ _ a b => cr_prod a b,
    fun G _ _ h U hU => cr_subnormal h hU, ⟨cr_simple (alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)), ?_⟩, ?_⟩
  · let f0 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 5) :=
      Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb
    have hs : ∀ x : A4, f0 x.1 ∈ alternatingGroup (Fin 5) := by
      have : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 → Equiv.Perm.sign (f0 x) = 1 := by
        intro x hx
        have e : f0 x = x.viaFintypeEmbedding Fin.castSuccEmb := by
          have : ∀ (y : Equiv.Perm (Fin 4)) (i : Fin 5),
              Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb y i =
                y.viaFintypeEmbedding Fin.castSuccEmb i := by
            intro y i
            by_cases hi : i ∈ Set.range (Fin.castSuccEmb (n := 4))
            · obtain ⟨j, rfl⟩ := hi
              rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
              exact Equiv.Perm.viaEmbedding_apply y Fin.castSuccEmb j
            · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi]
              exact Equiv.Perm.viaEmbedding_apply_of_notMem y Fin.castSuccEmb i hi
          exact Equiv.ext (this x)
        rw [e, Equiv.Perm.viaFintypeEmbedding_sign, hx]
      exact fun x => Equiv.Perm.mem_alternatingGroup.2
        (this x.1 (Equiv.Perm.mem_alternatingGroup.1 x.2))
    let f : A4 →* alternatingGroup (Fin 5) :=
      (f0.comp (alternatingGroup (Fin 4)).subtype).codRestrict _ hs
    have inj : Function.Injective f := by
      intro a b h
      have : f0 a.1 = f0 b.1 := congrArg Subtype.val h
      exact Subtype.ext (Equiv.Perm.viaEmbeddingHom_injective _ this)
    let e := MonoidHom.ofInjective inj
    exact ⟨f.range, ⟨e.symm⟩, fun h => A4_not_cr (cr_equiv e.symm h)⟩
  · let N : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)
    have hN : Nat.card N = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have h4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card]
      rfl
    have hQ : Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 := by
      have := N.card_eq_card_quotient_mul_card_subgroup
      rw [h4, hN] at this
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨N, inferInstance, hN, cr_simple (isSimpleGroup_of_prime_card hN),
      cr_simple (isSimpleGroup_of_prime_card hQ), fun h => ?_⟩
    obtain ⟨K, _, hd, ht⟩ := complement (gen_of_cr h) N
    have dec : ∀ x : Multiplicative (ZMod 4), x ≠ 1 →
        x = Multiplicative.ofAdd 2 ∨ x * x = Multiplicative.ofAdd 2 := by decide
    have two : Multiplicative.ofAdd (2 : ZMod 4) ∈ N := mem_zpowers _
    have : K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_bot]
      by_contra h1
      have : Multiplicative.ofAdd (2 : ZMod 4) ∈ N ⊓ K := by
        refine ⟨two, ?_⟩
        rcases dec x h1 with rfl | e
        · exact hx
        · exact e ▸ mul_mem hx hx
      rw [hd, Subgroup.mem_bot] at this
      exact absurd this (by decide)
    rw [this, sup_bot_eq] at ht
    rw [ht, Subgroup.card_top, h4] at hN
    omega

/-! ### Exercise 21: subnormal subgroups and joins -/

/-- A subgroup of a finite group in which every proper subgroup grows in its normaliser. -/
theorem subnormal_of_normalizerCondition {G : Type u} [Group G] [Finite G]
    (nc : NormalizerCondition G) (H : Subgroup G) : H.IsSubnormal := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases h : H = ⊤
    · exact h ▸ IsSubnormal.top
    have lt := nc H (lt_top_iff_ne_top.2 h)
    exact IsSubnormal.step H (normalizer (H : Set G)) le_normalizer (ih _ lt)
      inferInstance

abbrev D4 : Type := DihedralGroup 4

theorem D4_subnormal (H : Subgroup D4) : H.IsSubnormal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have p : IsPGroup 2 D4 := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num)
  have := p.isNilpotent
  exact subnormal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent H

def Closed (s : Finset D4) : Prop := 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s

instance : DecidablePred Closed := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem D4_ten : Nat.card (Subgroup D4) = 10 := by
  classical
  have inv : ∀ x : D4, x⁻¹ = x * x * x := by decide
  let e : Subgroup D4 ≃ {s : Finset D4 // Closed s} :=
    { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by simp, fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact H.mul_mem ha hb⟩
      invFun := fun s =>
        { carrier := {x | x ∈ s.1}
          one_mem' := s.2.1
          mul_mem' := fun ha hb => s.2.2 _ ha _ hb
          inv_mem' := fun {x} hx => by
            change x⁻¹ ∈ s.1
            rw [inv]
            exact s.2.2 _ (s.2.2 _ hx _ hx) _ hx }
      left_inv := fun H => by
        ext x
        change x ∈ Finset.univ.filter (· ∈ H) ↔ x ∈ H
        simp
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

def v1 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def v2 : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def v3 : A4 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

theorem V_mem : ∀ x : A4, x * x = 1 ↔ x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by decide

theorem mem_zp {G : Type u} [Group G] {x g : G} (h : g * g = 1) : x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact h
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      change g ^ (k + k) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      change g ^ (2 * k + 1) = g
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

theorem v1v : v1 * v1 = 1 := by decide
theorem v2v : v2 * v2 = 1 := by decide
theorem v3v : v3 * v3 = 1 := by decide

theorem sub_V (H : Subgroup A4) (h : H ≤ V) :
    H = ⊥ ∨ H = zpowers v1 ∨ H = zpowers v2 ∨ H = zpowers v3 ∨ H = V := by
  have m : ∀ x ∈ H, x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3 := fun x hx => (V_mem x).1 (h hx)
  have p12 : v1 * v2 = v3 := by decide
  have p13 : v1 * v3 = v2 := by decide
  have p23 : v2 * v3 = v1 := by decide
  have full : v1 ∈ H → v2 ∈ H → v3 ∈ H → H = V := fun a b c => by
    refine le_antisymm h fun x hx => ?_
    rcases (V_mem x).1 hx with rfl | rfl | rfl | rfl
    exacts [one_mem _, a, b, c]
  have one : ∀ g : A4, g * g = 1 → g ∈ H → (∀ x ∈ H, x = 1 ∨ x = g) → H = zpowers g := by
    intro g hg hm all
    refine le_antisymm (fun x hx => (mem_zp hg).2 (all x hx)) (by rwa [zpowers_le])
  by_cases a : v1 ∈ H
  · by_cases b : v2 ∈ H
    · exact .inr (.inr (.inr (.inr (full a b (p12 ▸ mul_mem a b)))))
    by_cases c : v3 ∈ H
    · exact absurd (p13 ▸ mul_mem a c) b
    refine .inr (.inl (one v1 v1v a fun x hx => ?_))
    rcases m x hx with r | r | r | r
    exacts [.inl r, .inr r, absurd (r ▸ hx) b, absurd (r ▸ hx) c]
  · by_cases b : v2 ∈ H
    · by_cases c : v3 ∈ H
      · exact absurd (p23 ▸ mul_mem b c) a
      refine .inr (.inr (.inl (one v2 v2v b fun x hx => ?_)))
      rcases m x hx with r | r | r | r
      exacts [.inl r, absurd (r ▸ hx) a, .inr r, absurd (r ▸ hx) c]
    by_cases c : v3 ∈ H
    · refine .inr (.inr (.inr (.inl (one v3 v3v c fun x hx => ?_))))
      rcases m x hx with r | r | r | r
      exacts [.inl r, absurd (r ▸ hx) a, absurd (r ▸ hx) b, .inr r]
    refine .inl (eq_bot_iff.2 fun x hx => ?_)
    rcases m x hx with r | r | r | r
    exacts [mem_bot.2 r, absurd (r ▸ hx) a, absurd (r ▸ hx) b, absurd (r ▸ hx) c]

theorem normal_le_V (N : Subgroup A4) [N.Normal] (h : N ≠ ⊤) : N ≤ V := by
  intro c hc
  by_contra hv
  refine h (top_unique fun g _ => ?_)
  have key : ∀ c : A4, c * c ≠ 1 → ∀ g : A4, g = 1 ∨ (∃ h : A4, g = h * c * h⁻¹) ∨
      (∃ h k : A4, g = (h * c * h⁻¹) * (k * c * k⁻¹)) ∨
      (∃ h : A4, g = h * (c * c) * h⁻¹) ∨
      ∃ h k : A4, g = (h * c * h⁻¹) * (k * (c * c) * k⁻¹) := by decide +kernel
  have conj : ∀ x : A4, x * c * x⁻¹ ∈ N := fun x => ‹N.Normal›.conj_mem c hc x
  have conj2 : ∀ x : A4, x * (c * c) * x⁻¹ ∈ N := fun x =>
    ‹N.Normal›.conj_mem _ (mul_mem hc hc) x
  rcases key c hv g with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [one_mem _, conj a, mul_mem (conj a) (conj b), conj2 a, mul_mem (conj a) (conj2 b)]

theorem sub_of_le_V (H : Subgroup A4) (h : H ≤ V) : H.IsSubnormal := by
  refine IsSubnormal.step H V h V_normal.isSubnormal ⟨fun x hx g => ?_⟩
  have comm : ∀ a b : A4, a * a = 1 → b * b = 1 → b * a * b⁻¹ = a := by decide
  have : (g : A4) * (x : A4) * (g : A4)⁻¹ = x := comm _ _ (h hx) g.2
  change (g : A4) * (x : A4) * (g : A4)⁻¹ ∈ H
  rw [this]
  exact hx

theorem A4_iff (H : Subgroup A4) : H.IsSubnormal ↔ H = ⊤ ∨ H ≤ V := by
  constructor
  · intro h
    rcases h.lt_normal with e | ⟨N, hn, le, lt⟩
    · exact .inl e
    · exact .inr (le.trans (normal_le_V N lt.ne))
  · rintro (rfl | h)
    exacts [IsSubnormal.top, sub_of_le_V H h]

def listA : List (Subgroup A4) := [⊥, zpowers v1, zpowers v2, zpowers v3, V, ⊤]

theorem zp_le_V {g : A4} (h : g * g = 1) : zpowers g ≤ V := by
  rw [zpowers_le]
  exact h

theorem A4_list (H : Subgroup A4) : H.IsSubnormal ↔ H ∈ listA := by
  rw [A4_iff]
  simp only [listA, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h)
    · simp [h]
    · rcases sub_V H h with e | e | e | e | e <;> simp [e]
  · rintro (h | h | h | h | h | h)
    · exact .inr (h ▸ bot_le)
    · exact .inr (h ▸ zp_le_V v1v)
    · exact .inr (h ▸ zp_le_V v2v)
    · exact .inr (h ▸ zp_le_V v3v)
    · exact .inr h.le
    · exact .inl h

theorem ne_of_wit {H K : Subgroup A4} (x : A4) (a : x ∈ H) (b : x ∉ K) : H ≠ K :=
  fun e => b (e ▸ a)

theorem listA_nodup : listA.Nodup := by
  have m1 : v1 ∈ zpowers v1 := mem_zpowers _
  have m2 : v2 ∈ zpowers v2 := mem_zpowers _
  have m3 : v3 ∈ zpowers v3 := mem_zpowers _
  have n1 : v1 ≠ 1 ∧ v2 ≠ 1 ∧ v3 ≠ 1 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by decide
  obtain ⟨a, b, c, d, e, f⟩ := n1
  have z1 : ∀ x : A4, x ∈ zpowers v1 ↔ x = 1 ∨ x = v1 := fun _ => mem_zp v1v
  have z2 : ∀ x : A4, x ∈ zpowers v2 ↔ x = 1 ∨ x = v2 := fun _ => mem_zp v2v
  have z3 : ∀ x : A4, x ∈ zpowers v3 ↔ x = 1 ∨ x = v3 := fun _ => mem_zp v3v
  have mv : v1 ∈ V ∧ v2 ∈ V ∧ v3 ∈ V := ⟨v1v, v2v, v3v⟩
  have three : ∃ t : A4, t ∉ V := by decide
  obtain ⟨t, ht⟩ := three
  have tz : ∀ g : A4, g * g = 1 → t ∉ zpowers g := fun g hg h => ht (zp_le_V hg h)
  have q1 : (⊥ : Subgroup A4) ≠ zpowers v1 := (ne_of_wit v1 m1 (by simpa using a)).symm
  have q2 : (⊥ : Subgroup A4) ≠ zpowers v2 := (ne_of_wit v2 m2 (by simpa using b)).symm
  have q3 : (⊥ : Subgroup A4) ≠ zpowers v3 := (ne_of_wit v3 m3 (by simpa using c)).symm
  have q4 : (⊥ : Subgroup A4) ≠ V := (ne_of_wit v1 mv.1 (by simpa using a)).symm
  have q5 : (⊥ : Subgroup A4) ≠ ⊤ := (ne_of_wit v1 (mem_top _) (by simpa using a)).symm
  have r12 : zpowers v1 ≠ zpowers v2 := ne_of_wit v1 m1 (by rw [z2]; simp [a, d])
  have r13 : zpowers v1 ≠ zpowers v3 := ne_of_wit v1 m1 (by rw [z3]; simp [a, e])
  have r23 : zpowers v2 ≠ zpowers v3 := ne_of_wit v2 m2 (by rw [z3]; simp [b, f])
  have s1 : zpowers v1 ≠ V := (ne_of_wit v2 mv.2.1 (by rw [z1]; simp [b, d.symm])).symm
  have s2 : zpowers v2 ≠ V := (ne_of_wit v1 mv.1 (by rw [z2]; simp [a, d])).symm
  have s3 : zpowers v3 ≠ V := (ne_of_wit v1 mv.1 (by rw [z3]; simp [a, e])).symm
  have t1 : zpowers v1 ≠ ⊤ := (ne_of_wit t (mem_top _) (tz _ v1v)).symm
  have t2 : zpowers v2 ≠ ⊤ := (ne_of_wit t (mem_top _) (tz _ v2v)).symm
  have t3 : zpowers v3 ≠ ⊤ := (ne_of_wit t (mem_top _) (tz _ v3v)).symm
  have t4 : V ≠ ⊤ := (ne_of_wit t (mem_top _) ht).symm
  simp [listA, q1, q2, q3, q4, q5, r12, r13, r23, s1, s2, s3, t1, t2, t3, t4]

theorem A4_six : Nat.card {H : Subgroup A4 // H.IsSubnormal} = 6 := by
  classical
  have : Nat.card {H : Subgroup A4 // H.IsSubnormal} = Nat.card {H // H ∈ listA.toFinset} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H => by rw [A4_list, List.mem_toFinset])
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup listA_nodup]
  rfl

abbrev S4 : Type := Equiv.Perm (Fin 4)

theorem normal_le_A (N : Subgroup S4) [N.Normal] (h : N ≠ ⊤) : N ≤ alternatingGroup (Fin 4) := by
  intro c hc
  by_contra hv
  apply h
  have odd : Equiv.Perm.sign c = -1 :=
    (Int.units_eq_one_or _).resolve_left (mt Equiv.Perm.mem_alternatingGroup.2 hv)
  have key : ∀ c : S4, Equiv.Perm.sign c = -1 →
      (∃ i j : Fin 4, i ≠ j ∧ c = Equiv.swap i j) ∨
      ∃ h k : S4, ∃ i j : Fin 4, i ≠ j ∧
        (h * c * h⁻¹) * (k * c * k⁻¹) * c = Equiv.swap i j := by decide +kernel
  have conj : ∀ x : S4, x * c * x⁻¹ ∈ N := fun x => ‹N.Normal›.conj_mem c hc x
  obtain ⟨i, j, ij, m⟩ : ∃ i j : Fin 4, i ≠ j ∧ Equiv.swap i j ∈ N := by
    rcases key c odd with ⟨i, j, ij, e⟩ | ⟨a, b, i, j, ij, e⟩
    · exact ⟨i, j, ij, e ▸ hc⟩
    · exact ⟨i, j, ij, e ▸ mul_mem (mul_mem (conj a) (conj b)) hc⟩
  refine top_unique ?_
  rw [← Equiv.Perm.closure_isSwap, closure_le]
  rintro t ⟨a, b, ab, rfl⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap ij ab)
  exact hg ▸ ‹N.Normal›.conj_mem _ m g

def listS : List (Subgroup S4) :=
  listA.map (fun H => H.map (alternatingGroup (Fin 4)).subtype) ++ [⊤]

theorem S4_list (H : Subgroup S4) : H.IsSubnormal ↔ H ∈ listS := by
  have A : (alternatingGroup (Fin 4)).IsSubnormal := Normal.isSubnormal inferInstance
  simp only [listS, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · intro h
    rcases h.lt_normal with e | ⟨N, hn, le, lt⟩
    · exact .inr e
    have le' := le.trans (normal_le_A N lt.ne)
    exact .inl ⟨H.subgroupOf _, (A4_list _).1 h.subgroupOf, map_subgroupOf_eq_of_le le'⟩
  · rintro (⟨K, hK, rfl⟩ | rfl)
    · exact ((A4_list K).2 hK).trans' A
    · exact IsSubnormal.top

theorem S4_seven : Nat.card {H : Subgroup S4 // H.IsSubnormal} = 7 := by
  classical
  have nd : listS.Nodup := by
    refine List.Nodup.append (listA_nodup.map (map_injective (subtype_injective _))) (by simp) ?_
    intro H a b
    obtain ⟨K, _, rfl⟩ := List.mem_map.1 a
    rw [List.mem_singleton] at b
    have odd : Equiv.swap (0 : Fin 4) 1 ∈ K.map (alternatingGroup (Fin 4)).subtype :=
      b ▸ mem_top _
    have := Equiv.Perm.mem_alternatingGroup.1 (map_subtype_le K odd)
    exact absurd this (by decide)
  have : Nat.card {H : Subgroup S4 // H.IsSubnormal} = Nat.card {H // H ∈ listS.toFinset} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H => by rw [S4_list, List.mem_toFinset])
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup nd]
  rfl

theorem two_generate : zpowers v1 ⊔ zpowers v2 = V ∧ zpowers v1 ⊔ zpowers v3 = V ∧
    zpowers v2 ⊔ zpowers v3 = V := by
  have p : v1 * v2 = v3 ∧ v1 * v3 = v2 ∧ v2 * v3 = v1 := by decide
  have gen : ∀ K : Subgroup A4, K ≤ V → v1 ∈ K → v2 ∈ K → v3 ∈ K → K = V := by
    intro K le a b c
    refine le_antisymm le fun x hx => ?_
    rcases (V_mem x).1 hx with rfl | rfl | rfl | rfl
    exacts [one_mem _, a, b, c]
  have l : ∀ g h : A4, g ∈ zpowers g ⊔ zpowers h ∧ h ∈ zpowers g ⊔ zpowers h ∧
      g * h ∈ zpowers g ⊔ zpowers h := fun g h =>
    ⟨Subgroup.mem_sup_left (mem_zpowers _), Subgroup.mem_sup_right (mem_zpowers _),
      mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))⟩
  refine ⟨gen _ (sup_le (zp_le_V v1v) (zp_le_V v2v)) (l v1 v2).1 (l v1 v2).2.1
      (p.1 ▸ (l v1 v2).2.2),
    gen _ (sup_le (zp_le_V v1v) (zp_le_V v3v)) (l v1 v3).1 (p.2.1 ▸ (l v1 v3).2.2)
      (l v1 v3).2.1,
    gen _ (sup_le (zp_le_V v2v) (zp_le_V v3v)) (p.2.2 ▸ (l v2 v3).2.2) (l v2 v3).1
      (l v2 v3).2.1⟩

/-- A strict chain of subnormal subgroups which cannot be made longer is a composition series. -/
theorem maximal_chain {G : Type u} [Group G] [Finite G] (S : Series G) (hs : S.Strict)
    (sn : ∀ i, (S.term i).IsSubnormal)
    (hmax : ∀ T : Series G, T.Strict → (∀ i, (T.term i).IsSubnormal) → T.Refines S →
      T.length ≤ S.length) :
    S.length = Length.len G ∧ S.IsComposition := by
  have mono : Monotone (fun i : Fin (S.length+1) => S.term i.rev) :=
    fun _ _ h => term_antitone S (Fin.rev_le_rev.mpr h)
  obtain ⟨T,ht,t⟩ := CompositionSeriesChainConditions.exists_series_through mono
    (fun i => sn i.rev)
  obtain ⟨C,hc⟩ := UnrefinableSeries.exists_composition_by_descent G
  obtain ⟨D,hd,r⟩ := ((RefineToComposition.refine_against_composition_series G C hc).1 _
    (reduced_isSubnormal ht) (reduced_strict T)).2
  have strictD := UnrefinableSeries.strict_of_isComposition hd
  have ref : D.Refines S := by
    apply refines_of_strict hs strictD
    intro i
    obtain ⟨k,hk⟩ := t i.rev
    simp only [Fin.rev_rev] at hk
    obtain ⟨j,hj,ej⟩ := ChiefSeriesExist.exists_tm_of_refines r k
    exact ⟨⟨j,by omega⟩, (ej.trans hk).symm.trans (tm_val D ⟨j,by omega⟩)⟩
  have subD : ∀ i, (D.term i).IsSubnormal := by
    have h := isSubnormal_of_factorsHave hd
    have aux : ∀ n (hn : n < D.length + 1), (D.term ⟨n, hn⟩).IsSubnormal := by
      intro n
      induction n with
      | zero =>
        intro hn
        rw [show (⟨0, hn⟩ : Fin (D.length+1)) = 0 from rfl, D.first]
        exact IsSubnormal.top
      | succ n ih =>
        intro hn
        exact IsSubnormal.step _ _ (D.step ⟨n, by omega⟩) (ih (by omega)) (h ⟨n, by omega⟩)
    exact fun i => aux i.1 i.2
  have le := hmax D strictD subD ref
  have count := (Length.refinement_count ref)
  have e : S = D := count.2 (le_antisymm count.1 le)
  exact ⟨e ▸ Length.length_eq hd, e ▸ hd⟩

theorem gen_D4 (L : Subgroup D4) (a : DihedralGroup.sr 0 ∈ L) (b : DihedralGroup.sr 3 ∈ L) :
    L = ⊤ := by
  have r1 : (DihedralGroup.r 1 : D4) ∈ L := by
    have e : (DihedralGroup.sr 3 : D4) * DihedralGroup.sr 0 = DihedralGroup.r 1 := by decide
    exact e ▸ mul_mem b a
  have key : ∀ x : D4, ∃ n : Fin 4, x = DihedralGroup.r 1 ^ n.val ∨
      x = DihedralGroup.r 1 ^ n.val * DihedralGroup.sr 0 := by decide
  refine top_unique fun x _ => ?_
  obtain ⟨n, rfl | rfl⟩ := key x
  exacts [pow_mem r1 _, mul_mem (pow_mem r1 _) a]

/-- x.grp.series.mixed-sheet.21.solution -/
theorem ex21 :
    ((∀ H : Subgroup D4, H.IsSubnormal) ∧ Nat.card (Subgroup D4) = 10) ∧
    ((∀ H : Subgroup A4, H.IsSubnormal ↔ H ∈ listA) ∧
      Nat.card {H : Subgroup A4 // H.IsSubnormal} = 6 ∧
      zpowers v1 ⊔ zpowers v2 = V ∧ zpowers v1 ⊔ zpowers v3 = V ∧ zpowers v2 ⊔ zpowers v3 = V ∧
      ∀ H : Subgroup A4, Nat.card H = 3 → ¬ H.IsSubnormal) ∧
    ((∀ H : Subgroup S4, H.IsSubnormal ↔ H ∈ listS) ∧
      Nat.card {H : Subgroup S4 // H.IsSubnormal} = 7) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H K : Subgroup G), H.IsSubnormal → K.IsSubnormal →
      (H ⊔ K).IsSubnormal ∧ (H ⊓ K).IsSubnormal) ∧
    (∀ (G : Type u) [Group G] (H N : Subgroup G) [N.Normal], H.IsSubnormal →
      (H ⊔ N).IsSubnormal ∧ ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G)) ∧
    ((zpowers (DihedralGroup.sr 0 : D4)).IsSubnormal ∧
      (zpowers (DihedralGroup.sr 3 : D4)).IsSubnormal ∧
      (¬ ∃ L : Subgroup D4, (L : Set D4) = (zpowers (DihedralGroup.sr 0 : D4) : Set D4) *
        (zpowers (DihedralGroup.sr 3 : D4) : Set D4)) ∧
      zpowers (DihedralGroup.sr 0 : D4) ⊔ zpowers (DihedralGroup.sr 3) = ⊤) ∧
    (∀ (G : Type u) [Group G] (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal], A ≤ C →
      (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C)) ∧
    (∃ X Y K : Subgroup D4, X ≤ Y ∧ K ⊓ Y = ⊥ ∧ X ⊔ K = ⊤ ∧ X ⊔ (K ⊓ Y) = X ∧
      (X ⊔ K) ⊓ Y = Y ∧ X ≠ Y ∧ X ≠ ⊥ ∧ K ≠ ⊥ ∧ Y ≠ ⊤ ∧ K ≠ ⊤) ∧
    (∀ (G : Type u) [Group G] [Finite G] (S : Series G), S.Strict →
      (∀ i, (S.term i).IsSubnormal) →
      (∀ T : Series G, T.Strict → (∀ i, (T.term i).IsSubnormal) → T.Refines S →
        T.length ≤ S.length) →
      S.length = Length.len G ∧ S.IsComposition) := by
  refine ⟨⟨D4_subnormal, D4_ten⟩,
    ⟨A4_list, A4_six, two_generate.1, two_generate.2.1, two_generate.2.2, ?_⟩,
    ⟨S4_list, S4_seven⟩, fun G _ _ H K h k => ⟨Arche.Lessons.Series.JoinOfSubnormals.join h k, h.inf k⟩, ?_, ?_, ?_, ?_,
    fun G _ _ S a b c => maximal_chain S a b c⟩
  · intro H h sn
    have h12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; rfl
    have h4 : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; rfl
    rcases (A4_iff H).1 sn with e | le
    · rw [e, card_top, h12] at h
      omega
    · have := card_dvd_of_le le
      rw [h, h4] at this
      omega
  · intro G _ H N _ h
    refine ⟨?_, mul_normal H N⟩
    have := (h.map (QuotientGroup.mk'_surjective N)).comap (QuotientGroup.mk' N)
    rwa [QuotientGroup.comap_map_mk', sup_comm] at this
  · refine ⟨D4_subnormal _, D4_subnormal _, ?_, ?_⟩
    · rintro ⟨L, hL⟩
      have a : (DihedralGroup.sr 0 : D4) * DihedralGroup.sr 3 ∈ L := by
        rw [← SetLike.mem_coe, hL]
        exact Set.mul_mem_mul (mem_zpowers _) (mem_zpowers _)
      have b := mul_mem a a
      rw [← SetLike.mem_coe, hL] at b
      obtain ⟨x, hx, y, hy, e⟩ := b
      rw [SetLike.mem_coe, mem_zp (by decide)] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd e (by decide)
    · exact gen_D4 _ (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))
  · intro G _ A B C _ _ _ h
    refine le_antisymm (fun x hx => ?_)
      (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
    obtain ⟨hx, hc⟩ := hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.1 hx
    have : b ∈ C := by
      have e : b = a⁻¹ * (a * b) := by group
      rw [e]
      exact mul_mem (inv_mem (h ha)) hc
    exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right ⟨hb, this⟩)
  · let X : Subgroup D4 := zpowers (DihedralGroup.sr 0)
    let K : Subgroup D4 := zpowers (DihedralGroup.sr 3)
    let Y : Subgroup D4 := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
    have XY : X ≤ Y := by
      rw [zpowers_le]
      exact subset_closure (by simp)
    let E : Subgroup D4 :=
      { carrier := {x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨
          x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2}
        one_mem' := .inl rfl
        mul_mem' := by
          have : ∀ a b : D4, (a = DihedralGroup.r 0 ∨ a = DihedralGroup.r 2 ∨
              a = DihedralGroup.sr 0 ∨ a = DihedralGroup.sr 2) →
              (b = DihedralGroup.r 0 ∨ b = DihedralGroup.r 2 ∨
              b = DihedralGroup.sr 0 ∨ b = DihedralGroup.sr 2) →
              (a * b = DihedralGroup.r 0 ∨ a * b = DihedralGroup.r 2 ∨
              a * b = DihedralGroup.sr 0 ∨ a * b = DihedralGroup.sr 2) := by decide
          intro a b ha hb
          exact this a b ha hb
        inv_mem' := by
          have : ∀ a : D4, (a = DihedralGroup.r 0 ∨ a = DihedralGroup.r 2 ∨
              a = DihedralGroup.sr 0 ∨ a = DihedralGroup.sr 2) →
              (a⁻¹ = DihedralGroup.r 0 ∨ a⁻¹ = DihedralGroup.r 2 ∨
              a⁻¹ = DihedralGroup.sr 0 ∨ a⁻¹ = DihedralGroup.sr 2) := by decide
          intro a ha
          exact this a ha }
    have YE : Y ≤ E := by
      rw [closure_le]
      rintro x (rfl | rfl)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    have KY : K ⊓ Y = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hk, hy⟩
      replace hk : x ∈ zpowers (DihedralGroup.sr 3 : D4) := hk
      rw [mem_zp (by decide)] at hk
      rcases hk with rfl | rfl
      · exact one_mem _
      · exact absurd (YE hy) (show ¬ ((DihedralGroup.sr 3 : D4) = DihedralGroup.r 0 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.r 2 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.sr 0 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.sr 2) by decide)
    have XK : X ⊔ K = ⊤ := gen_D4 _ (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))
    have r2X : (DihedralGroup.r 2 : D4) ∉ X := by
      rw [mem_zp (by decide)]
      decide
    have r2Y : (DihedralGroup.r 2 : D4) ∈ Y := subset_closure (by simp)
    have s3Y : (DihedralGroup.sr 3 : D4) ∉ Y := fun h =>
      absurd (YE h) (show ¬ ((DihedralGroup.sr 3 : D4) = DihedralGroup.r 0 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.r 2 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.sr 0 ∨
          (DihedralGroup.sr 3 : D4) = DihedralGroup.sr 2) by decide)
    refine ⟨X, Y, K, XY, KY, XK, by rw [KY, sup_bot_eq], by rw [XK, top_inf_eq],
      fun e => r2X (e ▸ r2Y), fun e => ?_, fun e => ?_, fun e => s3Y (e ▸ mem_top _),
      fun e => ?_⟩
    · have : (DihedralGroup.sr 0 : D4) ∈ X := mem_zpowers _
      rw [e, mem_bot] at this
      exact absurd this (by decide)
    · have : (DihedralGroup.sr 3 : D4) ∈ K := mem_zpowers _
      rw [e, mem_bot] at this
      exact absurd this (by decide)
    · have : (DihedralGroup.r 2 : D4) ∈ K := e ▸ mem_top _
      rw [mem_zp (by decide)] at this
      exact absurd this (by decide)

/-! ### Exercise 22: characteristic series of an abelian group of rank two -/

section Rank2

open Arche.Lessons.Astra.SeriesMixedSheet1.Characteristic (CharSeries AllChar characterization
  refineCharacteristic)

/-- A strict chain in a group of order `p ^ n` is no longer than `n`. -/
theorem pow_length_le {G : Type u} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (S : Series G) (hs : S.Strict) : S.length ≤ n := by
  have hp : p.Prime := Fact.out
  have step : ∀ i ≤ S.length, p ^ i * Nat.card (tm S i) ≤ p ^ n := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [tm_zero, card_top, hG]
      simp
    | succ i ih =>
      intro hi
      have lt : tm S (i + 1) < tm S i := tm_lt_of_strict hs (Nat.lt_succ_self i) hi
      have a := card_dvd_of_le lt.le
      have b : Nat.card (tm S i) ∣ p ^ n := hG ▸ card_subgroup_dvd_card _
      obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).1 b
      obtain ⟨w, _, hw⟩ := (Nat.dvd_prime_pow hp).1 (a.trans b)
      have ne : w ≠ u := fun e => lt.ne (eq_of_le_of_card_ge lt.le (by rw [hu, hw, e]))
      rw [hu, hw] at a
      have : w < u := lt_of_le_of_ne ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 a) ne
      refine le_trans ?_ (ih (by omega))
      rw [hu, hw, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right hp.pos (by omega)
  have := step S.length le_rfl
  have one : 1 ≤ Nat.card (tm S S.length) := Nat.card_pos
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 (le_trans (Nat.le_mul_of_pos_right _ one) this)

theorem card_terms {G : Type u} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (S : Series G) (hs : S.Strict) (len : S.length = n) :
    ∀ i ≤ n, Nat.card (tm S i) = p ^ (n - i) := by
  have hp : p.Prime := Fact.out
  have grow : ∀ i < n, ∃ u w, Nat.card (tm S i) = p ^ u ∧ Nat.card (tm S (i + 1)) = p ^ w ∧
      w < u := by
    intro i hi
    have lt : tm S (i + 1) < tm S i := tm_lt_of_strict hs (Nat.lt_succ_self i) (by omega)
    have a := card_dvd_of_le lt.le
    have b : Nat.card (tm S i) ∣ p ^ n := hG ▸ card_subgroup_dvd_card _
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).1 b
    obtain ⟨w, _, hw⟩ := (Nat.dvd_prime_pow hp).1 (a.trans b)
    have ne : w ≠ u := fun e => lt.ne (eq_of_le_of_card_ge lt.le (by rw [hu, hw, e]))
    rw [hu, hw] at a
    exact ⟨u, w, hu, hw, lt_of_le_of_ne ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 a) ne⟩
  have low : ∀ k ≤ n, ∃ u, Nat.card (tm S (n - k)) = p ^ u ∧ k ≤ u := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).1
        (hG ▸ card_subgroup_dvd_card (tm S (n - 0)))
      exact ⟨u, hu, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, w, hu, hw, lt⟩ := grow (n - (k + 1)) (by omega)
      obtain ⟨u', hu', le⟩ := ih (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega, hu'] at hw
      have := Nat.pow_right_injective hp.two_le hw
      exact ⟨u, hu, by omega⟩
  have high : ∀ i ≤ n, ∃ u, Nat.card (tm S i) = p ^ u ∧ u + i ≤ n := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨n, by rw [tm_zero, card_top, hG], le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, w, hu, hw, lt⟩ := grow i (by omega)
      obtain ⟨u', hu', le⟩ := ih (by omega)
      rw [hu'] at hu
      have := Nat.pow_right_injective hp.two_le hu
      exact ⟨w, hw, by omega⟩
  intro i hi
  obtain ⟨u, hu, a⟩ := low (n - i) (Nat.sub_le _ _)
  obtain ⟨w, hw, b⟩ := high i hi
  rw [show n - (n - i) = i by omega, hw] at hu
  have := Nat.pow_right_injective hp.two_le hu
  rw [hw, show w = n - i by omega]

/-- All characteristic series have the same length. -/
theorem charSeries_length {G : Type u} [Group G] [Finite G] {S T : Series G} (h : CharSeries S)
    (k : CharSeries T) : S.length = T.length :=
  OperatorJordanHolder.length_eq (OperatorJordanHolder.by_diamonds _ S T
    ((characterization S).1 h) ((characterization T).1 k))

section Comm

variable {G : Type u} [CommGroup G]

def P (p k : ℕ) : Subgroup G := (powMonoidHom (p ^ k) : G →* G).range
def T (p k : ℕ) : Subgroup G := (powMonoidHom (p ^ k) : G →* G).ker
def D (p b i : ℕ) : Subgroup G := P p (i + 1) ⊔ (P p i ⊓ T p (b - i))

instance P_char (p k : ℕ) : (P p k : Subgroup G).Characteristic :=
  characteristic_iff_map_le.2 fun e => by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e y, by simp⟩

instance T_char (p k : ℕ) : (T p k : Subgroup G).Characteristic :=
  characteristic_iff_map_le.2 fun e => by
    rintro _ ⟨y, hy, rfl⟩
    have h : y ^ (p ^ k) = 1 := hy
    change (e y) ^ (p ^ k) = 1
    rw [← map_pow, h, map_one]

theorem sup_char {H K : Subgroup G} [H.Characteristic] [K.Characteristic] :
    (H ⊔ K).Characteristic :=
  characteristic_iff_map_le.2 fun e => by
    rw [Subgroup.map_sup]
    exact sup_le_sup (characteristic_iff_map_le.1 ‹_› e) (characteristic_iff_map_le.1 ‹_› e)

theorem inf_char {H K : Subgroup G} [H.Characteristic] [K.Characteristic] :
    (H ⊓ K).Characteristic :=
  characteristic_iff_map_le.2 fun e => (map_inf_le _ _ _).trans
    (inf_le_inf (characteristic_iff_map_le.1 ‹_› e) (characteristic_iff_map_le.1 ‹_› e))

instance D_char (p b i : ℕ) : (D p b i : Subgroup G).Characteristic := by
  have : (P p i ⊓ T p (b - i) : Subgroup G).Characteristic := inf_char
  exact sup_char

theorem P_succ (p k : ℕ) : (P p (k + 1) : Subgroup G) ≤ P p k := by
  rintro _ ⟨y, rfl⟩
  exact ⟨y ^ p, by simp [← pow_mul, pow_succ']⟩

end Comm

variable {p : ℕ}

theorem not_dvd_pow [Fact p.Prime] {a i : ℕ} (h : i < a) :
    ¬ ((p : ZMod (p ^ a)) ^ (i + 1) ∣ (p : ZMod (p ^ a)) ^ i) := by
  have hp : p.Prime := Fact.out
  rintro ⟨c, hc⟩
  have nil : IsNilpotent ((p : ZMod (p ^ a)) * c) := by
    refine ⟨a, ?_⟩
    rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have z : (p : ZMod (p ^ a)) ^ i * (1 - p * c) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    conv_lhs => rw [hc]
    ring
  rw [nil.isUnit_one_sub.mul_left_eq_zero, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt] at z
  omega

theorem dvd_of_mul_zero [Fact p.Prime] {a b : ℕ} (hab : b ≤ a) (z : ZMod (p ^ a))
    (h : (p : ZMod (p ^ a)) ^ b * z = 0) : (p : ZMod (p ^ a)) ^ (a - b) ∣ z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e : (z.val : ZMod (p ^ a)) = z := ZMod.natCast_zmod_val z
  rw [← e, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have : p ^ b * p ^ (a - b) ∣ p ^ b * z.val := by
    rwa [← pow_add, Nat.add_sub_cancel' hab]
  have d := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos b) this
  have := Nat.cast_dvd_cast (α := ZMod (p ^ a)) d
  rwa [e, Nat.cast_pow] at this

abbrev R2 (p a b : ℕ) : Type := Multiplicative (ZMod (p ^ a) × ZMod (p ^ b))

def X (p a b k : ℕ) : R2 p a b := Multiplicative.ofAdd ((p : ZMod (p ^ a)) ^ k, 0)
def Y (p a b k : ℕ) : R2 p a b := Multiplicative.ofAdd (0, (p : ZMod (p ^ b)) ^ k)

theorem X_mem (a b k : ℕ) : X p a b k ∈ P p k :=
  ⟨X p a b 0, by
    apply Multiplicative.toAdd.injective
    simp [X, powMonoidHom_apply]⟩

theorem Y_mem (a b k : ℕ) : Y p a b k ∈ P p k :=
  ⟨Y p a b 0, by
    apply Multiplicative.toAdd.injective
    simp [Y, powMonoidHom_apply]⟩

theorem mem_P {a b k : ℕ} {g : R2 p a b} (h : g ∈ P p k) :
    (p : ZMod (p ^ a)) ^ k ∣ g.toAdd.1 ∧ (p : ZMod (p ^ b)) ^ k ∣ g.toAdd.2 := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨⟨y.toAdd.1, ?_⟩, ⟨y.toAdd.2, ?_⟩⟩ <;>
    simp [powMonoidHom_apply, toAdd_pow]

theorem X_not [Fact p.Prime] {a b k : ℕ} (h : k < a) : X p a b k ∉ P p (k + 1) := fun m =>
  not_dvd_pow h (mem_P m).1

theorem Y_not [Fact p.Prime] {a b k : ℕ} (h : k < b) : Y p a b k ∉ P p (k + 1) := fun m =>
  not_dvd_pow h (mem_P m).2

theorem P_top (a b : ℕ) : (P p 0 : Subgroup (R2 p a b)) = ⊤ :=
  top_unique fun x _ => ⟨x, by simp [powMonoidHom_apply]⟩

theorem P_bot {a b : ℕ} (h : b ≤ a) : (P p a : Subgroup (R2 p a b)) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  rw [mem_bot]
  apply Multiplicative.toAdd.injective
  have e1 : ((p : ZMod (p ^ a)) ^ a) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have e2 : ((p : ZMod (p ^ b)) ^ a) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ h
  ext <;> simp [powMonoidHom_apply, toAdd_pow, e1, e2]

theorem card_R2 [Fact p.Prime] (a b : ℕ) : Nat.card (R2 p a b) = p ^ (a + b) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]

theorem relc {G : Type u} [Group G] {H K : Subgroup G} (l : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  rw [← (H.subgroupOf K).card_mul_index, Nat.card_congr (subgroupOfEquivOfLe l).toEquiv, mul_comm]
  rfl

/-- The case `a > b`. -/
theorem unequal [Fact p.Prime] {a b : ℕ} (h : b < a) :
    (∃ S : Series (R2 p a b), AllChar S ∧ S.Strict ∧ S.length = a + b ∧
      ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = p) ∧
    (∃ S : Series (R2 p a b), CharSeries S) ∧
    ∀ S : Series (R2 p a b), CharSeries S → S.length = a + b := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ℕ → Subgroup (R2 p a b) := fun n =>
    if n < 2 * b then (if n % 2 = 0 then P p (n / 2) else D p b (n / 2)) else P p (n - b)
  have fc : ∀ n, (f n).Characteristic := fun n => by
    dsimp only [f]
    split_ifs <;> infer_instance
  have lt : ∀ n < a + b, f (n + 1) < f n := by
    intro n hn
    by_cases h1 : n < 2 * b
    · rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hib : i < b := by omega
        have e1 : f n = P p i := by
          dsimp only [f]
          rw [ite_eq_left h1, ite_eq_left (by omega), show n / 2 = i by omega]
        have e2 : f (n + 1) = D p b i := by
          dsimp only [f]
          rw [ite_eq_left (by omega), ite_eq_right (by omega), show (n + 1) / 2 = i by omega]
        rw [e1, e2]
        refine lt_of_le_of_ne (sup_le (P_succ p i) inf_le_left) fun e => ?_
        have m : X p a b i ∈ D p b i := e ▸ X_mem a b i
        obtain ⟨u, hu, v, ⟨hv, hv'⟩, uv⟩ := mem_sup.1 m
        have du := (mem_P hu).1
        have dv : (p : ZMod (p ^ a)) ^ (i + 1) ∣ v.toAdd.1 := by
          obtain ⟨w, rfl⟩ := hv
          have hv'' : (w ^ (p ^ i)) ^ (p ^ (b - i)) = 1 := hv'
          rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hib.le] at hv''
          have z : (p : ZMod (p ^ a)) ^ b * w.toAdd.1 = 0 := by
            have := congrArg (fun x => (Multiplicative.toAdd x).1) hv''
            simpa [toAdd_pow] using this
          have d := mul_dvd_mul (dvd_refl ((p : ZMod (p ^ a)) ^ i)) (dvd_of_mul_zero h.le _ z)
          rw [← pow_add] at d
          have e : (powMonoidHom (p ^ i) w).toAdd.1 = (p : ZMod (p ^ a)) ^ i * w.toAdd.1 := by
            simp [powMonoidHom_apply, toAdd_pow]
          rw [e]
          exact (pow_dvd_pow _ (by omega)).trans d
        have s : (p : ZMod (p ^ a)) ^ i = u.toAdd.1 + v.toAdd.1 := by
          have := congrArg (fun x => (Multiplicative.toAdd x).1) uv
          simpa [X] using this.symm
        exact not_dvd_pow (show i < a by omega) (s ▸ dvd_add du dv)
      · have hib : i < b := by omega
        have e1 : f n = D p b i := by
          dsimp only [f]
          rw [ite_eq_left h1, ite_eq_right (by omega), show n / 2 = i by omega]
        have e2 : f (n + 1) = P p (i + 1) := by
          dsimp only [f]
          by_cases h2 : n + 1 < 2 * b
          · rw [ite_eq_left h2, ite_eq_left (by omega), show (n + 1) / 2 = i + 1 by omega]
          · rw [ite_eq_right h2, show n + 1 - b = i + 1 by omega]
        rw [e1, e2]
        refine lt_of_le_of_ne le_sup_left fun e => Y_not (p := p) (a := a) hib ?_
        rw [e]
        refine Subgroup.mem_sup_right ⟨Y_mem a b i, ?_⟩
        change Y p a b i ^ (p ^ (b - i)) = 1
        apply Multiplicative.toAdd.injective
        have z : (p : ZMod (p ^ b)) ^ b = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        have z' : (p : ZMod (p ^ b)) ^ (b - i) * (p : ZMod (p ^ b)) ^ i = 0 := by
          rw [← pow_add, Nat.sub_add_cancel hib.le, z]
        ext <;> simp [Y, toAdd_pow, z']
    · have e1 : f n = P p (n - b) := ite_eq_right h1
      have e2 : f (n + 1) = P p (n - b + 1) := by
        dsimp only [f]
        rw [ite_eq_right (by omega), show n + 1 - b = n - b + 1 by omega]
      rw [e1, e2]
      refine lt_of_le_of_ne (P_succ p _) fun e => X_not (p := p) (b := b)
        (show n - b < a by omega) ?_
      rw [e]
      exact X_mem a b _
  have h0 : f 0 = ⊤ := by
    dsimp only [f]
    by_cases hb : 0 < 2 * b
    · rw [ite_eq_left hb, ite_eq_left rfl]
      exact P_top a b
    · rw [ite_eq_right hb, Nat.zero_sub]
      exact P_top a b
  have hn : f (a + b) = ⊥ := by
    dsimp only [f]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact P_bot h.le
  let S := mkSeries (a + b) f h0 hn fun i hi => (lt i hi).le
  have len : S.length = a + b := rfl
  have tmS : ∀ n ≤ a + b, tm S n = f n := fun n hn => tm_mkSeries hn
  have st : S.Strict := strict_iff.2 fun k hk => by
    rw [tmS (k + 1) hk, tmS k (Nat.le_of_lt hk)]
    exact (lt k hk).ne
  have ch : AllChar S := fun i => by
    rw [← tm_val S i, tmS _ (Nat.le_of_lt_succ i.2)]
    exact fc _
  have G := card_R2 (p := p) a b
  have index : ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = p := by
    intro i
    have hi : (i : ℕ) < a + b := i.2
    have c : ∀ n ≤ a + b, Nat.card (tm S n) = p ^ (a + b - n) := card_terms G S st len
    have l : S.term i.succ ≤ S.term i.castSucc := S.step i
    have m := relc l
    have c1 : Nat.card (S.term i.succ) = p ^ (a + b - (i + 1)) := by
      rw [term_succ]
      exact c _ hi
    have c2 : Nat.card (S.term i.castSucc) = p ^ (a + b - i) := by
      rw [term_castSucc]
      exact c _ hi.le
    rw [c1, c2, show a + b - (i : ℕ) = a + b - (i + 1) + 1 by omega, pow_succ'] at m
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) m
  obtain ⟨U, hU, rU⟩ := refineCharacteristic ch st
  have lenU : U.length = a + b := le_antisymm (pow_length_le G U hU.2.1)
    (len ▸ OperatorJordanHolder.length_le_of_refines rU)
  exact ⟨⟨S, ch, st, len, index⟩, ⟨U, hU⟩, fun V hV => (charSeries_length hV hU).trans lenU⟩

/-- The case `a = b`. -/
theorem equal [Fact p.Prime] (a : ℕ) :
    (∃ S : Series (R2 p a a), CharSeries S ∧ S.length = a ∧
      ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = p ^ 2) ∧
    ∀ S : Series (R2 p a a), CharSeries S → S.length = a := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ℕ → Subgroup (R2 p a a) := fun n => P p n
  have lt : ∀ n < a, f (n + 1) < f n := fun n hn =>
    lt_of_le_of_ne (P_succ p n) fun e => X_not (p := p) (b := a) hn
      (show X p a a n ∈ f (n + 1) from e ▸ X_mem a a n)
  let S := mkSeries a f (P_top a a) (P_bot le_rfl) fun i hi => (lt i hi).le
  have tmS : ∀ n ≤ a, tm S n = P p n := fun n hn => tm_mkSeries hn
  have st : S.Strict := strict_iff.2 fun k hk => by
    rw [tmS (k + 1) hk, tmS k (Nat.le_of_lt hk)]
    exact (lt k hk).ne
  have ch : AllChar S := fun i => by
    rw [← tm_val S i, tmS _ (Nat.le_of_lt_succ i.2)]
    infer_instance
  have no : ∀ i < a, ∀ Z : Subgroup (R2 p a a), Z.Characteristic →
      ¬ (P p (i + 1) < Z ∧ Z < P p i) := by
    rintro i hi Z hZ ⟨l, r⟩
    obtain ⟨g, gZ, gn⟩ := exists_mem_notMem_of_lt l
    obtain ⟨w, hw⟩ := r.le gZ
    have hw' : w ^ (p ^ i) = g := hw
    have unit : ∀ z : ZMod (p ^ a), ¬ (p : ZMod (p ^ a)) ∣ z → IsUnit z := by
      intro z hz
      have e : (z.val : ZMod (p ^ a)) = z := ZMod.natCast_zmod_val z
      rw [← e, ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 fun d => ?_)))
      exact hz (e ▸ Nat.cast_dvd_cast d)
    have nd : ¬ ((p : ZMod (p ^ a)) ∣ w.toAdd.1 ∧ (p : ZMod (p ^ a)) ∣ w.toAdd.2) := by
      rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      apply gn
      refine ⟨Multiplicative.ofAdd (c, d), ?_⟩
      rw [← hw']
      apply Multiplicative.toAdd.injective
      ext <;> simp [powMonoidHom_apply, toAdd_pow, hc, hd, pow_succ, mul_assoc]
    let sw : R2 p a a ≃* R2 p a a := (AddEquiv.prodComm).toMultiplicative
    have move : ∀ v : R2 p a a, IsUnit v.toAdd.1 →
        ∃ e : R2 p a a ≃* R2 p a a, e v = X p a a 0 := by
      rintro v ⟨u, hu⟩
      let e : (ZMod (p ^ a) × ZMod (p ^ a)) ≃+ (ZMod (p ^ a) × ZMod (p ^ a)) :=
        { toFun := fun x => (↑u⁻¹ * x.1, x.2 - v.toAdd.2 * (↑u⁻¹ * x.1))
          invFun := fun x => (↑u * x.1, x.2 + v.toAdd.2 * x.1)
          left_inv := fun x => by ext <;> simp
          right_inv := fun x => by ext <;> simp
          map_add' := fun x y => by
            ext
            · simp [mul_add]
            · simp
              ring }
      refine ⟨e.toMultiplicative, ?_⟩
      apply Multiplicative.toAdd.injective
      change e v.toAdd = (_, _)
      ext <;> simp [e, ← hu]
    have image : ∃ e : R2 p a a ≃* R2 p a a, e w = X p a a 0 := by
      by_cases h1 : (p : ZMod (p ^ a)) ∣ w.toAdd.1
      · have h2 := unit _ fun h2 => nd ⟨h1, h2⟩
        obtain ⟨e, he⟩ := move (sw w) h2
        exact ⟨sw.trans e, he⟩
      · exact move w (unit _ h1)
    obtain ⟨e, he⟩ := image
    have stable : ∀ (e : R2 p a a ≃* R2 p a a), ∀ z ∈ Z, e z ∈ Z := fun e z hz =>
      characteristic_iff_map_le.1 hZ e ⟨z, hz, rfl⟩
    have xZ : X p a a i ∈ Z := by
      have : e g = X p a a i := by
        rw [← hw', map_pow, he]
        apply Multiplicative.toAdd.injective
        simp [X, toAdd_pow]
      exact this ▸ stable e g gZ
    have yZ : Y p a a i ∈ Z := by
      have : sw (X p a a i) = Y p a a i := rfl
      exact this ▸ stable sw _ xZ
    refine r.not_ge ?_
    rintro _ ⟨v, rfl⟩
    have : powMonoidHom (p ^ i) v = X p a a i ^ v.toAdd.1.val * Y p a a i ^ v.toAdd.2.val := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [X, Y, powMonoidHom_apply, toAdd_pow, toAdd_mul, mul_comm]
    rw [this]
    exact mul_mem (pow_mem xZ _) (pow_mem yZ _)
  have cs : CharSeries S := ⟨ch, st, fun i Z hZ => by
    rw [term_succ, term_castSucc, tmS _ i.2, tmS _ (Nat.le_of_lt i.2)]
    exact no i i.2 Z hZ⟩
  have cardP : ∀ n ≤ a, Nat.card (P p n : Subgroup (R2 p a a)) = p ^ (a - n) * p ^ (a - n) := by
    intro n hn
    let A : AddSubgroup (ZMod (p ^ a)) := AddSubgroup.zmultiples ((p ^ n : ℕ) : ZMod (p ^ a))
    have cA : Nat.card A = p ^ (a - n) := by
      rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero),
        Nat.gcd_eq_right (pow_dvd_pow _ hn), Nat.pow_div hn hp.pos]
    have mem : ∀ z : ZMod (p ^ a), z ∈ A ↔ ∃ c, z = (p : ZMod (p ^ a)) ^ n * c := by
      intro z
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by simp [mul_comm]⟩
      · rintro ⟨c, rfl⟩
        refine ⟨(c.val : ℤ), ?_⟩
        simp [mul_comm]
    have e : (P p n : Subgroup (R2 p a a)) ≃ A × A :=
      { toFun := fun g => (⟨g.1.toAdd.1, (mem _).2 (mem_P g.2).1⟩,
          ⟨g.1.toAdd.2, (mem _).2 (mem_P g.2).2⟩)
        invFun := fun x => ⟨Multiplicative.ofAdd (x.1.1, x.2.1), by
          obtain ⟨c, hc⟩ := (mem _).1 x.1.2
          obtain ⟨d, hd⟩ := (mem _).1 x.2.2
          refine ⟨Multiplicative.ofAdd (c, d), ?_⟩
          apply Multiplicative.toAdd.injective
          ext <;> simp [powMonoidHom_apply, toAdd_pow, hc, hd]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, cA]
  refine ⟨⟨S, cs, rfl, fun i => ?_⟩, fun V hV => charSeries_length hV cs⟩
  have hi : (i : ℕ) < a := i.2
  have m := relc (S.step i)
  rw [term_succ, term_castSucc, tmS _ hi, tmS _ hi.le] at m ⊢
  rw [cardP _ hi, cardP _ hi.le] at m
  rw [show a - (i : ℕ) = a - (i + 1) + 1 by omega, pow_succ'] at m
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (pow_pos hp.pos (a - (i + 1))) (pow_pos hp.pos (a - (i + 1)))) (m.trans ?_)
  ring

/-- x.grp.series.mixed-sheet.22.solution -/
theorem ex22 :
    (∀ (p a b : ℕ) [Fact p.Prime], b ≤ a → 1 ≤ b →
      (∃ S : Series (R2 p a b), CharSeries S) ∧
      ∀ S : Series (R2 p a b), CharSeries S → S.length = if b < a then a + b else a) ∧
    (∀ S : Series (R2 2 1 1), CharSeries S → S.length = 1) ∧
    (∀ S : Series (R2 2 2 1), CharSeries S → S.length = 3) ∧
    (∀ S : Series (R2 2 2 2), CharSeries S → S.length = 2) ∧
    (∀ S : Series (R2 2 3 1), CharSeries S → S.length = 4) ∧
    (∀ S : Series (R2 2 3 2), CharSeries S → S.length = 5) ∧
    (∀ S : Series (R2 3 1 1), CharSeries S → S.length = 1) ∧
    (∀ S : Series (R2 3 2 1), CharSeries S → S.length = 3) ∧
    (∀ (p a b : ℕ) [Fact p.Prime], b < a → ∃ S : Series (R2 p a b),
      (∀ i, (S.term i).Characteristic) ∧ S.Strict ∧ S.length = a + b ∧
      ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = p) ∧
    (∀ (p a : ℕ) [Fact p.Prime], ∃ S : Series (R2 p a a), CharSeries S ∧ S.length = a ∧
      ∀ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = p ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun p a b _ h _ => ?_, (equal (p := 2) 1).2, (unequal (p := 2) (by omega)).2.2,
    (equal (p := 2) 2).2, (unequal (p := 2) (by omega)).2.2, (unequal (p := 2) (by omega)).2.2,
    (equal (p := 3) 1).2, (unequal (p := 3) (by omega)).2.2,
    fun p a b _ h => (unequal h).1, fun p a _ => (equal a).1⟩
  by_cases hab : b < a
  · simp only [ite_eq_left hab]
    exact (unequal hab).2
  · obtain rfl : a = b := by omega
    simp only [ite_eq_right hab]
    obtain ⟨S, hS, _⟩ := (equal (p := p) a).1
    exact ⟨⟨S, hS⟩, (equal a).2⟩

end Rank2

/-! ### Exercise 23: groups of order at most 15 -/

section Small

open Arche.Drills.Items TwentyEightGroups TwoRunsPSquaredQ
open Arche.Lessons.Astra.ClassificationListUpTo1.Shared (M size card)

theorem simple_small {G : Type u} [Group G] [Finite G] (h : IsSimpleGroup G)
    (n : Nat.card G ≤ 15) : (Nat.card G).Prime ∧ ∀ x y : G, x * y = y * x := by
  have := Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty.order_by_order (G := G) (by omega)
  exact ⟨this.1, this.2.2⟩

/-- A small product of simple groups is abelian, with exponent dividing `30030`. -/
theorem cr_small {G : Type u} [Group G] [Finite G] (h : CR G) (n : Nat.card G ≤ 15) :
    (∀ x y : G, x * y = y * x) ∧ ∀ g : G, g ^ 30030 = 1 := by
  obtain ⟨k, S, hS, hs⟩ := h
  have le : ∀ i, Nat.card (S i) ≤ 15 := fun i =>
    le_trans (Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card _)) n
  have pr := fun i => simple_small (hs i) (le i)
  have comm : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, x * y = y * x := by
    intro i j x hx y hy
    by_cases e : i = j
    · subst e
      exact congrArg Subtype.val ((pr i).2 ⟨x, hx⟩ ⟨y, hy⟩)
    · exact (Subgroup.commute_of_normal_of_disjoint _ _ (hS.normal i) (hS.normal j)
        (hS.indep.pairwiseDisjoint e) x y hx hy).eq
  have cen : ∀ x y : G, x * y = y * x := by
    have : ∀ i, S i ≤ center G := by
      intro i x hx
      rw [mem_center_iff]
      intro g
      have all : (⨆ j, S j) ≤ centralizer {x} := iSup_le fun j y hy => by
        refine mem_centralizer_iff.2 fun z hz => ?_
        rw [Set.mem_singleton_iff.1 hz]
        exact comm i j x hx y hy
      exact (mem_centralizer_iff.1 (all (hS.generate ▸ mem_top g)) x rfl).symm
    intro x y
    have top : center G = ⊤ := top_unique (hS.generate ▸ iSup_le this)
    exact (mem_center_iff.1 (top ▸ mem_top y : y ∈ center G)) x
  refine ⟨cen, fun g => ?_⟩
  let E : Subgroup G :=
    { carrier := {g | g ^ 30030 = 1}
      one_mem' := one_pow _
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ 30030 = 1
        rw [(show Commute a b from cen a b).mul_pow, show a ^ 30030 = 1 from ha,
          show b ^ 30030 = 1 from hb, one_mul]
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ 30030 = 1
        rw [inv_pow, show a ^ 30030 = 1 from ha, inv_one] }
  have all : (⨆ j, S j) ≤ E := iSup_le fun j y hy => by
    change y ^ 30030 = 1
    have p15 : Nat.card (S j) ≤ 15 := le j
    have prime := (pr j).1
    have d : Nat.card (S j) ∣ 30030 := by
      generalize Nat.card (S j) = q at p15 prime ⊢
      interval_cases q <;> first | norm_num; done | exact absurd prime (by decide)
    have : (⟨y, hy⟩ : S j) ^ 30030 = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 ((_root_.orderOf_dvd_natCard _).trans d)
    exact congrArg Subtype.val this
  exact all (hS.generate ▸ mem_top g)

theorem cr_prime {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] (h : Nat.card G = p) : CR G := by
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ (Fact.out : p.Prime).ne_zero)
  exact cr_simple (isSimpleGroup_of_prime_card h)

theorem cr_C (p : ℕ) [Fact p.Prime] : CR (C p) :=
  cr_prime ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))

theorem cr_C_mul (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) (a : CR (C m))
    (b : CR (C n)) : CR (C (m * n)) := by
  have e : C (m * n) ≃* C m × C n :=
    (ZMod.chineseRemainder h).toAddEquiv.toMultiplicative.trans
      (MulEquiv.prodMultiplicative (ZMod m) (ZMod n))
  exact cr_equiv e.symm (cr_prod a b)

def SA : List (Fin 28) := [0, 1, 2, 4, 5, 6, 8, 11, 15, 16, 18, 20, 24, 25, 27]

theorem cr_models : ∀ i ∈ SA, CR (M i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have c1 : CR (C 1) := by
    have : Subsingleton (C 1) := inferInstanceAs (Subsingleton (ZMod 1))
    exact cr_of_gen fun K _ => Subsingleton.elim _ _
  have c6 : CR (C 6) := cr_C_mul 2 3 (by decide) (cr_C 2) (cr_C 3)
  have c22 : CR (C 2 × C 2) := cr_prod (cr_C 2) (cr_C 2)
  have c222 : CR Triples :=
    cr_equiv ((MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2 × ZMod 2)).trans
      ((MulEquiv.refl (C 2)).prodCongr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)))).symm
      (cr_prod (cr_C 2) c22)
  intro i hi
  simp only [SA, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact c1
  · exact cr_C 2
  · exact cr_C 3
  · exact c22
  · exact cr_C 5
  · exact c6
  · exact cr_C 7
  · exact c222
  · exact cr_prod (cr_C 3) (cr_C 3)
  · exact cr_C_mul 2 5 (by decide) (cr_C 2) (cr_C 5)
  · exact cr_C 11
  · exact cr_prod c6 (cr_C 2)
  · exact cr_C 13
  · exact cr_C_mul 2 7 (by decide) (cr_C 2) (cr_C 7)
  · exact cr_C_mul 3 5 (by decide) (cr_C 3) (cr_C 5)

theorem not_comm {G : Type} [Group G] (a b : G) (h : a * b ≠ b * a)
    (c : ∀ x y : G, x * y = y * x) : False := h (c a b)

theorem not_pow {G : Type} [Group G] (a : G) (h : a ^ 30030 ≠ 1)
    (c : ∀ g : G, g ^ 30030 = 1) : False := h (c a)

theorem size_pos : ∀ i, size i ≠ 0 := by decide

theorem size_le : ∀ i, size i ≤ 15 := by decide

theorem not_cr_models (i : Fin 28) (hi : i ∉ SA) : ¬ CR (M i) := by
  intro h
  have fin : Finite (M i) := Nat.finite_of_card_ne_zero (by rw [card]; exact size_pos i)
  have small : Nat.card (M i) ≤ 15 := by
    rw [card]
    exact size_le i
  obtain ⟨comm, pow⟩ := cr_small h small
  fin_cases i <;> try exact absurd (by decide) hi
  · exact not_pow (G := C 4) (Multiplicative.ofAdd (1 : ZMod 4)) (by
      rw [pow_eq_pow_mod 30030 (show ((Multiplicative.ofAdd (1 : ZMod 4)) : C 4) ^ 4 = 1 by decide)]
      decide) pow
  · exact not_comm (G := Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide) comm
  · exact not_pow (G := C 8) (Multiplicative.ofAdd (1 : ZMod 8)) (by
      rw [pow_eq_pow_mod 30030 (show ((Multiplicative.ofAdd (1 : ZMod 8)) : C 8) ^ 8 = 1 by decide)]
      decide) pow
  · exact not_pow (G := C 4 × C 2) (Multiplicative.ofAdd (1 : ZMod 4), 1) (by
      rw [pow_eq_pow_mod 30030 (show ((Multiplicative.ofAdd (1 : ZMod 4), 1) : C 4 × C 2) ^ 4 = 1 by decide)]
      decide) pow
  · exact not_comm (G := DihedralGroup 4) (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) comm
  · exact not_comm (G := QuaternionGroup 2) (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide) comm
  · exact not_pow (G := C 9) (Multiplicative.ofAdd (1 : ZMod 9)) (by
      rw [pow_eq_pow_mod 30030 (show ((Multiplicative.ofAdd (1 : ZMod 9)) : C 9) ^ 9 = 1 by decide)]
      decide) pow
  · exact not_comm (G := DihedralGroup 5) (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) comm
  · exact not_pow (G := C 12) (Multiplicative.ofAdd (1 : ZMod 12)) (by
      rw [pow_eq_pow_mod 30030 (show ((Multiplicative.ofAdd (1 : ZMod 12)) : C 12) ^ 12 = 1 by decide)]
      decide) pow
  · exact A4_not_cr h
  · exact not_comm (G := DihedralGroup 6) (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) comm
  · exact not_comm (G := QuaternionGroup 3) (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide) comm
  · exact not_comm (G := DihedralGroup 7) (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) comm

/-- There is a cyclic normal subgroup with abelian quotient. -/
def Meta (G : Type u) [Group G] : Prop :=
  ∃ a : G, (∀ g : G, ∃ k : ℤ, g * a * g⁻¹ = a ^ k) ∧ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ zpowers a

theorem meta_allSimple {G : Type u} [Group G] (h : Meta G) : Length.AllSimple G := by
  obtain ⟨a, ha, hc⟩ := h
  have sub : ∀ Z : Subgroup G, Z ≤ zpowers a → Z.Normal := by
    refine fun Z le => ⟨fun y hy g => ?_⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (le hy)
    obtain ⟨k, hk⟩ := ha g
    have e : g * a ^ n * g⁻¹ = (a ^ n) ^ k := by
      rw [← conj_zpow, hk, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [e]
    exact zpow_mem hy _
  intro H K ⟨hH, hK, lt, no⟩
  have nX : ∀ Z : Subgroup G, K ≤ Z → Z ≤ H → Z.Normal := by
    intro Z l r
    by_cases c : H ⊓ zpowers a ≤ K
    · refine ⟨fun x hx g => ?_⟩
      have m : g * x * g⁻¹ * x⁻¹ ∈ K := by
        have q : g * x * g⁻¹ * x⁻¹ ∈ H := mul_mem (hH.conj_mem x (r hx) g) (inv_mem (r hx))
        exact c ⟨q, hc g x⟩
      have e : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
      rw [e]
      exact mul_mem (l m) hx
    · have nHN : (H ⊓ zpowers a).Normal := sub _ inf_le_right
      have top : K ⊔ (H ⊓ zpowers a) = H := by
        have le : K ⊔ (H ⊓ zpowers a) ≤ H := sup_le lt.le inf_le_left
        by_contra ne
        have k : K < K ⊔ (H ⊓ zpowers a) :=
          lt_of_le_of_ne le_sup_left fun e => c (le_sup_right.trans e.ge)
        exact no _ inferInstance ⟨k, lt_of_le_of_ne le ne⟩
      have e : Z = K ⊔ (Z ⊓ zpowers a) := by
        refine le_antisymm (fun x hx => ?_) (sup_le l inf_le_left)
        have : x ∈ K ⊔ (H ⊓ zpowers a) := top.symm ▸ r hx
        obtain ⟨k, hk, n, hn, rfl⟩ := mem_sup_of_normal_right.1 this
        have nZ : n ∈ Z := by
          have e : n = k⁻¹ * (k * n) := by group
          rw [e]
          exact mul_mem (inv_mem (l hk)) hx
        exact mul_mem (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right ⟨nZ, hn.2⟩)
      have : (Z ⊓ zpowers a).Normal := sub _ inf_le_right
      rw [e]
      infer_instance
  have nK : (K.subgroupOf H).Normal := inferInstance
  refine ⟨nK, ?_⟩
  have : Nontrivial (H ⧸ K.subgroupOf H) := by
    rw [← not_subsingleton_iff_nontrivial, QuotientGroup.subsingleton_iff, subgroupOf_eq_top]
    exact lt.not_ge
  refine { eq_bot_or_eq_top_of_normal := fun L _ => ?_ }
  let Z : Subgroup G := (L.comap (QuotientGroup.mk' (K.subgroupOf H))).map H.subtype
  have l : K ≤ Z := fun x hx => by
    refine ⟨⟨x, lt.le hx⟩, ?_, rfl⟩
    have : (QuotientGroup.mk' (K.subgroupOf H)) ⟨x, lt.le hx⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).2 hx
    change (QuotientGroup.mk' (K.subgroupOf H)) ⟨x, lt.le hx⟩ ∈ L
    rw [this]
    exact one_mem _
  have r : Z ≤ H := map_subtype_le _
  have back : L = ⊥ ∨ L = ⊤ := by
    by_cases e1 : Z = K
    · left
      refine eq_bot_iff.2 fun q hq => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf H) q
      have : (x : G) ∈ Z := ⟨x, hq, rfl⟩
      rw [e1] at this
      exact (QuotientGroup.eq_one_iff _).2 this
    · have e2 : Z = H := by
        by_contra e2
        exact no Z (nX Z l r) ⟨lt_of_le_of_ne l (Ne.symm e1), lt_of_le_of_ne r e2⟩
      right
      refine top_unique fun q _ => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf H) q
      have : (x : G) ∈ Z := e2.symm ▸ x.2
      obtain ⟨y, hy, e⟩ := this
      rw [← Subtype.ext (show (y : G) = x from e)]
      exact hy
  exact back

theorem meta_comm {G : Type u} [Group G] (h : ∀ x y : G, x * y = y * x) : Meta G :=
  ⟨1, fun g => ⟨0, by simp⟩, fun x y => by
    have : x * y * x⁻¹ * y⁻¹ = 1 := by
      rw [h x y]
      group
    rw [this]
    exact one_mem _⟩

theorem meta_equiv {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) (h : Meta H) :
    Meta G := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨e.symm a, fun g => ?_, fun x y => ?_⟩
  · obtain ⟨k, hk⟩ := ha (e g)
    refine ⟨k, e.injective ?_⟩
    simpa using hk
  · obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hc (e x) (e y))
    refine mem_zpowers_iff.2 ⟨n, e.injective ?_⟩
    simpa using hn

theorem meta_of {G : Type} [Group G] (a : G) (m : ℕ)
    (h1 : ∀ g : G, ∃ k : Fin m, g * a * g⁻¹ = a ^ k.val)
    (h2 : ∀ x y : G, ∃ k : Fin m, x * y * x⁻¹ * y⁻¹ = a ^ k.val) : Meta G := by
  refine ⟨a, fun g => ?_, fun x y => ?_⟩
  · obtain ⟨k, hk⟩ := h1 g
    exact ⟨(k.val : ℤ), by rw [zpow_natCast]; exact hk⟩
  · obtain ⟨k, hk⟩ := h2 x y
    exact hk ▸ pow_mem (mem_zpowers a) _

theorem meta_models (i : Fin 28) (hi : i ≠ 21) : Meta (M i) := by
  fin_cases i
  · exact meta_comm (G := C 1) mul_comm
  · exact meta_comm (G := C 2) mul_comm
  · exact meta_comm (G := C 3) mul_comm
  · exact meta_comm (G := C 4) mul_comm
  · exact meta_comm (G := C 2 × C 2) mul_comm
  · exact meta_comm (G := C 5) mul_comm
  · exact meta_comm (G := C 6) mul_comm
  · exact meta_of (G := Equiv.Perm (Fin 3)) (Equiv.swap 0 1 * Equiv.swap 1 2) 3
      (by decide) (by decide)
  · exact meta_comm (G := C 7) mul_comm
  · exact meta_comm (G := C 8) mul_comm
  · exact meta_comm (G := C 4 × C 2) mul_comm
  · exact meta_comm (G := Triples) mul_comm
  · exact meta_of (G := DihedralGroup 4) (DihedralGroup.r 1) 4 (by decide) (by decide)
  · exact meta_of (G := QuaternionGroup 2) (QuaternionGroup.a 1) 4 (by decide) (by decide)
  · exact meta_comm (G := C 9) mul_comm
  · exact meta_comm (G := C 3 × C 3) mul_comm
  · exact meta_comm (G := C 10) mul_comm
  · exact meta_of (G := DihedralGroup 5) (DihedralGroup.r 1) 5 (by decide) (by decide)
  · exact meta_comm (G := C 11) mul_comm
  · exact meta_comm (G := C 12) mul_comm
  · exact meta_comm (G := C 6 × C 2) mul_comm
  · exact absurd rfl hi
  · exact meta_of (G := DihedralGroup 6) (DihedralGroup.r 1) 6 (by decide) (by decide)
  · exact meta_of (G := QuaternionGroup 3) (QuaternionGroup.a 1) 6 (by decide) (by decide)
  · exact meta_comm (G := C 13) mul_comm
  · exact meta_comm (G := C 14) mul_comm
  · exact meta_of (G := DihedralGroup 7) (DihedralGroup.r 1) 7 (by decide) (by decide)
  · exact meta_comm (G := C 15) mul_comm

theorem V_card : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem V_chief : IsChiefFactor V (⊥ : Subgroup A4) := by
  refine ⟨V_normal, inferInstance, ?_, fun Z hZ ⟨l, r⟩ => ?_⟩
  · refine bot_lt_iff_ne_bot.2 fun e => ?_
    have := V_card
    rw [e, card_bot] at this
    omega
  · have nv : ∀ v : A4, v * v = 1 → v ≠ 1 → ∃ g : A4, g * v * g⁻¹ ≠ 1 ∧ g * v * g⁻¹ ≠ v := by
      decide
    rcases sub_V Z r.le with e | e | e | e | e
    · exact l.ne e.symm
    · obtain ⟨g, a, b⟩ := nv v1 v1v (by decide)
      have m := hZ.conj_mem v1 (e ▸ mem_zpowers _) g
      rw [e, mem_zp v1v] at m
      exact m.elim a b
    · obtain ⟨g, a, b⟩ := nv v2 v2v (by decide)
      have m := hZ.conj_mem v2 (e ▸ mem_zpowers _) g
      rw [e, mem_zp v2v] at m
      exact m.elim a b
    · obtain ⟨g, a, b⟩ := nv v3 v3v (by decide)
      have m := hZ.conj_mem v3 (e ▸ mem_zpowers _) g
      rw [e, mem_zp v3v] at m
      exact m.elim a b
    · exact r.ne e

theorem not_allSimple {G : Type u} [Group G] [Finite G] (e : G ≃* A4) :
    ¬ Length.AllSimple G := by
  intro h
  let W : Subgroup G := V.comap e.toMonoidHom
  have nW : W.Normal := V_normal.comap _
  have cW : Nat.card W = 4 := by
    have : (W.map e.toMonoidHom) = V := map_comap_eq_self_of_surjective e.surjective _
    rw [Nat.card_congr (e.subgroupMap W).toEquiv]
    change Nat.card (W.map e.toMonoidHom) = 4
    rw [this, V_card]
  have chief : IsChiefFactor W (⊥ : Subgroup G) := by
    refine ⟨nW, inferInstance, ?_, fun Z hZ ⟨l, r⟩ => ?_⟩
    · refine bot_lt_iff_ne_bot.2 fun z => ?_
      rw [z, card_bot] at cW
      omega
    · refine V_chief.2.2.2 (Z.map e.toMonoidHom) (hZ.map _ e.surjective) ⟨?_, ?_⟩
      · refine bot_lt_iff_ne_bot.2 fun z => l.ne' ?_
        exact (map_eq_bot_iff_of_injective _ e.injective).1 z
      · have : (W.map e.toMonoidHom) = V := map_comap_eq_self_of_surjective e.surjective _
        exact this ▸ (map_lt_map_iff_of_injective e.injective).2 r
  obtain ⟨_, s⟩ := h W ⊥ chief
  have card : Nat.card (W ⧸ (⊥ : Subgroup G).subgroupOf W) = 4 := by
    rw [bot_subgroupOf, Nat.card_congr (QuotientGroup.quotientBot (G := W)).toEquiv, cW]
  have := (simple_small s (card.le.trans (by norm_num))).1
  rw [card] at this
  exact absurd this (by decide)

theorem len_chief_A4 : Length.len A4 = 3 ∧ Length.chiefLen A4 = 2 := by
  have z1 : zpowers v1 ≤ V := zp_le_V v1v
  have cz : Nat.card (zpowers v1) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two]; exact v1v) (by decide)
  have h12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; rfl
  have simp' : ∀ (H K : Subgroup A4) [(K.subgroupOf H).Normal] (p : ℕ), p.Prime → K ≤ H →
      Nat.card K * p = Nat.card H → IsSimpleGroup (H ⧸ K.subgroupOf H) := by
    intro H K _ p hp le c
    have : Fact p.Prime := ⟨hp⟩
    refine isSimpleGroup_of_prime_card (p := p) ?_
    have a := (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, ← c, mul_comm] at a
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos a).symm
  let S : Series A4 :=
    { length := 3
      term := ![⊤, V, zpowers v1, ⊥]
      first := rfl
      last := rfl
      step := fun i => by
        fin_cases i
        exacts [le_top, z1, bot_le] }
  have nz : ((zpowers v1).subgroupOf V).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have comm : ∀ a b : A4, a * a = 1 → b * b = 1 → b * a * b⁻¹ = a := by decide
    have : (g : A4) * (x : A4) * (g : A4)⁻¹ = x := comm _ _ x.2 g.2
    change (g : A4) * (x : A4) * (g : A4)⁻¹ ∈ zpowers v1
    rw [this]
    exact hx
  have comp : S.IsComposition := by
    intro i
    fin_cases i
    · refine ⟨(inferInstance : (V.subgroupOf ⊤).Normal), simp' ⊤ V 3 Nat.prime_three le_top ?_⟩
      rw [V_card, card_top, h12]
    · refine ⟨nz, simp' V (zpowers v1) 2 Nat.prime_two z1 ?_⟩
      rw [V_card, cz]
    · refine ⟨(inferInstance : ((⊥ : Subgroup A4).subgroupOf (zpowers v1)).Normal),
        simp' (zpowers v1) ⊥ 2 Nat.prime_two bot_le ?_⟩
      rw [cz, card_bot]
  let T : Series A4 :=
    { length := 2
      term := ![⊤, V, ⊥]
      first := rfl
      last := rfl
      step := fun i => by
        fin_cases i
        exacts [le_top, bot_le] }
  have chief : T.IsChief := by
    refine ChiefByFactors.isChief_of_no_between (fun i => ?_) (fun i => ?_) fun i Z hZ => ?_
    · fin_cases i
      · exact (inferInstance : (⊤ : Subgroup A4).Normal)
      · exact V_normal
      · exact (inferInstance : (⊥ : Subgroup A4).Normal)
    · fin_cases i
      · change V ≠ ⊤
        intro e
        have := V_card
        rw [e, card_top, h12] at this
        omega
      · change (⊥ : Subgroup A4) ≠ V
        exact V_chief.2.2.1.ne
    · fin_cases i
      · change ¬ (V < Z ∧ Z < ⊤)
        rintro ⟨l, r⟩
        have := hZ
        exact l.not_ge (normal_le_V Z r.ne)
      · exact V_chief.2.2.2 Z hZ
  exact ⟨(Length.length_eq comp).symm, (Length.chiefLength_eq chief).symm⟩

/-- x.grp.series.mixed-sheet.23.solution -/
theorem ex23 :
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 15 →
      (Length.rank G = Length.chiefLen G ↔ ∃ i ∈ SA, Nonempty (G ≃* M i)) ∧
      (Length.chiefLen G = Length.len G ↔ ¬ Nonempty (G ≃* A4)) ∧
      (2 ^ Length.len G = Nat.card G ↔ Nat.card G ∈ [1, 2, 4, 8]) ∧
      ((Length.rank G = Length.chiefLen G ∧ Length.chiefLen G = Length.len G ∧
          2 ^ Length.len G = Nat.card G) ↔
        ∃ i ∈ ([0, 1, 4, 11] : List (Fin 28)), Nonempty (G ≃* M i))) ∧
    SA.map size = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ∧
    (∀ i, Nat.card (M i) = size i) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 15 → ∃ i, Nonempty (G ≃* M i)) ∧
    Length.chiefLen A4 = 2 ∧ Length.len A4 = 3 := by
  refine ⟨fun G _ _ n => ?_, by decide, card,
    fun G _ _ n => Arche.Lessons.Astra.ClassificationListUpTo1.Cover.cover n,
    len_chief_A4.2, len_chief_A4.1⟩
  have all := Length.refineAndCount G
  have pos : ∀ i, size i ≠ 0 := by decide
  have fin : ∀ i, Finite (M i) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [card]; exact pos i)
  have a : Length.rank G = Length.chiefLen G ↔ CR G :=
    all.2.2.2.2.1.trans all.2.2.2.2.2
  have a' : CR G ↔ ∃ i ∈ SA, Nonempty (G ≃* M i) := by
    constructor
    · intro h
      obtain ⟨i, ⟨e⟩⟩ := Arche.Lessons.Astra.ClassificationListUpTo1.Cover.cover n
      have := fin i
      refine ⟨i, ?_, ⟨e⟩⟩
      by_contra hi
      exact not_cr_models i hi (cr_equiv e h)
    · rintro ⟨i, hi, ⟨e⟩⟩
      have := fin i
      exact cr_equiv e.symm (cr_models i hi)
  have b : Length.chiefLen G = Length.len G ↔ ¬ Nonempty (G ≃* A4) := by
    rw [all.2.2.1.2]
    constructor
    · rintro h ⟨e⟩
      exact not_allSimple e h
    · intro h
      obtain ⟨i, ⟨e⟩⟩ := Arche.Lessons.Astra.ClassificationListUpTo1.Cover.cover n
      by_cases hi : i = 21
      · subst hi
        exact absurd ⟨e⟩ h
      · exact meta_allSimple (meta_equiv e (meta_models i hi))
  have two : (∃ k : ℕ, Nat.card G = 2 ^ k) ↔ Nat.card G ∈ [1, 2, 4, 8] := by
    constructor
    · rintro ⟨k, hk⟩
      have : k < 4 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (show 2 ^ k < 2 ^ 4 by omega)
      rw [hk]
      interval_cases k <;> decide
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  have c : 2 ^ Length.len G = Nat.card G ↔ Nat.card G ∈ [1, 2, 4, 8] :=
    all.2.1.2.2.trans two
  refine ⟨a.trans a', b, c, ?_⟩
  rw [a, b, c]
  constructor
  · rintro ⟨h, _, m⟩
    obtain ⟨i, hi, ⟨e⟩⟩ := a'.1 h
    have s : size i ∈ [1, 2, 4, 8] := by
      rw [← card i, ← Nat.card_congr e.toEquiv]
      exact m
    have : ∀ i ∈ SA, size i ∈ [1, 2, 4, 8] → i ∈ ([0, 1, 4, 11] : List (Fin 28)) := by decide
    exact ⟨i, this i hi s, ⟨e⟩⟩
  · rintro ⟨i, hi, ⟨e⟩⟩
    have sub : ∀ i ∈ ([0, 1, 4, 11] : List (Fin 28)), i ∈ SA ∧ size i ∈ [1, 2, 4, 8] := by decide
    have m : Nat.card G ∈ [1, 2, 4, 8] := by
      rw [Nat.card_congr e.toEquiv, card]
      exact (sub i hi).2
    refine ⟨a'.2 ⟨i, (sub i hi).1, ⟨e⟩⟩, fun ⟨f⟩ => ?_, m⟩
    have h12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [Nat.card_congr f.toEquiv, h12] at m
    exact absurd m (by decide)

end Small

/-! ### Schreier, exercise 1: the grid in `ℤ/30` -/

section Z30

def Z (d : ZMod 30) : AddSubgroup (ZMod 30) := AddSubgroup.zmultiples d

theorem mem_Z (d x : ZMod 30) : x ∈ Z d ↔ ∃ k : ZMod 30, k * d = x := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k.val : ℤ), ?_⟩
    simp

theorem Z_sup (a b c : ZMod 30) (h : ∀ x : ZMod 30, (∃ k l : ZMod 30, k * a + l * b = x) ↔
    ∃ m : ZMod 30, m * c = x) : Z a ⊔ Z b = Z c := by
  ext x
  rw [AddSubgroup.mem_sup, mem_Z, ← h]
  simp only [mem_Z]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, z, ⟨l, rfl⟩, rfl⟩
    exact ⟨k, l, rfl⟩
  · rintro ⟨k, l, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩

theorem Z_inf (a b c : ZMod 30) (h : ∀ x : ZMod 30,
    ((∃ k : ZMod 30, k * a = x) ∧ ∃ l : ZMod 30, l * b = x) ↔ ∃ m : ZMod 30, m * c = x) :
    Z a ⊓ Z b = Z c := by
  ext x
  rw [AddSubgroup.mem_inf, mem_Z, mem_Z, mem_Z, h]

theorem Z_card (d : ZMod 30) (n : ℕ) (h : addOrderOf d = n) : Nat.card (Z d) = n := by
  rw [Z, Nat.card_zmultiples, h]

theorem Z_rel (a b : ZMod 30) (m n q : ℕ) (ha : addOrderOf a = m) (hb : addOrderOf b = n)
    (le : ∃ k : ZMod 30, k * a = b) (e : q * n = m) (hn : 0 < n) :
    (Z b).relIndex (Z a) = q := by
  have l : Z b ≤ Z a := by
    rw [Z, AddSubgroup.zmultiples_le, mem_Z]
    exact le
  have c : (Z b).relIndex (Z a) * Nat.card (Z b) = Nat.card (Z a) := by
    rw [← ((Z b).addSubgroupOf (Z a)).card_mul_index,
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe l).toEquiv, mul_comm]
    rfl
  rw [Z_card a m ha, Z_card b n hb, ← e] at c
  exact Nat.eq_of_mul_eq_mul_right hn c

theorem addOrder30 (d : ZMod 30) (n : ℕ) (h : n • d = 0)
    (m : ∀ k < n, 0 < k → k • d ≠ 0) (hn : 0 < n) : addOrderOf d = n :=
  (addOrderOf_eq_iff hn).2 ⟨h, m⟩

theorem cell (a b c m r : ZMod 30)
    (h : ∀ x : ZMod 30,
      ((∃ k : ZMod 30, k * a = x) ∧ ∃ l : ZMod 30, l * b = x) ↔ ∃ n : ZMod 30, n * m = x)
    (k : ∀ x : ZMod 30, (∃ k l : ZMod 30, k * c + l * m = x) ↔ ∃ n : ZMod 30, n * r = x) :
    Z c ⊔ (Z a ⊓ Z b) = Z r := by
  rw [Z_inf a b m h, Z_sup c m r k]

def H30 : Fin 4 → AddSubgroup (ZMod 30) := ![Z 1, Z 2, Z 6, Z 0]
def K30 : Fin 4 → AddSubgroup (ZMod 30) := ![Z 1, Z 5, Z 15, Z 0]

set_option maxHeartbeats 2000000 in
/-- x.grp.series.schreier-refinement.01.solution -/
theorem schreier01 :
    (Z 1 = ⊤ ∧ Z 0 = ⊥) ∧
    (∀ (i : Fin 3) (j : Fin 4), H30 i.succ ⊔ (H30 i.castSucc ⊓ K30 j) =
      ![![Z 1, Z 1, Z 1, Z 2], ![Z 2, Z 2, Z 6, Z 6], ![Z 6, Z 0, Z 0, Z 0]] i j) ∧
    (∀ (j : Fin 3) (i : Fin 4), K30 j.succ ⊔ (K30 j.castSucc ⊓ H30 i) =
      ![![Z 1, Z 1, Z 1, Z 5], ![Z 5, Z 5, Z 15, Z 15], ![Z 15, Z 0, Z 0, Z 0]] j i) ∧
    ((Z 1).relIndex (Z 1) = 1 ∧ (Z 2).relIndex (Z 1) = 2 ∧ (Z 2).relIndex (Z 2) = 1 ∧
      (Z 6).relIndex (Z 2) = 3 ∧ (Z 6).relIndex (Z 6) = 1 ∧ (Z 0).relIndex (Z 6) = 5 ∧
      (Z 0).relIndex (Z 0) = 1 ∧ (Z 5).relIndex (Z 1) = 5 ∧ (Z 5).relIndex (Z 5) = 1 ∧
      (Z 15).relIndex (Z 5) = 3 ∧ (Z 15).relIndex (Z 15) = 1 ∧ (Z 0).relIndex (Z 15) = 2) ∧
    (∀ (a b : ZMod 30), IsAddCyclic (Z a ⧸ (Z b).addSubgroupOf (Z a))) ∧
    (Nonempty ((Z 1 ⧸ (Z 2).addSubgroupOf (Z 1)) ≃+ (Z 15 ⧸ (Z 0).addSubgroupOf (Z 15))) ∧
      Nonempty ((Z 2 ⧸ (Z 6).addSubgroupOf (Z 2)) ≃+ (Z 5 ⧸ (Z 15).addSubgroupOf (Z 5))) ∧
      Nonempty ((Z 6 ⧸ (Z 0).addSubgroupOf (Z 6)) ≃+ (Z 1 ⧸ (Z 5).addSubgroupOf (Z 1)))) := by
  have o1 : addOrderOf (1 : ZMod 30) = 30 := addOrder30 _ _ (by decide) (by decide) (by norm_num)
  have o2 : addOrderOf (2 : ZMod 30) = 15 := addOrder30 _ _ (by decide) (by decide) (by norm_num)
  have o6 : addOrderOf (6 : ZMod 30) = 5 := addOrder30 _ _ (by decide) (by decide) (by norm_num)
  have o5 : addOrderOf (5 : ZMod 30) = 6 := addOrder30 _ _ (by decide) (by decide) (by norm_num)
  have o15 : addOrderOf (15 : ZMod 30) = 2 := addOrder30 _ _ (by decide) (by decide) (by norm_num)
  have o0 : addOrderOf (0 : ZMod 30) = 1 := addOrderOf_zero
  have r1 : (Z 1).relIndex (Z 1) = 1 := AddSubgroup.relIndex_self _
  have r2 : (Z 2).relIndex (Z 1) = 2 :=
    Z_rel 1 2 30 15 2 o1 o2 (by decide) (by norm_num) (by norm_num)
  have r3 : (Z 6).relIndex (Z 2) = 3 :=
    Z_rel 2 6 15 5 3 o2 o6 (by decide) (by norm_num) (by norm_num)
  have r4 : (Z 0).relIndex (Z 6) = 5 :=
    Z_rel 6 0 5 1 5 o6 o0 (by decide) (by norm_num) (by norm_num)
  have r5 : (Z 5).relIndex (Z 1) = 5 :=
    Z_rel 1 5 30 6 5 o1 o5 (by decide) (by norm_num) (by norm_num)
  have r6 : (Z 15).relIndex (Z 5) = 3 :=
    Z_rel 5 15 6 2 3 o5 o15 (by decide) (by norm_num) (by norm_num)
  have r7 : (Z 0).relIndex (Z 15) = 2 :=
    Z_rel 15 0 2 1 2 o15 o0 (by decide) (by norm_num) (by norm_num)
  have iso : ∀ (a b c d : ZMod 30) (p : ℕ), p.Prime → (Z b).relIndex (Z a) = p →
      (Z d).relIndex (Z c) = p →
      Nonempty ((Z a ⧸ (Z b).addSubgroupOf (Z a)) ≃+ (Z c ⧸ (Z d).addSubgroupOf (Z c))) := by
    intro a b c d p hp h k
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨addEquivOfPrimeCardEq (p := p) h k⟩
  refine ⟨⟨?_, AddSubgroup.zmultiples_zero_eq_bot⟩, ?_, ?_,
    ⟨r1, r2, AddSubgroup.relIndex_self _, r3, AddSubgroup.relIndex_self _, r4,
      AddSubgroup.relIndex_self _, r5, AddSubgroup.relIndex_self _, r6,
      AddSubgroup.relIndex_self _, r7⟩, ?_,
    iso 1 2 15 0 2 Nat.prime_two r2 r7, iso 2 6 5 15 3 Nat.prime_three r3 r6,
    iso 6 0 1 5 5 (by norm_num) r4 r5⟩
  · refine top_unique fun x _ => (mem_Z 1 x).2 ⟨x, mul_one x⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact cell 1 1 2 1 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 5 2 5 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 15 2 15 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 0 2 0 2 (by decide +kernel) (by decide +kernel)
    · exact cell 2 1 6 2 2 (by decide +kernel) (by decide +kernel)
    · exact cell 2 5 6 10 2 (by decide +kernel) (by decide +kernel)
    · exact cell 2 15 6 0 6 (by decide +kernel) (by decide +kernel)
    · exact cell 2 0 6 0 6 (by decide +kernel) (by decide +kernel)
    · exact cell 6 1 0 6 6 (by decide +kernel) (by decide +kernel)
    · exact cell 6 5 0 0 0 (by decide +kernel) (by decide +kernel)
    · exact cell 6 15 0 0 0 (by decide +kernel) (by decide +kernel)
    · exact cell 6 0 0 0 0 (by decide +kernel) (by decide +kernel)
  · intro j i
    fin_cases j <;> fin_cases i
    · exact cell 1 1 5 1 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 2 5 2 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 6 5 6 1 (by decide +kernel) (by decide +kernel)
    · exact cell 1 0 5 0 5 (by decide +kernel) (by decide +kernel)
    · exact cell 5 1 15 5 5 (by decide +kernel) (by decide +kernel)
    · exact cell 5 2 15 10 5 (by decide +kernel) (by decide +kernel)
    · exact cell 5 6 15 0 15 (by decide +kernel) (by decide +kernel)
    · exact cell 5 0 15 0 15 (by decide +kernel) (by decide +kernel)
    · exact cell 15 1 0 15 15 (by decide +kernel) (by decide +kernel)
    · exact cell 15 2 0 0 0 (by decide +kernel) (by decide +kernel)
    · exact cell 15 6 0 0 0 (by decide +kernel) (by decide +kernel)
    · exact cell 15 0 0 0 0 (by decide +kernel) (by decide +kernel)
  · intro a b
    have : IsAddCyclic (Z a) := inferInstanceAs (IsAddCyclic (AddSubgroup.zmultiples a))
    exact isAddCyclic_of_surjective _ (QuotientAddGroup.mk'_surjective _)

end Z30

/-! ### Schreier, exercise 2: the grid in `S4` -/

def pa : S4 := Equiv.swap 0 1 * Equiv.swap 2 3
def pb : S4 := Equiv.swap 0 2 * Equiv.swap 1 3
def A' : Subgroup S4 := alternatingGroup (Fin 4)
def V' : Subgroup S4 := V.map (alternatingGroup (Fin 4)).subtype
def Pa : Subgroup S4 := zpowers pa
def Pb : Subgroup S4 := zpowers pb

theorem mem_V' (x : S4) : x ∈ V' ↔ Equiv.Perm.sign x = 1 ∧ x * x = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Equiv.Perm.mem_alternatingGroup.1 y.2, congrArg Subtype.val hy⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨x, Equiv.Perm.mem_alternatingGroup.2 h⟩, Subtype.ext k, rfl⟩

instance : V'.Normal := ⟨fun x hx g => by
  rw [mem_V'] at hx ⊢
  refine ⟨by simp [hx.1], ?_⟩
  have e : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
  rw [e, hx.2]
  group⟩

instance : A'.Normal := inferInstanceAs (alternatingGroup (Fin 4)).Normal

theorem V4_facts : V' ≤ A' ∧ Pa ≤ V' ∧ Pb ≤ V' ∧ Pa ⊓ Pb = ⊥ ∧ Pa ⊔ Pb = V' := by
  have va : pa ∈ V' := (mem_V' _).2 (by decide)
  have vb : pb ∈ V' := (mem_V' _).2 (by decide)
  have ha : pa * pa = 1 := by decide
  have hb : pb * pb = 1 := by decide
  refine ⟨map_subtype_le _, zpowers_le.2 va, zpowers_le.2 vb, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨h, k⟩
    replace h : x ∈ zpowers pa := h
    replace k : x ∈ zpowers pb := k
    rw [mem_zp ha] at h
    rw [mem_zp hb] at k
    rw [mem_bot]
    rcases h with h | h
    · exact h
    rcases k with k | k
    · exact k
    exact absurd (h.symm.trans k) (by decide)
  · refine le_antisymm (sup_le (zpowers_le.2 va) (zpowers_le.2 vb)) fun x hx => ?_
    have all : ∀ x : S4, Equiv.Perm.sign x = 1 → x * x = 1 →
        x = 1 ∨ x = pa ∨ x = pb ∨ x = pa * pb := by decide
    have ma : pa ∈ Pa ⊔ Pb := Subgroup.mem_sup_left (mem_zpowers _)
    have mb : pb ∈ Pa ⊔ Pb := Subgroup.mem_sup_right (mem_zpowers _)
    obtain ⟨h1, h2⟩ := (mem_V' x).1 hx
    rcases all x h1 h2 with rfl | rfl | rfl | rfl
    exacts [one_mem _, ma, mb, mul_mem ma mb]

def H2 : Fin 5 → Subgroup S4 := ![⊤, A', V', Pa, ⊥]
def K2 : Fin 4 → Subgroup S4 := ![⊤, V', Pb, ⊥]

theorem card_S4_terms : Nat.card A' = 12 ∧ Nat.card V' = 4 ∧ Nat.card Pa = 2 ∧
    Nat.card Pb = 2 ∧ Nat.card S4 = 24 := by
  have o : ∀ x : S4, x * x = 1 → x ≠ 1 → Nat.card (zpowers x) = 2 := fun x h h' => by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two]; exact h) h'
  refine ⟨?_, ?_, o pa (by decide) (by decide), o pb (by decide) (by decide), ?_⟩
  · change Nat.card A4 = 12
    rw [Nat.card_eq_fintype_card]
    rfl
  · rw [V', card_map_of_injective (subtype_injective _), V_card]
  · rw [Nat.card_eq_fintype_card]
    rfl

theorem rel_of {G : Type u} [Group G] [Finite G] {H K : Subgroup G} (l : H ≤ K) (m n q : ℕ)
    (hk : Nat.card K = m) (hh : Nat.card H = n) (e : q * n = m) : H.relIndex K = q := by
  have c := relc l
  rw [hk, hh, ← e] at c
  have : 0 < n := hh ▸ Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right this c

/-- The factors of two terms with the same prime index are isomorphic. -/
theorem factor_iso_prime {G H : Type u} [Group G] [Group H] {A B : Subgroup G} {C D : Subgroup H}
    (p : ℕ) (hp : p.Prime) (h1 : B.relIndex A = p) (h2 : D.relIndex C = p)
    [(B.subgroupOf A).Normal] [(D.subgroupOf C).Normal] : FactorIso A B C D := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨‹_›, ‹_›, ⟨mulEquivOfPrimeCardEq (p := p) h1 h2⟩⟩

theorem normal_of_two {G : Type u} [Group G] {H K : Subgroup G} (l : H ≤ K)
    (h : H.relIndex K = 2) : (H.subgroupOf K).Normal := by
  have _ := l
  exact normal_of_index_eq_two h

/-- x.grp.series.schreier-refinement.02.solution -/
theorem schreier02 :
    (A'.Normal ∧ V'.Normal ∧ (Pa.subgroupOf V').Normal ∧ (Pb.subgroupOf V').Normal) ∧
    (∀ (i : Fin 4) (j : Fin 4), H2 i.succ ⊔ (H2 i.castSucc ⊓ K2 j) =
      ![![⊤, A', A', A'], ![A', V', V', V'], ![V', V', V', Pa], ![Pa, Pa, ⊥, ⊥]] i j) ∧
    (∀ (j : Fin 3) (i : Fin 5), K2 j.succ ⊔ (K2 j.castSucc ⊓ H2 i) =
      ![![⊤, A', V', V', V'], ![V', V', V', V', Pb], ![Pb, Pb, Pb, ⊥, ⊥]] j i) ∧
    (A'.relIndex ⊤ = 2 ∧ V'.relIndex A' = 3 ∧ Pa.relIndex V' = 2 ∧ (⊥ : Subgroup S4).relIndex Pa = 2 ∧
      Pb.relIndex V' = 2 ∧ (⊥ : Subgroup S4).relIndex Pb = 2 ∧ V'.relIndex V' = 1 ∧
      A'.relIndex A' = 1) ∧
    (FactorIso (⊤ : Subgroup S4) A' (⊤ : Subgroup S4) A' ∧ FactorIso A' V' A' V' ∧
      FactorIso V' Pa Pb ⊥ ∧ FactorIso Pa ⊥ V' Pb) ∧
    (¬ Pa.Normal ∧ ¬ Pb.Normal) := by
  obtain ⟨va, av, bv, ab, abv⟩ := V4_facts
  obtain ⟨cA, cV, ca, cb, cS⟩ := card_S4_terms
  have r1 : A'.relIndex ⊤ = 2 := rel_of le_top 24 12 2 (card_top.trans cS) cA rfl
  have r2 : V'.relIndex A' = 3 := rel_of va 12 4 3 cA cV rfl
  have r3 : Pa.relIndex V' = 2 := rel_of av 4 2 2 cV ca rfl
  have r4 : (⊥ : Subgroup S4).relIndex Pa = 2 := rel_of bot_le 2 1 2 ca card_bot rfl
  have r5 : Pb.relIndex V' = 2 := rel_of bv 4 2 2 cV cb rfl
  have r6 : (⊥ : Subgroup S4).relIndex Pb = 2 := rel_of bot_le 2 1 2 cb card_bot rfl
  have na : (Pa.subgroupOf V').Normal := normal_of_two av r3
  have nb : (Pb.subgroupOf V').Normal := normal_of_two bv r5
  have ba : Pb ≤ A' := bv.trans va
  have ba' : Pb ⊓ Pa = ⊥ := by rw [inf_comm, ab]
  have ab' : Pb ⊔ Pa = V' := by rw [sup_comm, abv]
  refine ⟨⟨inferInstance, inferInstance, na, nb⟩, ?_, ?_,
    ⟨r1, r2, r3, r4, r5, r6, relIndex_self _, relIndex_self _⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [H2, K2, va, av, bv, ba, ab, abv]
  · intro j i
    fin_cases j <;> fin_cases i <;>
      simp [H2, K2, va, av, bv, ba, ba', ab']
  · have : (V'.subgroupOf A').Normal := inferInstance
    have : (A'.subgroupOf ⊤).Normal := inferInstance
    exact ⟨factor_iso_prime 2 Nat.prime_two r1 r1, factor_iso_prime 3 Nat.prime_three r2 r2,
      factor_iso_prime 2 Nat.prime_two r3 r6, factor_iso_prime 2 Nat.prime_two r4 r5⟩
  · have key : ∀ x : S4, x ≠ 1 → (∃ g : S4, g * x * g⁻¹ ≠ 1 ∧ g * x * g⁻¹ ≠ x) → x * x = 1 →
        ¬ (zpowers x).Normal := by
      rintro x _ ⟨g, h1, h2⟩ hx n
      have m := n.conj_mem x (mem_zpowers _) g
      rw [mem_zp hx] at m
      exact m.elim h1 h2
    exact ⟨key pa (by decide) (by decide) (by decide), key pb (by decide) (by decide) (by decide)⟩

/-! ### Schreier, exercise 3: one cell of a grid in `D4` -/

/-- The subgroup with the listed elements. -/
def ofList (l : List D4) (h1 : (1 : D4) ∈ l) (hm : ∀ a ∈ l, ∀ b ∈ l, a * b ∈ l)
    (hi : ∀ a ∈ l, a⁻¹ ∈ l) : Subgroup D4 where
  carrier := {x | x ∈ l}
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

open DihedralGroup in
def H1 : Subgroup D4 := ofList [r 0, r 2, sr 0, sr 2] (by decide) (by decide) (by decide)
open DihedralGroup in
def H12 : Subgroup D4 := ofList [r 0, sr 0] (by decide) (by decide) (by decide)
open DihedralGroup in
def K1 : Subgroup D4 := ofList [r 0, r 2, sr 3, sr 1] (by decide) (by decide) (by decide)
open DihedralGroup in
def K12 : Subgroup D4 := ofList [r 0, sr 3] (by decide) (by decide) (by decide)
open DihedralGroup in
def X1 : Subgroup D4 := ofList [r 0, r 2] (by decide) (by decide) (by decide)

open DihedralGroup in
instance : DecidablePred (· ∈ H1) := fun x =>
  inferInstanceAs (Decidable (x ∈ [r 0, r 2, sr 0, sr 2]))
open DihedralGroup in
instance : DecidablePred (· ∈ H12) := fun x => inferInstanceAs (Decidable (x ∈ [r 0, sr 0]))
open DihedralGroup in
instance : DecidablePred (· ∈ K1) := fun x =>
  inferInstanceAs (Decidable (x ∈ [r 0, r 2, sr 3, sr 1]))
open DihedralGroup in
instance : DecidablePred (· ∈ K12) := fun x => inferInstanceAs (Decidable (x ∈ [r 0, sr 3]))
open DihedralGroup in
instance : DecidablePred (· ∈ X1) := fun x => inferInstanceAs (Decidable (x ∈ [r 0, r 2]))

theorem facts3 :
    H12 ≤ H1 ∧ K12 ≤ K1 ∧ X1 ≤ H1 ∧ X1 ≤ K1 ∧ H1 ⊓ K1 = X1 ∧ H1 ⊓ K12 = ⊥ ∧
      H12 ⊓ K1 = ⊥ ∧ H12 ⊔ X1 = H1 ∧ K12 ⊔ X1 = K1 ∧ H12 ⊓ X1 = ⊥ ∧ K12 ⊓ X1 = ⊥ := by
  have le : ∀ (A B : Subgroup D4), (∀ x, x ∈ A → x ∈ B) → A ≤ B := fun A B h => h
  have bot : ∀ (A B : Subgroup D4), (∀ x, x ∈ A → x ∈ B → x = 1) → A ⊓ B = ⊥ := fun A B h =>
    eq_bot_iff.2 fun x hx => mem_bot.2 (h x hx.1 hx.2)
  have l1 : H12 ≤ H1 := le _ _ (by decide)
  have l2 : K12 ≤ K1 := le _ _ (by decide)
  have l3 : X1 ≤ H1 := le _ _ (by decide)
  have l4 : X1 ≤ K1 := le _ _ (by decide)
  have sup : ∀ (A B C : Subgroup D4), A ≤ C → B ≤ C →
      (∀ x, x ∈ C → ∃ a, a ∈ A ∧ ∃ b, b ∈ B ∧ a * b = x) → A ⊔ B = C := by
    intro A B C a b h
    refine le_antisymm (sup_le a b) fun x hx => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := h x hx
    exact mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right hz)
  refine ⟨l1, l2, l3, l4, le_antisymm ?_ (le_inf l3 l4), bot _ _ (by decide), bot _ _ (by decide),
    sup _ _ _ l1 l3 (by decide), sup _ _ _ l2 l4 (by decide), bot _ _ (by decide),
    bot _ _ (by decide)⟩
  have : ∀ x : D4, x ∈ H1 → x ∈ K1 → x ∈ X1 := by decide
  exact fun x hx => this x hx.1 hx.2

/-- If `M ⊴ H`, `X ≤ H`, `H = M X` and `M ∩ X = 1`, then `X` is isomorphic to `H / M`. -/
theorem complement_quotient {G : Type u} [Group G] {M X H : Subgroup G} (hX : X ≤ H)
    (hM : M ≤ H) [(M.subgroupOf H).Normal] (top : M ⊔ X = H) (bot : M ⊓ X = ⊥) :
    ∃ e : X ≃* H ⧸ M.subgroupOf H, ∀ x : X, e x = QuotientGroup.mk (inclusion hX x) := by
  let f : X →* H ⧸ M.subgroupOf H := (QuotientGroup.mk' _).comp (inclusion hX)
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have m : (x : G) ∈ M := (QuotientGroup.eq_one_iff (inclusion hX x)).1 hx
    have : (x : G) ∈ M ⊓ X := ⟨m, x.2⟩
    rw [bot, mem_bot] at this
    exact Subtype.ext this
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf H) q
    have nM : (X.subgroupOf H ⊔ M.subgroupOf H) = ⊤ := by
      rw [← subgroupOf_sup hX hM, sup_comm, top, subgroupOf_self]
    obtain ⟨x, hx, m, hm, e⟩ := mem_sup_of_normal_right.1 (nM ▸ mem_top h)
    refine ⟨⟨x, hx⟩, ?_⟩
    change QuotientGroup.mk' _ (inclusion hX ⟨x, hx⟩) = QuotientGroup.mk' _ h
    have ex : inclusion hX ⟨(x : G), hx⟩ = x := rfl
    rw [ex, ← e, map_mul, show QuotientGroup.mk' (M.subgroupOf H) m = 1 from
      (QuotientGroup.eq_one_iff _).2 hm, mul_one]
  exact ⟨MulEquiv.ofBijective f ⟨inj, sur⟩, fun _ => rfl⟩

open DihedralGroup in
/-- x.grp.series.schreier-refinement.03.solution -/
theorem schreier03 :
    ((H1 : Set D4) = {r 0, r 2, sr 0, sr 2} ∧ (H12 : Set D4) = {r 0, sr 0} ∧
      (K1 : Set D4) = {r 0, r 2, sr 3, sr 1} ∧ (K12 : Set D4) = {r 0, sr 3} ∧
      (X1 : Set D4) = {r 0, r 2}) ∧
    (H12 ⊔ (H1 ⊓ K1) = H1 ∧ H12 ⊔ (H1 ⊓ K12) = H12 ∧ K12 ⊔ (K1 ⊓ H1) = K1 ∧
      K12 ⊔ (K1 ⊓ H12) = K12 ∧ H1 ⊓ K1 = X1 ∧ (H12 ⊓ K1) ⊔ (H1 ⊓ K12) = ⊥) ∧
    ((fun y : D4 => r 2 * y) '' (H12 : Set D4) = {r 2, sr 2} ∧
      (fun y : D4 => r 2 * y) '' (K12 : Set D4) = {r 2, sr 1} ∧
      (H1 : Set D4) = (H12 : Set D4) ∪ {r 2, sr 2} ∧
      (K1 : Set D4) = (K12 : Set D4) ∪ {r 2, sr 1}) ∧
    (H1.Normal ∧ K1.Normal ∧ H1.relIndex ⊤ = 2 ∧ K1.relIndex ⊤ = 2 ∧ H12.relIndex H1 = 2 ∧
      K12.relIndex K1 = 2) ∧
    (H12 ⊔ X1 = H1 ∧ H12 ⊓ X1 = ⊥ ∧ K12 ⊔ X1 = K1 ∧ K12 ⊓ X1 = ⊥) ∧
    (∃ _ : (H12.subgroupOf H1).Normal, ∃ _ : (K12.subgroupOf K1).Normal,
      ∃ φ : H1 ⧸ H12.subgroupOf H1 ≃* K1 ⧸ K12.subgroupOf K1,
        ∀ (x : D4) (h : x ∈ H1) (k : x ∈ K1), x ∈ X1 →
          φ (QuotientGroup.mk ⟨x, h⟩) = QuotientGroup.mk ⟨x, k⟩) ∧
    ((¬ ∃ f : H1 ⧸ H12.subgroupOf H1 → Set D4,
        ∀ x : H1, f (QuotientGroup.mk x) = {y | ∃ k ∈ K12, y = (x : D4) * k}) ∧
      (sr 0 : D4) ∈ H12 ∧ (sr 0 : D4) ∉ K1) ∧
    (¬ H1 ≤ K1 ∧ ¬ K1 ≤ H1) := by
  obtain ⟨l1, l2, l3, l4, i, z1, z2, s1, s2, b1, b2⟩ := facts3
  have set : ∀ (A : Subgroup D4) (s : Set D4), (∀ x, x ∈ A ↔ x ∈ s) → (A : Set D4) = s :=
    fun A s h => Set.ext h
  have i' : K1 ⊓ H1 = X1 := by rw [inf_comm, i]
  have c4 : Nat.card H1 = 4 ∧ Nat.card K1 = 4 ∧ Nat.card H12 = 2 ∧ Nat.card K12 = 2 ∧
      Nat.card D4 = 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Nat.card_eq_fintype_card] <;> decide
  obtain ⟨d1, d2, d3, d4, d5⟩ := c4
  have q1 : H12.relIndex H1 = 2 := rel_of l1 4 2 2 d1 d3 rfl
  have q2 : K12.relIndex K1 = 2 := rel_of l2 4 2 2 d2 d4 rfl
  have q3 : H1.relIndex ⊤ = 2 := rel_of le_top 8 4 2 (card_top.trans d5) d1 rfl
  have q4 : K1.relIndex ⊤ = 2 := rel_of le_top 8 4 2 (card_top.trans d5) d2 rfl
  have n1 : (H12.subgroupOf H1).Normal := normal_of_two l1 q1
  have n2 : (K12.subgroupOf K1).Normal := normal_of_two l2 q2
  have n3 : H1.Normal := normal_of_index_eq_two (relIndex_top_right H1 ▸ q3)
  have n4 : K1.Normal := normal_of_index_eq_two (relIndex_top_right K1 ▸ q4)
  have cos : ∀ (A : Subgroup D4) (l : List D4), (∀ x, x ∈ A ↔ x ∈ l) → ∀ t : Set D4,
      (∀ y, (∃ x ∈ l, r 2 * x = y) ↔ y ∈ t) → (fun y : D4 => r 2 * y) '' (A : Set D4) = t := by
    intro A l h t k
    ext y
    rw [← k]
    simp only [Set.mem_image, SetLike.mem_coe, h]
  have c1 : (fun y : D4 => r 2 * y) '' (H12 : Set D4) = {r 2, sr 2} := by
    refine cos H12 [r 0, sr 0] (fun _ => Iff.rfl) _ fun y => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert y
    decide
  have c2 : (fun y : D4 => r 2 * y) '' (K12 : Set D4) = {r 2, sr 1} := by
    refine cos K12 [r 0, sr 3] (fun _ => Iff.rfl) _ fun y => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert y
    decide
  have u1 : (H1 : Set D4) = (H12 : Set D4) ∪ {r 2, sr 2} := by
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe]
    revert y
    decide
  have u2 : (K1 : Set D4) = (K12 : Set D4) ∪ {r 2, sr 1} := by
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe]
    revert y
    decide
  have no : ¬ H1 ≤ K1 ∧ ¬ K1 ≤ H1 := by
    constructor
    · intro h
      exact absurd (h (show (sr 0 : D4) ∈ H1 by decide)) (by decide)
    · intro h
      exact absurd (h (show (sr 3 : D4) ∈ K1 by decide)) (by decide)
  refine ⟨⟨set _ _ fun x => ?_, set _ _ fun x => ?_, set _ _ fun x => ?_, set _ _ fun x => ?_,
    set _ _ fun x => ?_⟩, ⟨?_, ?_, ?_, ?_, i, ?_⟩, ⟨c1, c2, u1, u2⟩, ⟨n3, n4, q3, q4, q1, q2⟩,
    ⟨s1, b1, s2, b2⟩, ?_, ⟨?_, by decide, by decide⟩, no⟩
  · change x ∈ [r 0, r 2, sr 0, sr 2] ↔ _
    simp
  · change x ∈ [r 0, sr 0] ↔ _
    simp
  · change x ∈ [r 0, r 2, sr 3, sr 1] ↔ _
    simp
  · change x ∈ [r 0, sr 3] ↔ _
    simp
  · change x ∈ [r 0, r 2] ↔ _
    simp
  · rw [i, s1]
  · rw [z1, sup_bot_eq]
  · rw [i', s2]
  · rw [inf_comm, z2, sup_bot_eq]
  · rw [z1, z2, sup_idem]
  · obtain ⟨eH, hH⟩ := complement_quotient l3 l1 s1 b1
    obtain ⟨eK, hK⟩ := complement_quotient l4 l2 s2 b2
    refine ⟨n1, n2, eH.symm.trans eK, fun x h k hx => ?_⟩
    have a : eH.symm (QuotientGroup.mk ⟨x, h⟩) = ⟨x, hx⟩ :=
      eH.symm_apply_eq.2 (hH ⟨x, hx⟩).symm
    change eK (eH.symm _) = _
    rw [a, hK]
    rfl
  · rintro ⟨f, hf⟩
    have h1 : (1 : D4) ∈ H1 := one_mem _
    have hs : (sr 0 : D4) ∈ H1 := by decide
    have same : (QuotientGroup.mk (⟨1, h1⟩ : H1) : H1 ⧸ H12.subgroupOf H1) =
        QuotientGroup.mk ⟨sr 0, hs⟩ := by
      refine QuotientGroup.eq.2 ?_
      change (1 : D4)⁻¹ * sr 0 ∈ H12
      decide
    have e := (hf ⟨1, h1⟩).symm.trans ((congrArg f same).trans (hf ⟨sr 0, hs⟩))
    have m : (1 : D4) ∈ {y | ∃ k ∈ K12, y = ((⟨1, h1⟩ : H1) : D4) * k} :=
      ⟨1, one_mem _, (mul_one _).symm⟩
    rw [e] at m
    obtain ⟨k, hk, q⟩ := m
    have : ∀ k : D4, k ∈ K12 → 1 ≠ sr 0 * k := by decide
    exact this k hk q

/-! ### Schreier, exercise 4: the products and their normality -/

/-- x.grp.series.schreier-refinement.04.solution -/
theorem schreier04 {G : Type u} [Group G] (H H' K K' : Subgroup G) (hH : H' ≤ H) (hK : K' ≤ K)
    [(H'.subgroupOf H).Normal] [(K'.subgroupOf K).Normal] :
    ∃ P Q : Subgroup G, (P : Set G) = (H' : Set G) * ((H ⊓ K' : Subgroup G) : Set G) ∧
      (Q : Set G) = (H' : Set G) * ((H ⊓ K : Subgroup G) : Set G) ∧ P ≤ Q ∧
      (P.subgroupOf Q).Normal := by
  have conjH : ∀ x ∈ H, ∀ h ∈ H', x * h * x⁻¹ ∈ H' := fun x hx h hh =>
    (show (H'.subgroupOf H).Normal from inferInstance).conj_mem ⟨h, hH hh⟩ hh ⟨x, hx⟩
  have conjK : ∀ x ∈ K, ∀ k ∈ K', x * k * x⁻¹ ∈ K' := fun x hx k hk =>
    (show (K'.subgroupOf K).Normal from inferInstance).conj_mem ⟨k, hK hk⟩ hk ⟨x, hx⟩
  have nz : ∀ L : Subgroup G, L ≤ H → L ≤ normalizer (H' : Set G) := by
    intro L l x hx
    refine mem_normalizer_iff.2 fun h => ⟨conjH x (l hx) h, fun m => ?_⟩
    have := conjH x⁻¹ (inv_mem (l hx)) _ m
    have e : x⁻¹ * (x * h * x⁻¹) * x⁻¹⁻¹ = h := by group
    rwa [e] at this
  have prod : ∀ L : Subgroup G, L ≤ H → ((H' ⊔ L : Subgroup G) : Set G) = (H' : Set G) * L :=
    fun L l => coe_mul_of_right_le_normalizer_left H' L (nz L l)
  have PQ : H' ⊔ (H ⊓ K') ≤ H' ⊔ (H ⊓ K) := sup_le_sup_left (inf_le_inf_left _ hK) _
  refine ⟨H' ⊔ (H ⊓ K'), H' ⊔ (H ⊓ K), prod _ inf_le_left, prod _ inf_le_left, PQ, ?_⟩
  have mem : ∀ L : Subgroup G, L ≤ H → ∀ g : G, g ∈ H' ⊔ L ↔ ∃ a ∈ H', ∃ b ∈ L, a * b = g := by
    intro L l g
    rw [← SetLike.mem_coe, prod L l]
    exact Set.mem_mul
  have byX : ∀ x ∈ H ⊓ K, ∀ p ∈ H' ⊔ (H ⊓ K'), x * p * x⁻¹ ∈ H' ⊔ (H ⊓ K') := by
    intro x hx p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem _ inf_le_left p).1 hp
    have e : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
    rw [e]
    have m : x * b * x⁻¹ ∈ H ⊓ K' :=
      ⟨by
        have h1 : x ∈ H := hx.1
        change x * b * x⁻¹ ∈ H
        exact mul_mem (mul_mem h1 hb.1) (inv_mem h1), conjK x hx.2 b hb.2⟩
    exact mul_mem (Subgroup.mem_sup_left (conjH x hx.1 a ha)) (Subgroup.mem_sup_right m)
  have byH : ∀ h ∈ H', ∀ p ∈ H' ⊔ (H ⊓ K'), h * p * h⁻¹ ∈ H' ⊔ (H ⊓ K') := by
    intro h hh p hp
    exact mul_mem (mul_mem (Subgroup.mem_sup_left hh) hp) (inv_mem (Subgroup.mem_sup_left hh))
  refine ⟨fun p hp q => ?_⟩
  obtain ⟨h, hh, x, hx, e⟩ := (mem _ inf_le_left _).1 q.2
  change (q : G) * (p : G) * (q : G)⁻¹ ∈ H' ⊔ (H ⊓ K')
  have e' : (q : G) * (p : G) * (q : G)⁻¹ = h * (x * (p : G) * x⁻¹) * h⁻¹ := by
    rw [← e]
    group
  rw [e']
  exact byH h hh _ (byX x hx _ hp)

/-! ### Schreier, exercise 5: the series through `MN` and `M ∩ N` -/

section Five

variable {G : Type u} [Group G]

def three (M : Subgroup G) : Series G where
  length := 2
  term := ![⊤, M, ⊥]
  first := rfl
  last := rfl
  step i := by
    fin_cases i
    exacts [le_top, bot_le]

def five (A B C : Subgroup G) (ab : B ≤ A) (bc : C ≤ B) : Series G where
  length := 4
  term := ![⊤, A, B, C, ⊥]
  first := rfl
  last := rfl
  step i := by
    fin_cases i
    exacts [le_top, ab, bc, bot_le]

theorem five_refines (A B C M : Subgroup G) (ab : B ≤ A) (bc : C ≤ B) (h : M = B) :
    (five A B C ab bc).Refines (three M) := by
  refine ⟨![(0 : Fin 5), 2, 4], ?_, rfl, rfl, fun i => ?_⟩
  · change StrictMono (![0, 2, 4] : Fin 3 → Fin 5)
    decide
  · change Fin 3 at i
    fin_cases i
    exacts [rfl, h, rfl]

/-- x.grp.series.schreier-refinement.05.solution -/
theorem schreier05 (M N : Subgroup G) [M.Normal] [N.Normal] :
    ((M ⊔ N).Normal ∧ (M ⊓ N).Normal) ∧
    (let S := five (M ⊔ N) M (M ⊓ N) le_sup_left inf_le_left
      let T := five (M ⊔ N) N (M ⊓ N) le_sup_right inf_le_right
      S.IsNormal ∧ T.IsNormal ∧ S.IsSubnormal ∧ T.IsSubnormal ∧ S.Refines (three M) ∧
        T.Refines (three N) ∧ ∃ σ : Fin S.length ≃ Fin T.length,
        σ = (Equiv.swap (1 : Fin 4) 2 : Fin 4 ≃ Fin 4) ∧ ∀ i,
          FactorIso (S.term i.castSucc) (S.term i.succ) (T.term (σ i).castSucc)
            (T.term (σ i).succ)) ∧
    (FactorIso (⊤ : Subgroup G) (M ⊔ N) (⊤ : Subgroup G) (M ⊔ N) ∧
      FactorIso (M ⊔ N) M N (M ⊓ N) ∧ FactorIso M (M ⊓ N) (M ⊔ N) N ∧
      FactorIso (M ⊓ N) ⊥ (M ⊓ N) ⊥) ∧
    ((∀ (i : Fin 2) (j : Fin 3),
        (![⊤, M, ⊥] : Fin 3 → Subgroup G) i.succ ⊔
          ((![⊤, M, ⊥] : Fin 3 → Subgroup G) i.castSucc ⊓ ![⊤, N, ⊥] j) =
        ![![⊤, M ⊔ N, M], ![M, M ⊓ N, ⊥]] i j) ∧
      (∀ (j : Fin 2) (i : Fin 3),
        (![⊤, N, ⊥] : Fin 3 → Subgroup G) j.succ ⊔
          ((![⊤, N, ⊥] : Fin 3 → Subgroup G) j.castSucc ⊓ ![⊤, M, ⊥] i) =
        ![![⊤, M ⊔ N, N], ![N, M ⊓ N, ⊥]] j i)) ∧
    (∀ H : Subgroup G,
      N ⊔ (⊤ ⊓ H) = N ⊔ H ∧ N ⊔ (⊤ ⊓ ⊥) = N ∧ ⊥ ⊔ (⊤ ⊓ H) = H ∧ ⊥ ⊔ (N ⊓ H) = N ⊓ H ∧
      FactorIso (N ⊔ H) N H (N ⊓ H)) := by
  have second : ∀ (H K : Subgroup G) [K.Normal], FactorIso (H ⊔ K) K H (H ⊓ K) := by
    intro H K _
    have n : ((H ⊓ K).subgroupOf H).Normal := by
      rw [inf_subgroupOf_left]
      infer_instance
    refine ⟨inferInstance, n, ⟨?_⟩⟩
    exact (QuotientGroup.quotientInfEquivProdNormalQuotient H K).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (inf_subgroupOf_left K H).symm)
  have same : ∀ (A B : Subgroup G) [A.Normal] [B.Normal], FactorIso A B A B := fun A B _ _ =>
    ⟨inferInstance, inferInstance, ⟨MulEquiv.refl _⟩⟩
  have mid1 : FactorIso (M ⊔ N) M N (M ⊓ N) := by
    have := second N M
    rwa [sup_comm, inf_comm] at this
  have mid2 : FactorIso M (M ⊓ N) (M ⊔ N) N := factorIso_symm (second M N)
  have ends1 := same ⊤ (M ⊔ N)
  have ends2 := same (M ⊓ N) ⊥
  refine ⟨⟨inferInstance, inferInstance⟩, ?_, ⟨ends1, mid1, mid2, ends2⟩, ?_, fun H => ?_⟩
  · have n1 : (five (M ⊔ N) M (M ⊓ N) le_sup_left inf_le_left).IsNormal := by
      intro i
      change Fin 5 at i
      fin_cases i
      exacts [(inferInstance : (⊤ : Subgroup G).Normal), (inferInstance : (M ⊔ N).Normal),
        ‹M.Normal›, (inferInstance : (M ⊓ N).Normal), (inferInstance : (⊥ : Subgroup G).Normal)]
    have n2 : (five (M ⊔ N) N (M ⊓ N) le_sup_right inf_le_right).IsNormal := by
      intro i
      change Fin 5 at i
      fin_cases i
      exacts [(inferInstance : (⊤ : Subgroup G).Normal), (inferInstance : (M ⊔ N).Normal),
        ‹N.Normal›, (inferInstance : (M ⊓ N).Normal), (inferInstance : (⊥ : Subgroup G).Normal)]
    refine ⟨n1, n2, isSubnormal_of_isNormal n1, isSubnormal_of_isNormal n2,
      five_refines _ _ _ _ _ _ rfl, five_refines _ _ _ _ _ _ rfl,
      (Equiv.swap (1 : Fin 4) 2 : Fin 4 ≃ Fin 4), rfl, fun i => ?_⟩
    change Fin 4 at i
    fin_cases i
    exacts [ends1, mid1, mid2, ends2]
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro j i
      fin_cases j <;> fin_cases i <;> simp [inf_comm]
      exact sup_comm _ _
  · have := second H N
    rw [sup_comm, inf_comm] at this
    exact ⟨by rw [top_inf_eq], by simp, by simp, by simp, this⟩

end Five

/-! ### Schreier, exercise 6: lengths of composition series -/

theorem same_length {G : Type u} [Group G] (C C' : Series G) (h : C.IsComposition)
    (h' : C'.IsComposition) : C.length = C'.length := by
  have le : ∀ A B : Series G, A.IsComposition → B.IsComposition → B.length ≤ A.length :=
    fun A B a b => ((RefineToComposition.refine_against_composition_series G A a).1 B
      (isSubnormal_of_factorsHave b) (UnrefinableSeries.strict_of_isComposition b)).1
  exact le_antisymm (le C' C h' h) (le C C' h h')

/-- x.grp.series.schreier-refinement.06.solution -/
theorem schreier06 (G : Type u) [Group G] (C : Series G) (hC : C.IsComposition) :
    (∀ C' C'' : Series G, C'.IsComposition → C''.IsComposition → C'.length = C''.length) ∧
    ∀ S : Subgroup G, S.IsSubnormal → S ≠ ⊤ → (∃ T : Series S, T.IsComposition) ∧
      ∀ (T : Series S) (D : Series G), T.IsComposition → D.IsComposition → T.length < D.length := by
  refine ⟨same_length, fun S hS ne => ?_⟩
  have h1 := (RefineToComposition.refine_against_composition_series G C hC).1
  obtain ⟨E, hE, p, hp, e⟩ := RefineToComposition.exists_through h1 hS
  subst e
  have p0 : p ≠ 0 := fun h => ne (by rw [h, tm_zero])
  have B := RefineToComposition.below_isComposition hE p
  refine ⟨⟨_, B⟩, fun T D hT hD => ?_⟩
  have a := same_length T _ hT B
  have b : (RefineToComposition.below E p).length = E.length - p := rfl
  have c := same_length D E hD hE
  omega

end Arche.Lessons.Sol.L7.B11
