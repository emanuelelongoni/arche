import Mathlib
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Homomorphisms.SecondIsomorphism

namespace Arche.Lessons.Products.InternalDirectProduct

section Binary

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open Arche.Lessons.Products.DirectProduct


variable {G : Type*} [Group G]

def FactorsCommute (H K : Subgroup G) : Prop :=
  ∀ h ∈ H, ∀ k ∈ K, Commute h k

-- commuting-subgroups-product.proof-check-closure
def subgroupOfCommutingProduct (H K : Subgroup G) (commute : FactorsCommute H K) : Subgroup G where
  carrier := (H : Set G) * (K : Set G)
  one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
    refine ⟨h * h', H.mul_mem hh hh', k * k', K.mul_mem hk hk', ?_⟩
    calc
      (h * h') * (k * k') = h * (h' * k) * k' := by simp only [mul_assoc]
      _ = h * (k * h') * k' := by rw [(commute _ hh' _ hk).eq]
      _ = (h * k) * (h' * k') := by simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨h, hh, k, hk, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
    change h⁻¹ * k⁻¹ = (h * k)⁻¹
    rw [(commute _ (H.inv_mem hh) _ (K.inv_mem hk)).eq, mul_inv_rev]

theorem commutingProductIsJoin (H K : Subgroup G) (commute : FactorsCommute H K) :
    subgroupOfCommutingProduct H K commute = H ⊔ K := by
  apply le_antisymm
  · rintro _ ⟨h, hh, k, hk, rfl⟩
    exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
  · apply sup_le
    · exact fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩
    · exact fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩

private def multiplyFactors (H K : Subgroup G) (x : H × K) : G := (x.1 : G) * (x.2 : G)

-- unique-representation-iff-trivial-intersection.proof-move-to-one-side
theorem uniqueRepresentationIffTrivialMeet (H K : Subgroup G) :
    Function.Injective (multiplyFactors H K) ↔ H ⊓ K = ⊥ := by
  constructor
  · intro injective
    apply eq_bot_iff.mpr
    intro x hx
    have eq : multiplyFactors H K (⟨x, hx.1⟩, 1) = multiplyFactors H K (1, ⟨x, hx.2⟩) :=
      (mul_one x).trans (one_mul x).symm
    exact mem_bot.mpr (congrArg (fun p : H × K => (p.1 : G)) (injective eq))
  · intro meet
    rintro ⟨h, k⟩ ⟨h', k'⟩ eq
    change (h : G) * (k : G) = (h' : G) * (k' : G) at eq
    have rearrange : (h' : G)⁻¹ * h = (k' : G) * (k : G)⁻¹ := by
      calc
        (h' : G)⁻¹ * h = (h' : G)⁻¹ * ((h : G) * k) * (k : G)⁻¹ := by group
        _ = (k' : G) * (k : G)⁻¹ := by rw [eq]; group
    have inMeet : (h' : G)⁻¹ * h ∈ H ⊓ K := by
      refine ⟨H.mul_mem (H.inv_mem h'.property) h.property, ?_⟩
      rw [rearrange]
      exact K.mul_mem k'.property (K.inv_mem k.property)
    have one : (h' : G)⁻¹ * h = 1 := by rw [meet] at inMeet; exact mem_bot.mp inMeet
    have other : (k' : G) * (k : G)⁻¹ = 1 := rearrange.symm.trans one
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp one).symm)
      (Subtype.ext (mul_inv_eq_one.mp other).symm)

-- normal-trivial-intersection-commute.proof-commutator-in-both
theorem normalFactorsCommuteByCommutator (H K : Subgroup G) [hN : H.Normal] [kN : K.Normal]
    (meet : H ⊓ K = ⊥) : FactorsCommute H K := by
  intro h hh k hk
  let c := h * k * h⁻¹ * k⁻¹
  have hc : c ∈ H := by
    change h * k * h⁻¹ * k⁻¹ ∈ H
    rw [show h * k * h⁻¹ * k⁻¹ = h * (k * h⁻¹ * k⁻¹) by group]
    exact H.mul_mem hh (hN.conj_mem _ (H.inv_mem hh) k)
  have kc : c ∈ K :=
    K.mul_mem (kN.conj_mem k hk h) (K.inv_mem hk)
  have one : c = 1 := by
    have mem : c ∈ H ⊓ K := ⟨hc, kc⟩
    rw [meet] at mem
    exact mem_bot.mp mem
  change h * k = k * h
  have equality := congrArg (fun x => x * (k * h)) one
  simpa only [c, one_mul] using (show h * k = c * (k * h) by dsimp [c]; group).trans equality

-- internal-direct-product.proof-multiplication-map
def multiplyFactorsHom (H K : Subgroup G) (commute : FactorsCommute H K) : H × K →* G where
  toFun := multiplyFactors H K
  map_one' := one_mul 1
  map_mul' x y := by
    change (x.1 : G) * (y.1 : G) * ((x.2 : G) * (y.2 : G)) =
      (x.1 : G) * (x.2 : G) * ((y.1 : G) * (y.2 : G))
    rw [mul_assoc, ← mul_assoc (y.1 : G) (x.2 : G), (commute _ y.1.property _ x.2.property).eq]
    simp only [mul_assoc]

theorem multiplyFactorsKernelDescription (H K : Subgroup G) (commute : FactorsCommute H K)
    (x : H × K) :
    x ∈ (multiplyFactorsHom H K commute).ker ↔
      ∃ (g : ↥(H ⊓ K : Subgroup G)), (x.1 : G) = g ∧ (x.2 : G) = (g : G)⁻¹ := by
  change (x.1 : G) * (x.2 : G) = 1 ↔ _
  constructor
  · intro h
    have inv := mul_eq_one_iff_eq_inv.mp h
    exact ⟨⟨x.1, x.1.property, inv ▸ K.inv_mem x.2.property⟩, rfl,
      by rw [inv, inv_inv]⟩
  · rintro ⟨a, e₁, e₂⟩
    rw [e₁, e₂, mul_inv_cancel]

theorem multiplyFactorsOntoIffProduct (H K : Subgroup G) :
    Function.Surjective (multiplyFactors H K) ↔ (H : Set G) * (K : Set G) = Set.univ := by
  constructor
  · intro onto
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨h, k⟩, eq⟩ := onto g
    exact ⟨h, h.property, k, k.property, eq⟩
  · intro full g
    have member : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ g
    obtain ⟨h, hh, k, hk, rfl⟩ := member
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

noncomputable def internalIsoByMultiplication (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) : H × K ≃* G :=
  MulEquiv.ofBijective (multiplyFactorsHom H K (normalFactorsCommuteByCommutator H K meet))
    ⟨(uniqueRepresentationIffTrivialMeet H K).mpr meet, (multiplyFactorsOntoIffProduct H K).mpr full⟩

theorem internalIsoByMultiplication_apply (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) (h : H) (k : K) :
    internalIsoByMultiplication H K meet full (h, k) = (h : G) * (k : G) := rfl

theorem imageFactorsOfProductIso {A B : Type*} [Group A] [Group B] (e : A × B ≃* G) :
    let H := (firstFactor A B).map e.toMonoidHom
    let K := (secondFactor A B).map e.toMonoidHom
    H.Normal ∧ K.Normal ∧ (H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥ ∧
      Nonempty (A ≃* H) ∧ Nonempty (B ≃* K) := by
  let H := (firstFactor A B).map e.toMonoidHom
  let K := (secondFactor A B).map e.toMonoidHom
  have normalImage (S : Subgroup (A × B)) [s : S.Normal] : (S.map e.toMonoidHom).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    obtain ⟨y, rfl⟩ := e.surjective g
    exact ⟨y * x * y⁻¹, s.conj_mem _ hx y, by simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom]⟩
  refine ⟨normalImage _, normalImage _, ?_, ?_,
    ⟨firstFactorIso.trans (e.subgroupMap _)⟩, ⟨secondFactorIso.trans (e.subgroupMap _)⟩⟩
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective g
    have inA : (a, (1 : B)) ∈ firstFactor A B := ⟨mem_top _, mem_bot.mpr rfl⟩
    have inB : ((1 : A), b) ∈ secondFactor A B := ⟨mem_bot.mpr rfl, mem_top _⟩
    refine ⟨e (a, 1), ⟨(a, 1), inA, rfl⟩, e (1, b), ⟨(1, b), inB, rfl⟩, ?_⟩
    change e (a, 1) * e (1, b) = e (a, b)
    rw [← map_mul]
    exact congrArg e (Prod.ext (mul_one a) (one_mul b))
  · apply eq_bot_iff.mpr
    rintro x ⟨⟨a, ha, eax⟩, ⟨b, hb, ebx⟩⟩
    have same : a = b := e.injective (eax.trans ebx.symm)
    have both : a ∈ firstFactor A B ⊓ secondFactor A B := ⟨ha, same ▸ hb⟩
    rw [factorsMeetOnlyInIdentity (G := A) (H := B)] at both
    rw [← eax, mem_bot.mp both]
    exact mem_bot.mpr (map_one _)

end Binary

section

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section

variable {G : Type*} [Group G]

def twoQuotientMap (H K : Subgroup G) [H.Normal] [K.Normal] :
    G →* (G ⧸ H) × (G ⧸ K) :=
  (QuotientGroup.mk' H).prod (QuotientGroup.mk' K)

theorem twoQuotientMapKernel (H K : Subgroup G) [H.Normal] [K.Normal] :
    (twoQuotientMap H K).ker = H ⊓ K := by
  ext g
  change ((g : G ⧸ H), (g : G ⧸ K)) = (1, 1) ↔ _
  rw [Prod.ext_iff, mem_inf, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]

-- internal-direct-product.proof-two-quotients: combine the two decompositions as h₂k₁.
theorem twoQuotientMapOntoByMixedRepresentatives (H K : Subgroup G) [hN : H.Normal] [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (twoQuotientMap H K) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
  have xmem : x ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
  have ymem : y ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
  obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := xmem
  obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := ymem
  refine ⟨h₂ * k₁, Prod.ext ?_ ?_⟩
  · change ((h₂ * k₁ : G) : G ⧸ H) = (h₁ * k₁ : G)
    symm
    apply QuotientGroup.eq.mpr
    rw [show (h₁ * k₁)⁻¹ * (h₂ * k₁) = k₁⁻¹ * (h₁⁻¹ * h₂) * k₁ by group]
    simpa only [inv_inv] using hN.conj_mem _ (H.mul_mem (H.inv_mem hh₁) hh₂) k₁⁻¹
  · change ((h₂ * k₁ : G) : G ⧸ K) = (h₂ * k₂ : G)
    symm
    apply QuotientGroup.eq.mpr
    rw [show (h₂ * k₂)⁻¹ * (h₂ * k₁) = k₂⁻¹ * k₁ by group]
    exact K.mul_mem (K.inv_mem hk₂) hk₁

private noncomputable def factorIsQuotientByRestriction (H K : Subgroup G) [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) :
    H ≃* G ⧸ K := by
  let f := restrictedProjection H K
  apply MulEquiv.ofBijective f
  constructor
  · apply f.ker_eq_bot_iff.mp
    rw [restrictedProjectionKernel]
    apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    apply Subtype.ext
    have mem : (x : G) ∈ H ⊓ K := ⟨x.property, hx⟩
    rw [meet] at mem
    exact mem_bot.mp mem
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    have mem : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
    obtain ⟨h, hh, k, hk, rfl⟩ := mem
    refine ⟨⟨h, hh⟩, ?_⟩
    change QuotientGroup.mk' K h = QuotientGroup.mk' K (h * k)
    rw [map_mul, show QuotientGroup.mk' K k = 1 from (QuotientGroup.eq_one_iff k).mpr hk, mul_one]

noncomputable def internalIsoByTwoQuotients (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) :
    G ≃* H × K := by
  have swapped := full
  rw [normalProductPermutesByProjection H K] at swapped
  let α := factorIsQuotientByRestriction K H (by rwa [inf_comm]) swapped
  let β := factorIsQuotientByRestriction H K meet full
  let ψ := MulEquiv.ofBijective (twoQuotientMap H K)
    ⟨(twoQuotientMap H K).ker_eq_bot_iff.mp ((twoQuotientMapKernel H K).trans meet),
      twoQuotientMapOntoByMixedRepresentatives H K full⟩
  exact ψ.trans ((MulEquiv.prodCongr α.symm β.symm).trans MulEquiv.prodComm)

theorem internalIsoByTwoQuotients_recoversCoordinates (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) (h : H) (k : K) :
    internalIsoByTwoQuotients H K meet full ((h : G) * k) = (h, k) := by
  let α := factorIsQuotientByRestriction K H (by rwa [inf_comm]) (by
    rwa [normalProductPermutesByProjection H K] at full)
  let β := factorIsQuotientByRestriction H K meet full
  change (β.symm (QuotientGroup.mk' K ((h : G) * k)), α.symm (QuotientGroup.mk' H ((h : G) * k))) = _
  apply Prod.ext
  · apply β.injective
    change β (β.symm (QuotientGroup.mk' K ((h : G) * k))) = β h
    rw [β.apply_symm_apply, map_mul]
    change QuotientGroup.mk' K h * QuotientGroup.mk' K k = QuotientGroup.mk' K h
    rw [show QuotientGroup.mk' K k = 1 from (QuotientGroup.eq_one_iff k.val).mpr k.property, mul_one]
  · apply α.injective
    change α (α.symm (QuotientGroup.mk' H ((h : G) * k))) = α k
    rw [α.apply_symm_apply, map_mul]
    change QuotientGroup.mk' H h * QuotientGroup.mk' H k = QuotientGroup.mk' H k
    rw [show QuotientGroup.mk' H h = 1 from (QuotientGroup.eq_one_iff h.val).mpr h.property, one_mul]

-- internal-direct-product-equivalents.proof-cycle-of-implications
theorem binaryCommutationByMultiplicationHom (H K : Subgroup G) (f : H × K →* G)
    (formula : ∀ h : H, ∀ k : K, f (h, k) = (h : G) * k) : FactorsCommute H K := by
  intro h hh k hk
  let a : H × K := (⟨h, hh⟩, 1)
  let b : H × K := (1, ⟨k, hk⟩)
  have f_a : f a = h := (formula _ _).trans (mul_one h)
  have f_b : f b = k := (formula _ _).trans (one_mul k)
  have eq : a * b = b * a := Prod.ext ((mul_one _).trans (one_mul _).symm)
    ((one_mul _).trans (mul_one _).symm)
  have image := congrArg f eq
  rwa [map_mul, map_mul, f_a, f_b] at image

theorem normalFromCommutingFullProduct (H K : Subgroup G) (commute : FactorsCommute H K)
    (full : (H : Set G) * (K : Set G) = Set.univ) : H.Normal ∧ K.Normal := by
  constructor <;> constructor
  · intro x hx g
    have mem : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
    obtain ⟨h, hh, k, hk, rfl⟩ := mem
    have eq := (commute x hx k hk).eq
    rw [show h * k * x * (h * k)⁻¹ = h * x * h⁻¹ by
      calc
        h * k * x * (h * k)⁻¹ = h * (k * x) * k⁻¹ * h⁻¹ := by group
        _ = h * x * h⁻¹ := by rw [← eq]; group]
    exact H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh)
  · intro x hx g
    have mem : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
    obtain ⟨h, hh, k, hk, rfl⟩ := mem
    have hkx : k * x * k⁻¹ ∈ K := K.mul_mem (K.mul_mem hk hx) (K.inv_mem hk)
    have eq := (commute h hh _ hkx).eq
    rw [show h * k * x * (h * k)⁻¹ = k * x * k⁻¹ by
      calc
        h * k * x * (h * k)⁻¹ = h * (k * x * k⁻¹) * h⁻¹ := by group
        _ = k * x * k⁻¹ := by rw [eq]; group]
    exact hkx

theorem recognitionCycleFromMultiplicationIso (H K : Subgroup G) (e : H × K ≃* G)
    (formula : ∀ h : H, ∀ k : K, e (h, k) = (h : G) * k) :
    H.Normal ∧ K.Normal ∧ H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have same : (fun x : H × K => (x.1 : G) * (x.2 : G)) = e := funext fun x => (formula x.1 x.2).symm
  have onto : (H : Set G) * (K : Set G) = Set.univ := by
    apply (multiplyFactorsOntoIffProduct H K).mp
    change Function.Surjective (fun x : H × K => (x.1 : G) * (x.2 : G))
    rw [same]
    exact e.surjective
  have meet : H ⊓ K = ⊥ := by
    apply (uniqueRepresentationIffTrivialMeet H K).mp
    change Function.Injective (fun x : H × K => (x.1 : G) * (x.2 : G))
    rw [same]
    exact e.injective
  have normality := normalFromCommutingFullProduct H K
    (binaryCommutationByMultiplicationHom H K e.toMonoidHom formula) onto
  exact ⟨normality.1, normality.2, meet, onto⟩

end

end

section

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section

variable {G : Type*} [Group G]

def othersJoin {ι : Type*} (H : ι → Subgroup G) (i : ι) : Subgroup G :=
  ⨆ j : {j // j ≠ i}, H j.val

def IndependentFactors {ι : Type*} (H : ι → Subgroup G) : Prop :=
  ∀ i, H i ⊓ othersJoin H i = ⊥

theorem factorLeOthersJoin {ι : Type*} (H : ι → Subgroup G) {i j : ι} (h : j ≠ i) :
    H j ≤ othersJoin H i :=
  le_iSup (fun k : {k // k ≠ i} => H k.val) ⟨j, h⟩

theorem listProductsInSubgroup (K : Subgroup G) (l : List G) (hall : ∀ x ∈ l, x ∈ K) :
    l.prod ∈ K := by
  induction l with
  | nil => exact K.one_mem
  | cons a l ih =>
      exact K.mul_mem (hall a (List.mem_cons_self)) (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

-- independent-products-nontrivial.proof-isolate-one-factor
theorem independentNonidentityPiecesDoNotCancel {ι : Type*} (H : ι → Subgroup G)
    (independent : IndependentFactors H) (i : ι) (tail : List ι)
    (h : G) (value : ι → G) (hi : h ∈ H i) (nonidentity : h ≠ 1)
    (disjoint : i ∉ tail) (members : ∀ j ∈ tail, value j ∈ H j) :
    h * (tail.map value).prod ≠ 1 := by
  intro cancel
  have rest : (tail.map value).prod ∈ othersJoin H i := by
    apply listProductsInSubgroup
    intro x hx
    obtain ⟨j, hmem, rfl⟩ := List.mem_map.mp hx
    exact factorLeOthersJoin H (show j ≠ i from fun same => disjoint (same ▸ hmem)) (members j hmem)
  have both : h ∈ H i ⊓ othersJoin H i := ⟨hi,
    (mul_eq_one_iff_eq_inv.mp cancel).symm ▸ (othersJoin H i).inv_mem rest⟩
  rw [independent i] at both
  exact nonidentity (mem_bot.mp both)

def prefixJoin (H : ℕ → Subgroup G) (n : ℕ) : Subgroup G :=
  ⨆ i : Fin n, H i.val

theorem prefixJoinSucc (H : ℕ → Subgroup G) (n : ℕ) :
    prefixJoin H (n + 1) = prefixJoin H n ⊔ H n := by
  apply le_antisymm
  · apply iSup_le
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_sup_right
    · exact (le_iSup (fun k : Fin n => H k.val) j).trans le_sup_left
  · apply sup_le
    · apply iSup_le
      intro i
      exact le_iSup (fun k : Fin (n + 1) => H k.val) i.castSucc
    · exact le_iSup (fun k : Fin (n + 1) => H k.val) (Fin.last n)

private theorem prefixJoinNormal (H : ℕ → Subgroup G) (normals : ∀ i, (H i).Normal)
    (n : ℕ) : (prefixJoin H n).Normal := by
  let : ∀ i : Fin n, (H i.val).Normal := fun i => normals i.val
  dsimp only [prefixJoin]
  infer_instance

def orderedPrefixProduct (H : ℕ → Subgroup G) (n : ℕ) (x : ∀ i : Fin n, H i.val) : G :=
  (List.ofFn fun i : Fin n => (x i : G)).prod

theorem orderedPrefixProductSucc (H : ℕ → Subgroup G) (n : ℕ)
    (x : ∀ i : Fin (n + 1), H i.val) :
    orderedPrefixProduct H (n + 1) x =
      orderedPrefixProduct H n (fun i => x i.castSucc) * (x (Fin.last n) : G) := by
  simp only [orderedPrefixProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

private def prefixProductInJoin (H : ℕ → Subgroup G) (n : ℕ)
    (x : ∀ i : Fin n, H i.val) : prefixJoin H n :=
  ⟨orderedPrefixProduct H n x, by
    apply listProductsInSubgroup
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact le_iSup (fun i : Fin n => H i.val) i (x i).property⟩

private theorem prefixSubgroupsOfSuccessor (H : ℕ → Subgroup G) (n : ℕ) :
    prefixJoin H n ≤ prefixJoin H (n + 1) ∧ H n ≤ prefixJoin H (n + 1) := by
  rw [prefixJoinSucc]
  exact ⟨le_sup_left, le_sup_right⟩

private def splitLastFactor (H : ℕ → Subgroup G) (n : ℕ) :
    (∀ i : Fin (n + 1), H i.val) ≃* (∀ i : Fin n, H i.val) × H n where
  toFun x := (fun i => x i.castSucc, x (Fin.last n))
  invFun x := Fin.lastCases x.2 x.1
  left_inv x := funext (fun i => Fin.lastCases (by simp) (fun j => by simp) i)
  right_inv x := Prod.ext (funext (fun i => by simp)) (by simp)
  map_mul' _ _ := rfl

-- internal-product-of-many.proof-induction-on-factors: join the prefix and last factor.
theorem orderedPrefixIsoByInduction (H : ℕ → Subgroup G) (normals : ∀ i, (H i).Normal)
    (n : ℕ) (meet : ∀ k < n, prefixJoin H k ⊓ H k = ⊥) :
    ∃ e : (∀ i : Fin n, H i.val) ≃* prefixJoin H n,
      ∀ x, (e x : G) = orderedPrefixProduct H n x := by
  induction n with
  | zero =>
      have trivial : prefixJoin H 0 = ⊥ := by simp [prefixJoin]
      let f : (∀ i : Fin 0, H i.val) →* prefixJoin H 0 := 1
      have inj : Function.Injective f := fun _ _ _ => funext (fun i => Fin.elim0 i)
      have onto : Function.Surjective f := by
        intro y
        have h : y.val ∈ (⊥ : Subgroup G) :=
          Eq.mp (congrArg (fun S : Subgroup G => y.val ∈ S) trivial) y.property
        exact ⟨1, Subtype.ext (mem_bot.mp h).symm⟩
      exact ⟨MulEquiv.ofBijective f ⟨inj, onto⟩, fun _ => rfl⟩
  | succ n ih =>
      obtain ⟨earlier, hearlier⟩ := ih (fun k hk => meet k (Nat.lt_succ_of_lt hk))
      let M := prefixJoin H n
      let L := H n
      let P := prefixJoin H (n + 1)
      obtain ⟨mP, lP⟩ := prefixSubgroupsOfSuccessor H n
      let M' := M.subgroupOf P
      let L' := L.subgroupOf P
      let : M.Normal := prefixJoinNormal H normals n
      let : L.Normal := normals n
      let : M'.Normal := inferInstanceAs (M.subgroupOf P).Normal
      let : L'.Normal := inferInstanceAs (L.subgroupOf P).Normal
      have meet' : M' ⊓ L' = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        have h : (x : G) ∈ M ⊓ L := ⟨hx.1, hx.2⟩
        rw [show M ⊓ L = ⊥ from meet n (Nat.lt_succ_self n)] at h
        exact mem_bot.mpr (Subtype.ext (mem_bot.mp h))
      have full' : (M' : Set P) * (L' : Set P) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro z
        have carrier : (P : Set G) = (M : Set G) * (L : Set G) := by
          rw [show P = M ⊔ L from prefixJoinSucc H n, normalProductByProjectionIsJoin M L]
        have h : z.val ∈ (M : Set G) * (L : Set G) :=
          Eq.mp (congrArg (fun s : Set G => z.val ∈ s) carrier) z.property
        obtain ⟨m, hm, l, hl, eq⟩ := h
        exact ⟨⟨m, mP hm⟩, hm, ⟨l, lP hl⟩, hl, Subtype.ext eq⟩
      let recastM : M ≃* M' := (Subgroup.subgroupOfEquivOfLe mP).symm
      let recastL : L ≃* L' := (Subgroup.subgroupOfEquivOfLe lP).symm
      refine ⟨(splitLastFactor H n).trans
        ((MulEquiv.prodCongr (earlier.trans recastM) recastL).trans
          (internalIsoByMultiplication M' L' meet' full')), fun x => ?_⟩
      rw [orderedPrefixProductSucc]
      change (earlier (fun i : Fin n => x i.castSucc) : G) * (x (Fin.last n) : G) = _
      rw [hearlier]

end

end

section

open Subgroup
open scoped Pointwise

section

variable {G : Type*} [Group G] {ι : Type*}

theorem independentNormalFamilyCommutes (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) (independent : IndependentFactors H)
    {i j : ι} (distinct : i ≠ j) : FactorsCommute (H i) (H j) := by
  let : (H i).Normal := normals i
  let : (H j).Normal := normals j
  apply normalFactorsCommuteByCommutator
  apply eq_bot_iff.mpr
  rw [← independent i]
  exact inf_le_inf_left _ (factorLeOthersJoin H distinct.symm)

private theorem listProductInterleave (H : ι → Subgroup G)
    (commute : ∀ i j, i ≠ j → FactorsCommute (H i) (H j))
    (l : List ι) (nodup : l.Nodup) (x y : ∀ i, H i) :
    (l.map (fun i => (x i : G) * (y i : G))).prod =
      (l.map fun i => (x i : G)).prod * (l.map fun i => (y i : G)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      have nod := List.nodup_cons.mp nodup
      rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons, ih nod.2]
      have move : Commute (y i : G) (l.map fun j => (x j : G)).prod := by
        apply Commute.list_prod_right
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact commute i j (fun eq => nod.1 (eq ▸ hj)) _ (y i).property _ (x j).property
      let X := (l.map fun j => (x j : G)).prod
      let Y := (l.map fun j => (y j : G)).prod
      change ((x i : G) * (y i : G)) * (X * Y) = ((x i : G) * X) * ((y i : G) * Y)
      calc
        ((x i : G) * (y i : G)) * (X * Y) =
            (x i : G) * ((y i : G) * X) * Y := by simp only [mul_assoc]
        _ = (x i : G) * (X * (y i : G)) * Y := by rw [move.eq]
        _ = ((x i : G) * X) * ((y i : G) * Y) := by simp only [mul_assoc]

private theorem listProductAfterDeletingIdentity (l : List ι) (a : ι → G) [DecidableEq G] :
    ((l.filter fun i => decide (a i ≠ 1)).map a).prod = (l.map a).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      simp only [decide_not] at ih
      by_cases h : a i = 1 <;> simp [h, ih]

-- internal-product-of-many.proof-kernel-by-independence
theorem independentOrderedProductKernelTrivial (H : ι → Subgroup G)
    (independent : IndependentFactors H) (l : List ι) (nodup : l.Nodup)
    (x : ∀ i, H i) (cancel : (l.map fun i => (x i : G)).prod = 1) :
    ∀ i ∈ l, x i = 1 := by
  classical
  let a := fun i => (x i : G)
  let keep := fun i => decide (a i ≠ 1)
  have filtered : ((l.filter keep).map a).prod = 1 :=
    (listProductAfterDeletingIdentity l a).trans cancel
  have nod : (l.filter keep).Nodup := nodup.filter _
  cases eq : l.filter keep with
  | nil =>
      intro i hi
      apply Subtype.ext
      change a i = 1
      by_contra ne
      have h := List.mem_filter.mpr ⟨hi, show keep i = true by simp [keep, ne]⟩
      rw [eq] at h
      exact List.not_mem_nil h
  | cons i rem =>
      rw [eq] at filtered nod
      have mem : i ∈ l.filter keep := eq ▸ List.mem_cons_self
      have ne : a i ≠ 1 := of_decide_eq_true (List.mem_filter.mp mem).2
      exact (independentNonidentityPiecesDoNotCancel H independent i rem (a i) a
        (x i).property ne (List.nodup_cons.mp nod).1 (fun j _ => (x j).property) filtered).elim

private theorem listProdOneWhenAllOne (l : List ι) (f : ι → G)
    (one : ∀ i ∈ l, f i = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.prod_cons, one i List.mem_cons_self, one_mul,
      ih (fun j hj => one j (List.mem_cons_of_mem _ hj))]

private theorem listProdWhenOnlyOneIndex (l : List ι) (nodup : l.Nodup) (f : ι → G) (i : ι)
    (mem : i ∈ l) (one : ∀ j ∈ l, j ≠ i → f j = 1) : (l.map f).prod = f i := by
  induction l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons j l ih =>
      have nod := List.nodup_cons.mp nodup
      by_cases eq : j = i
      · subst j
        rw [List.map_cons, List.prod_cons, listProdOneWhenAllOne l f]
        · exact mul_one _
        · exact fun k hk => one k (List.mem_cons_of_mem _ hk) (fun same => nod.1 (same ▸ hk))
      · have tail : i ∈ l := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
        rw [List.map_cons, List.prod_cons, one j List.mem_cons_self eq, one_mul,
          ih nod.2 tail (fun k hk => one k (List.mem_cons_of_mem _ hk))]

def tupleWithOneCoordinate (H : ι → Subgroup G) [DecidableEq ι] (i : ι) (x : H i) :
    ∀ j, H j := Pi.mulSingle i x

theorem orderedProductSingleCoordinate (H : ι → Subgroup G) [DecidableEq ι]
    (l : List ι) (nodup : l.Nodup) (i : ι) (hi : i ∈ l) (x : H i) :
    (l.map fun j => (tupleWithOneCoordinate H i x j : G)).prod = (x : G) := by
  rw [listProdWhenOnlyOneIndex l nodup _ i hi]
  · simp [tupleWithOneCoordinate]
  · intro j _ hj
    rw [tupleWithOneCoordinate, Pi.mulSingle_eq_of_ne hj]
    rfl

def orderedFamilyMultiplication (H : ι → Subgroup G)
    (commute : ∀ i j, i ≠ j → FactorsCommute (H i) (H j))
    (l : List ι) (nodup : l.Nodup) : (∀ i, H i) →* G where
  toFun x := (l.map fun i => (x i : G)).prod
  map_one' := listProdOneWhenAllOne l _ (fun _ _ => rfl)
  map_mul' x y := listProductInterleave H commute l nodup x y

noncomputable def orderedFamilyIsoByIndependence (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) (independent : IndependentFactors H)
    (l : List ι) (nodup : l.Nodup) (complete : ∀ i, i ∈ l) (generates : ⨆ i, H i = ⊤) :
    (∀ i, H i) ≃* G := by
  classical
  let f := orderedFamilyMultiplication H (fun _ _ => independentNormalFamilyCommutes H normals independent) l nodup
  apply MulEquiv.ofBijective f
  constructor
  · apply f.ker_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x h
    apply mem_bot.mpr
    funext i
    exact independentOrderedProductKernelTrivial H independent l nodup x (MonoidHom.mem_ker.mp h) i (complete i)
  · apply f.range_eq_top.mp
    apply eq_top_iff.mpr
    rw [← generates]
    apply iSup_le
    intro i x hx
    refine ⟨tupleWithOneCoordinate H i ⟨x, hx⟩, ?_⟩
    exact orderedProductSingleCoordinate H l nodup i (complete i) ⟨x, hx⟩

-- Converse: isolate the image of the tuples with the given coordinate set to 1.
theorem independenceFromOrderedFamilyIso (H : ι → Subgroup G) (l : List ι) (nodup : l.Nodup)
    (complete : ∀ i, i ∈ l) (e : (∀ i, H i) ≃* G)
    (formula : ∀ x, e x = (l.map fun i => (x i : G)).prod) :
    IndependentFactors H ∧ ⨆ i, H i = ⊤ := by
  classical
  constructor
  · intro i
    let P : Subgroup (∀ j, H j) := (Pi.evalMonoidHom (fun j => H j) i).ker
    have pSpec (x : ∀ j, H j) : x ∈ P ↔ x i = 1 := Iff.rfl
    have image : P.map e.toMonoidHom = othersJoin H i := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [MulEquiv.coe_toMonoidHom, formula]
        apply listProductsInSubgroup
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        by_cases same : j = i
        · subst j
          rw [(pSpec x).mp hx]
          exact (othersJoin H i).one_mem
        · exact factorLeOthersJoin H same (x j).property
      · apply iSup_le
        rintro ⟨j, hj⟩ x hx
        refine ⟨tupleWithOneCoordinate H j ⟨x, hx⟩, ?_, ?_⟩
        · apply (pSpec _).mpr
          rw [tupleWithOneCoordinate, Pi.mulSingle_eq_of_ne (Ne.symm hj)]
        · rw [MulEquiv.coe_toMonoidHom, formula, orderedProductSingleCoordinate H l nodup j (complete j)]
    apply eq_bot_iff.mpr
    intro g hg
    have other := hg.2
    rw [← image] at other
    obtain ⟨p, hp, equality⟩ := other
    let t := tupleWithOneCoordinate H i ⟨g, hg.1⟩
    have teq : e t = g := (formula _).trans (orderedProductSingleCoordinate H l nodup i (complete i) _)
    have same : t = p := e.injective (teq.trans equality.symm)
    have coord := congrFun same i
    have tp : t i = ⟨g, hg.1⟩ := by simp [t, tupleWithOneCoordinate]
    rw [tp, (pSpec _).mp hp] at coord
    exact mem_bot.mpr (congrArg Subtype.val coord)
  · apply eq_top_iff.mpr
    intro g _
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [formula]
    apply listProductsInSubgroup
    intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact le_iSup H j (x j).property

-- The first arrow in the cycle compares each factor only with earlier ones.
theorem independenceGivesEarlierMeet (H : ℕ → Subgroup G) (n : ℕ)
    (independent : IndependentFactors (fun i : Fin n => H i.val)) :
    ∀ k < n, prefixJoin H k ⊓ H k = ⊥ := by
  intro k hk
  let i : Fin n := ⟨k, hk⟩
  have above : prefixJoin H k ≤ othersJoin (fun i : Fin n => H i.val) i := by
    apply iSup_le
    intro j
    let j' : Fin n := ⟨j.val, j.isLt.trans hk⟩
    have ne : j' ≠ i := fun same =>
      (Nat.ne_of_lt j.isLt) (congrArg Fin.val same)
    exact factorLeOthersJoin (fun i : Fin n => H i.val) (i := i) (j := j') ne
  apply eq_bot_iff.mpr
  intro x hx
  have both : x ∈ H i.val ⊓ othersJoin (fun i : Fin n => H i.val) i := ⟨hx.2, above hx.1⟩
  exact (independent i) ▸ both

theorem finiteFactorsRecognition (H : ℕ → Subgroup G) (normals : ∀ i, (H i).Normal)
    (n : ℕ) :
    (IndependentFactors (fun i : Fin n => H i.val) ∧ prefixJoin H n = ⊤) ↔
      ∃ e : (∀ i : Fin n, H i.val) ≃* G, ∀ x, e x = orderedPrefixProduct H n x := by
  constructor
  · rintro ⟨independent, generates⟩
    obtain ⟨e, he⟩ := orderedPrefixIsoByInduction H normals n (independenceGivesEarlierMeet H n independent)
    refine ⟨e.trans ((MulEquiv.subgroupCongr generates).trans Subgroup.topEquiv), fun x => ?_⟩
    exact he x
  · rintro ⟨e, he⟩
    refine independenceFromOrderedFamilyIso (fun i : Fin n => H i.val) (List.finRange n)
      (List.nodup_finRange n) (fun i => List.mem_finRange i) e (fun x => ?_)
    rw [he, orderedPrefixProduct, List.ofFn_eq_map]

theorem finiteFactorsFullEarlierMeetGivesRecognition (H : ℕ → Subgroup G)
    (normals : ∀ i, (H i).Normal) (n : ℕ) (generates : prefixJoin H n = ⊤)
    (earlier : ∀ k < n, prefixJoin H k ⊓ H k = ⊥) :
    ∃ e : (∀ i : Fin n, H i.val) ≃* G, ∀ x, e x = orderedPrefixProduct H n x := by
  obtain ⟨e, he⟩ := orderedPrefixIsoByInduction H normals n earlier
  exact ⟨e.trans ((MulEquiv.subgroupCongr generates).trans Subgroup.topEquiv), he⟩

section CoordinateFactors

variable [DecidableEq ι] (A : ι → Type*) [∀ i, Group (A i)]

def externalCoordinateFactor (i : ι) : Subgroup (∀ j, A j) :=
  (MonoidHom.mulSingle (f := A) i).range

private def eraseCoordinate (i : ι) : (∀ j, A j) →* ∀ j, A j where
  toFun x j := if j = i then 1 else x j
  map_one' := funext (fun j => by split <;> rfl)
  map_mul' x y := funext (fun j => by
    change (if j = i then 1 else x j * y j) =
      (if j = i then 1 else x j) * (if j = i then 1 else y j)
    by_cases h : j = i <;> simp [h])

theorem externalCoordinateFactorIsKernel (i : ι) :
    externalCoordinateFactor A i = (eraseCoordinate A i).ker := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    funext j
    change (if j = i then 1 else Pi.mulSingle i a j) = 1
    by_cases h : j = i
    · simp [h]
    · simp [h]
  · intro hx
    refine ⟨x i, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      exact Pi.mulSingle_eq_same _ _
    · have value := congrFun (MonoidHom.mem_ker.mp hx) j
      change (if j = i then 1 else x j) = 1 at value
      change Pi.mulSingle i (x i) j = x j
      rw [Pi.mulSingle_eq_of_ne h, ← value, ite_eq_right h]

theorem externalCoordinateFactorNormal (i : ι) : (externalCoordinateFactor A i).Normal := by
  rw [externalCoordinateFactorIsKernel]
  infer_instance

private noncomputable def coordinateFactorIso (i : ι) : A i ≃* externalCoordinateFactor A i :=
  MonoidHom.ofInjective (f := MonoidHom.mulSingle (f := A) i) (fun x y eq => by
    have at_i := congrFun eq i
    change Pi.mulSingle i x i = Pi.mulSingle i y i at at_i
    simpa only [Pi.mulSingle_eq_same] using at_i)

theorem externalProductIsInternalByCoordinates (l : List ι) (nodup : l.Nodup)
    (complete : ∀ i, i ∈ l) :
    (∀ i, (externalCoordinateFactor A i).Normal) ∧ IndependentFactors (externalCoordinateFactor A) ∧
      ⨆ i, externalCoordinateFactor A i = ⊤ := by
  let family := externalCoordinateFactor A
  let e : (∀ i, family i) ≃* ∀ i, A i :=
    MulEquiv.piCongrRight (fun i => (coordinateFactorIso A i).symm)
  have formula (x : ∀ i, family i) : e x = (l.map fun i => (x i : ∀ j, A j)).prod := by
    funext j
    have val := map_list_prod (Pi.evalMonoidHom A j) (l.map fun i => (x i : ∀ j, A j))
    rw [List.map_map] at val
    change e x j = ((l.map fun i => (x i : ∀ j, A j)).prod) j
    rw [show ((l.map fun i => (x i : ∀ j, A j)).prod) j =
      (l.map fun i => (x i : ∀ j, A j) j).prod from val]
    rw [listProdWhenOnlyOneIndex l nodup _ j (complete j)]
    · have h := congrArg Subtype.val ((coordinateFactorIso A j).apply_symm_apply (x j))
      have at_j := congrFun h j
      change Pi.mulSingle j ((coordinateFactorIso A j).symm (x j)) j = (x j).val j at at_j
      change (coordinateFactorIso A j).symm (x j) = _
      simpa only [Pi.mulSingle_eq_same] using at_j
    · intro i _ ne
      obtain ⟨a, eq⟩ := (x i).property
      rw [← eq]
      exact Pi.mulSingle_eq_of_ne (Ne.symm ne) a
  exact ⟨externalCoordinateFactorNormal A, independenceFromOrderedFamilyIso family l nodup complete e formula⟩

end CoordinateFactors

end

end

section

open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Cosets.SubgroupProducts

section

variable {G : Type*} [Group G]

-- direct-factor-quotient.proof-projection-kernel
noncomputable def projectionOntoSecondFactor (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) : G →* K :=
  (MonoidHom.snd H K).comp (internalIsoByMultiplication H K meet full).symm.toMonoidHom

theorem projectionOntoSecondFactorOnProduct (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) (h : H) (k : K) :
    projectionOntoSecondFactor H K meet full ((h : G) * k) = k := by
  change ((internalIsoByMultiplication H K meet full).symm
    (internalIsoByMultiplication H K meet full (h, k))).2 = k
  rw [MulEquiv.symm_apply_apply]

theorem projectionOntoSecondFactorKernel (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) :
    (projectionOntoSecondFactor H K meet full).ker = H := by
  ext g
  obtain ⟨⟨h, k⟩, rfl⟩ := (internalIsoByMultiplication H K meet full).surjective g
  change projectionOntoSecondFactor H K meet full ((h : G) * k) = 1 ↔ (h : G) * k ∈ H
  rw [projectionOntoSecondFactorOnProduct]
  constructor
  · intro eq
    rw [eq]
    simpa only [OneMemClass.coe_one, mul_one] using h.property
  · intro mem
    have equality : (h : G)⁻¹ * ((h : G) * k) = k := by group
    have kH := equality ▸ H.mul_mem (H.inv_mem h.property) mem
    have both : (k : G) ∈ H ⊓ K := ⟨kH, k.property⟩
    rw [meet] at both
    exact Subtype.ext (mem_bot.mp both)

noncomputable def factorQuotientByProjection (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) : G ⧸ H ≃* K :=
  (QuotientGroup.quotientMulEquivOfEq (projectionOntoSecondFactorKernel H K meet full).symm).trans
    (firstIsoOntoTarget _ (fun k => ⟨k, by
      simpa only [OneMemClass.coe_one, one_mul] using projectionOntoSecondFactorOnProduct H K meet full 1 k⟩))

theorem normalInFactorLiftsByConjugation (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (N : Subgroup H) [normal : N.Normal] : (N.map H.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  obtain ⟨⟨h, k⟩, rfl⟩ := (internalIsoByMultiplication H K meet full).surjective g
  have commute := (normalFactorsCommuteByCommutator H K meet x.val x.property k.val k.property).eq
  refine ⟨h * x * h⁻¹, normal.conj_mem x hx h, ?_⟩
  change (h : G) * (x : G) * (h : G)⁻¹ =
    (h : G) * (k : G) * (x : G) * ((h : G) * (k : G))⁻¹
  calc
    _ = (h : G) * ((x : G) * (k : G)) * (k : G)⁻¹ * (h : G)⁻¹ := by group
    _ = _ := by rw [commute]; group

-- quotient-of-internal-product.proof-componentwise-surjection
noncomputable def quotientCoordinatesOfProduct (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (A : Subgroup H) [A.Normal] (B : Subgroup K) [B.Normal] :
    G →* (H ⧸ A) × (K ⧸ B) :=
  ((QuotientGroup.mk' A).prodMap (QuotientGroup.mk' B)).comp
    (internalIsoByMultiplication H K meet full).symm.toMonoidHom

theorem quotientCoordinatesOfProductOnFactors (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (A : Subgroup H) [A.Normal] (B : Subgroup K) [B.Normal] (h : H) (k : K) :
    quotientCoordinatesOfProduct H K meet full A B ((h : G) * k) =
      (QuotientGroup.mk' A h, QuotientGroup.mk' B k) := by
  change ((QuotientGroup.mk' A).prodMap (QuotientGroup.mk' B))
    ((internalIsoByMultiplication H K meet full).symm (internalIsoByMultiplication H K meet full (h, k))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem quotientCoordinatesOfProductKernel (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (A : Subgroup H) [A.Normal] (B : Subgroup K) [B.Normal] :
    ((quotientCoordinatesOfProduct H K meet full A B).ker : Set G) =
      (A.map H.subtype : Set G) * (B.map K.subtype : Set G) := by
  ext g
  constructor
  · intro hg
    obtain ⟨⟨h, k⟩, rfl⟩ := (internalIsoByMultiplication H K meet full).surjective g
    change quotientCoordinatesOfProduct H K meet full A B ((h : G) * k) = (1, 1) at hg
    rw [quotientCoordinatesOfProductOnFactors] at hg
    refine ⟨h, ⟨h, (QuotientGroup.eq_one_iff h).mp (congrArg Prod.fst hg), rfl⟩,
      k, ⟨k, (QuotientGroup.eq_one_iff k).mp (congrArg Prod.snd hg), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    change quotientCoordinatesOfProduct H K meet full A B ((h : G) * k) = (1, 1)
    rw [quotientCoordinatesOfProductOnFactors]
    exact Prod.ext ((QuotientGroup.eq_one_iff h).mpr hh) ((QuotientGroup.eq_one_iff k).mpr hk)

noncomputable def quotientProductByCoordinateSurjection (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (A : Subgroup H) [A.Normal] (B : Subgroup K) [B.Normal] :
    G ⧸ (quotientCoordinatesOfProduct H K meet full A B).ker ≃* (H ⧸ A) × (K ⧸ B) :=
  firstIsoOntoTarget _ (by
    rintro ⟨x, y⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective A x
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective B y
    exact ⟨(h : G) * k, quotientCoordinatesOfProductOnFactors H K meet full A B h k⟩)

-- coprime-normal-subgroups.proof-lagrange-on-intersection
theorem coprimeFactorsByCounting [Finite G] (H K : Subgroup G)
    (coprime : (Nat.card H).Coprime (Nat.card K)) (card : Nat.card H * Nat.card K = Nat.card G) :
    H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have divides {L M : Subgroup G} (includes : L ≤ M) : Nat.card L ∣ Nat.card M := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe includes).toEquiv]
    exact card_subgroup_dvd_card _
  have one : Nat.card (H ⊓ K : Subgroup G) = 1 := Nat.dvd_one.mp
    (coprime.gcd_eq_one ▸ Nat.dvd_gcd (divides inf_le_left) (divides inf_le_right))
  have count := productCountByMultiplicationFibres H K
  rw [one, mul_one, card] at count
  have full : (H : Set G) * (K : Set G) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, ← count.1])
  exact ⟨(Subgroup.eq_bot_iff_card _).mpr one, full⟩

end

end

section

open Subgroup
open scoped Pointwise Nat
open Arche.Lessons.Homomorphisms.AutOfCyclic

section UnitSplittings

def SplitsIntoProperSubgroups (G : Type*) [Group G] : Prop :=
  ∃ H K : Subgroup G, H.Normal ∧ K.Normal ∧ H ≠ ⊤ ∧ K ≠ ⊤ ∧
    H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ

private def twoPrimeDivisors (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n

private theorem unitSplitsOfProductOfNontrivial {A B G : Type*} [Group A] [Group B] [Group G]
    [Nontrivial A] [Nontrivial B] (e : A × B ≃* G) : SplitsIntoProperSubgroups G := by
  obtain ⟨hN, kN, full, meet, ⟨hIso⟩, ⟨kIso⟩⟩ := imageFactorsOfProductIso e
  have hn := hIso.injective.nontrivial
  have kn := kIso.injective.nontrivial
  refine ⟨_, _, hN, kN, ?_, ?_, meet, full⟩
  · intro eq
    rw [eq, top_inf_eq] at meet
    exact ((Subgroup.nontrivial_iff_ne_bot _).mp kn) meet
  · intro eq
    rw [eq, inf_top_eq] at meet
    exact ((Subgroup.nontrivial_iff_ne_bot _).mp hn) meet

private theorem notSplitOfSubsingleton (G : Type*) [Group G] [Subsingleton G] :
    ¬ SplitsIntoProperSubgroups G := by
  rintro ⟨H, _, _, _, proper, _⟩
  exact proper (eq_top_iff.mpr (fun x _ => Subsingleton.elim (1 : G) x ▸ H.one_mem))

private theorem cyclicPrimePowerCannotSplit {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {p a : ℕ} (prime : p.Prime) (card : Nat.card G = p ^ a) :
    ¬ SplitsIntoProperSubgroups G := by
  rintro ⟨H, K, _, _, properH, properK, meet, full⟩
  have hb : H ≠ ⊥ := by
    intro eq
    rw [eq, coe_bot, Set.singleton_one, one_mul] at full
    exact properK (SetLike.coe_injective (full.trans coe_top.symm))
  have kb : K ≠ ⊥ := by
    intro eq
    rw [eq, coe_bot, Set.singleton_one, mul_one] at full
    exact properH (SetLike.coe_injective (full.trans coe_top.symm))
  have hd := H.card_subgroup_dvd_card
  have kd := K.card_subgroup_dvd_card
  rw [card] at hd kd
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow prime).mp hd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow prime).mp kd
  rcases le_total i j with ij | ji
  · have le : H ≤ K := IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [hi, hj]; exact pow_dvd_pow _ ij)
    exact hb ((inf_eq_left.mpr le).symm.trans meet)
  · have le : K ≤ H := IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [hi, hj]; exact pow_dvd_pow _ ji)
    exact kb ((inf_eq_right.mpr le).symm.trans meet)

private theorem cyclicSplitsByTwoPrimeDivisors {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (two : twoPrimeDivisors (Nat.card G)) : SplitsIntoProperSubgroups G := by
  obtain ⟨p, q, prime, qprime, distinct, pdvd, qdvd⟩ := two
  let n := Nat.card G
  let a := n.factorization p
  let m := ordCompl[p] n
  have npos : n ≠ 0 := Nat.card_pos.ne'
  have aPos : 0 < a := prime.factorization_pos_of_dvd npos pdvd
  have size : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have co : (p ^ a).Coprime m := (Nat.coprime_ordCompl prime npos).pow_left a
  have mDiv : q ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd qdvd
    (fun h => distinct ((qprime.dvd_iff_eq prime.ne_one).mp h).symm)
  have mBig : 1 < m := qprime.one_lt.trans_le (Nat.le_of_dvd (Nat.ordCompl_pos p npos) mDiv)
  have pBig : 1 < p ^ a := one_lt_pow₀ prime.one_lt aPos.ne'
  obtain ⟨g, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have order : orderOf g = n := by rw [← Nat.card_zpowers g, gen, Subgroup.card_top]
  let H := zpowers (g ^ m)
  let K := zpowers (g ^ (p ^ a))
  have mPos : 0 < m := Nat.ordCompl_pos p npos
  have pPos : 0 < p ^ a := pow_pos prime.pos _
  have hcard : Nat.card H = p ^ a := by
    change Nat.card (zpowers (g ^ m)) = _
    rw [Nat.card_zpowers, orderOf_pow_of_dvd mPos.ne' (by rw [order, ← size]; exact dvd_mul_left _ _),
      order, ← size, Nat.mul_div_cancel _ mPos]
  have kcard : Nat.card K = m := by
    change Nat.card (zpowers (g ^ (p ^ a))) = _
    rw [Nat.card_zpowers, orderOf_pow_of_dvd pPos.ne' (by rw [order, ← size]; exact dvd_mul_right _ _),
      order, ← size, Nat.mul_comm, Nat.mul_div_cancel _ pPos]
  have coprime : (Nat.card H).Coprime (Nat.card K) := by simpa only [hcard, kcard] using co
  have product : Nat.card H * Nat.card K = Nat.card G := by rw [hcard, kcard, size]
  obtain ⟨meet, full⟩ := coprimeFactorsByCounting H K coprime product
  let : CommGroup G := IsCyclic.commGroup
  refine ⟨H, K, inferInstance, inferInstance, ?_, ?_, meet, full⟩
  · intro top
    have equality : p ^ a = p ^ a * m := by
      rw [size, ← hcard, top, Subgroup.card_top]
    have mOne := Nat.eq_of_mul_eq_mul_left pPos ((mul_one (p ^ a)).trans equality)
    omega
  · intro top
    have equality : m = p ^ a * m := by
      rw [size, ← kcard, top, Subgroup.card_top]
    have pOne := Nat.eq_of_mul_eq_mul_right mPos ((one_mul m).trans equality)
    omega

-- Exercise 20, step 1: a cyclic group splits precisely when its order has two primes.
theorem cyclicSplitsIffTwoPrimes {G : Type*} [Group G] [IsCyclic G] [Finite G] :
    SplitsIntoProperSubgroups G ↔ twoPrimeDivisors (Nat.card G) := by
  constructor
  · intro split
    by_contra no
    by_cases cardOne : Nat.card G = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp cardOne).1
      exact notSplitOfSubsingleton G split
    obtain ⟨p, prime, dp⟩ := Nat.exists_prime_and_dvd cardOne
    have all {q : ℕ} (pq : q.Prime) (dq : q ∣ Nat.card G) : q = p := by
      by_contra ne
      exact no ⟨p, q, prime, pq, Ne.symm ne, dp, dq⟩
    exact cyclicPrimePowerCannotSplit prime (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' all) split
  · exact cyclicSplitsByTwoPrimeDivisors

private theorem unitNegOneNeOne {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro eq
  have value : (-1 : ZMod n) = 1 := congrArg Units.val eq
  have zero : (2 : ZMod n) = 0 := by
    have := congrArg (fun x : ZMod n => x + 1) value
    simpa [one_add_one_eq_two] using this.symm
  have divides := (ZMod.natCast_eq_zero_iff 2 n).mp zero
  have bound := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) divides
  omega

private theorem unitsCardEquation (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

-- Exercise 20, step 2(a): factor the signs from units congruent to 1 modulo 4.
theorem unitTwoPowerSplitByReductionToFour (k : ℕ) (large : 3 ≤ k) :
    SplitsIntoProperSubgroups ((ZMod (2 ^ k))ˣ) := by
  let n := 2 ^ k
  let : NeZero n := ⟨pow_ne_zero _ (by decide)⟩
  have three : 3 ≤ n := (by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) large)
  have dvd : 4 ∣ n := (show 2 ^ 2 ∣ 2 ^ k from pow_dvd_pow 2 (by omega))
  let red := ZMod.unitsMap dvd
  let H := zpowers (-1 : (ZMod n)ˣ)
  let K := red.ker
  have redSign : red (-1) = (-1 : (ZMod 4)ˣ) := by
    apply Units.ext
    change ZMod.castHom dvd (ZMod 4) (-1) = -1
    rw [map_neg, map_one]
  have signNe := unitNegOneNeOne three
  have signOrder : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by simp [pow_two]) signNe
  have hcard : Nat.card H = 2 := by rw [Nat.card_zpowers, signOrder]
  have redOnto : Function.Surjective red := ZMod.unitsMap_surjective dvd
  have image : Nat.card (((ZMod n)ˣ) ⧸ K) = 2 :=
    (Nat.card_congr (Arche.Lessons.Homomorphisms.FirstIsomorphism.firstIsoOntoTarget red redOnto).toEquiv).trans
      ((unitsCardEquation 4).trans (by decide))
  have total : Nat.card (ZMod n)ˣ = 2 ^ (k - 1) := by
    rw [unitsCardEquation, Nat.totient_prime_pow Nat.prime_two (by omega)]
    exact mul_one _
  have size := K.card_eq_card_quotient_mul_card_subgroup
  rw [total, image] at size
  have power : (2 : ℕ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have e : k - 1 = k - 2 + 1 := by omega
    rw [e, pow_succ']
  have kcard : Nat.card K = 2 ^ (k - 2) := by
    rw [power] at size
    omega
  have meet : H ⊓ K = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx.1
    have inK := MonoidHom.mem_ker.mp hx.2
    rw [map_zpow, redSign, ← orderOf_dvd_iff_zpow_eq_one] at inK
    have targetOrder : orderOf (-1 : (ZMod 4)ˣ) = 2 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by simp [pow_two]) (unitNegOneNeOne (by decide : 3 ≤ 4))
    rw [targetOrder] at inK
    exact mem_bot.mpr (orderOf_dvd_iff_zpow_eq_one.mp (signOrder.symm ▸ inK))
  have mulCard : Nat.card H * Nat.card K = Nat.card (ZMod n)ˣ := by
    rw [hcard, kcard, total, ← pow_succ']
    congr 1
    omega
  have count := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres H K).1
  rw [mulCard, meet, card_bot, mul_one] at count
  have full : (H : Set (ZMod n)ˣ) * (K : Set (ZMod n)ˣ) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, count])
  refine ⟨H, K, inferInstance, inferInstance, ?_, ?_, meet, full⟩
  · intro top
    have eq : Nat.card H = Nat.card (ZMod n)ˣ := by rw [top, Subgroup.card_top]
    rw [hcard, total] at eq
    have big : 4 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k - 1)
    omega
  · intro top
    have eq : Nat.card K = Nat.card (ZMod n)ˣ := by rw [top, Subgroup.card_top]
    rw [kcard, total] at eq
    exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega))) eq

private theorem unitSplitsByCoprimeModuli {m n : ℕ} (co : m.Coprime n)
    (mBig : 3 ≤ m) (nBig : 3 ≤ n) : SplitsIntoProperSubgroups ((ZMod (m * n))ˣ) := by
  let : Nontrivial (ZMod m)ˣ := ⟨⟨-1, 1, unitNegOneNeOne mBig⟩⟩
  let : Nontrivial (ZMod n)ˣ := ⟨⟨-1, 1, unitNegOneNeOne nBig⟩⟩
  exact unitSplitsOfProductOfNontrivial (acLateUnitsCRT co).symm

-- Exercise 20, step 2(b): extract the full power of the chosen prime.
private theorem nonAdmissibleUnitModulusSplitCases (n : ℕ) (pos : 0 < n)
    (notCyclicShape : ¬ admissiblePrimitiveRootModulus n) :
    (∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k) ∨
      ∃ s t : ℕ, 3 ≤ s ∧ 3 ≤ t ∧ s.Coprime t ∧ n = s * t := by
  let k := n.factorization 2
  let m := ordCompl[2] n
  have fac : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have mPos : 0 < m := Nat.ordCompl_pos 2 pos.ne'
  have twoCo : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two pos.ne'
  have mOdd : Odd m := Nat.coprime_two_left.mp twoCo
  by_cases one : m = 1
  · have eq : n = 2 ^ k := by rw [one, mul_one] at fac; exact fac.symm
    left
    refine ⟨k, ?_, eq⟩
    by_contra small
    have choices : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases choices with h | h | h
    · exact notCyclicShape (Or.inl (eq.trans (by rw [h]; decide)))
    · exact notCyclicShape (Or.inr (Or.inl (eq.trans (by rw [h]; decide))))
    · exact notCyclicShape (Or.inr (Or.inr (Or.inl (eq.trans (by rw [h]; decide)))))
  · have mBig : 3 ≤ m := by obtain ⟨j, h⟩ := mOdd; omega
    right
    by_cases large : 2 ≤ k
    · exact ⟨2 ^ k, m, (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) large),
        mBig, twoCo.pow_left k, fac.symm⟩
    · obtain ⟨p, prime, pdvd⟩ := Nat.exists_prime_and_dvd one
      have odd : Odd p := mOdd.of_dvd_nat pdvd
      let a := m.factorization p
      let r := ordCompl[p] m
      have aPos : 0 < a := prime.factorization_pos_of_dvd mPos.ne' pdvd
      have refactor : p ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have pBig : 3 ≤ p := by have := prime.two_le; obtain ⟨j, h⟩ := odd; omega
      have paBig : 3 ≤ p ^ a := pBig.trans (by simpa only [pow_one] using Nat.pow_le_pow_right prime.pos aPos)
      by_cases runit : r = 1
      · exfalso
        rw [runit, mul_one] at refactor
        have alternatives : k = 0 ∨ k = 1 := by omega
        apply notCyclicShape
        refine Or.inr (Or.inr (Or.inr ⟨p, a, prime, odd, aPos, ?_⟩))
        rcases alternatives with z | o
        · exact Or.inl (fac.symm.trans (by rw [z, pow_zero, one_mul, refactor]))
        · exact Or.inr (fac.symm.trans (by rw [o, pow_one, refactor]))
      · have rOdd : Odd r := mOdd.of_dvd_nat (Nat.ordCompl_dvd m p)
        have rBig : 3 ≤ r := by obtain ⟨j, h⟩ := rOdd; omega
        have pCo : p.Coprime 2 := Nat.coprime_two_right.mpr odd
        have bound : r ≤ 2 ^ k * r := by simpa using Nat.mul_le_mul_right r (Nat.one_le_pow k 2 (by decide))
        refine ⟨p ^ a, 2 ^ k * r, paBig, rBig.trans bound,
          ((pCo.pow_right k).mul_right (Nat.coprime_ordCompl prime mPos.ne')).pow_left a, ?_⟩
        calc
          n = 2 ^ k * m := fac.symm
          _ = p ^ a * (2 ^ k * r) := by rw [← refactor, Nat.mul_left_comm]

private theorem oddPrimePowerUnitTotient (p a : ℕ) (prime : p.Prime) (odd : Odd p)
    (aPos : 0 < a) :
    (p ^ a).totient = p ^ (a - 1) * (p - 1) ∧ (2 * p ^ a).totient = p ^ (a - 1) * (p - 1) := by
  have first := Nat.totient_prime_pow prime aPos
  exact ⟨first, (Nat.totient_two_mul_of_odd (odd.pow)).trans first⟩

private theorem oddPrimeMinusOneEven (p : ℕ) (odd : Odd p) : 2 ∣ p - 1 := by
  obtain ⟨k, hk⟩ := odd
  exact ⟨k, by omega⟩

private theorem repeatedOddPrimeTotientHasTwoPrimes (p a : ℕ) (prime : p.Prime)
    (odd : Odd p) (large : 2 ≤ a) : twoPrimeDivisors (p ^ (a - 1) * (p - 1)) := by
  have pNe : p ≠ 2 := by obtain ⟨j, h⟩ := odd; omega
  exact ⟨p, 2, prime, Nat.prime_two, pNe,
    (dvd_pow_self p (by omega : a - 1 ≠ 0)).trans (dvd_mul_right _ _),
    (oddPrimeMinusOneEven p odd).trans (dvd_mul_left _ _)⟩

private theorem oddPrimeMinusOneNoTwoPrimesIffPowerOfTwo (p : ℕ) (prime : p.Prime) (odd : Odd p) :
    ¬ twoPrimeDivisors (p - 1) ↔ ∃ j : ℕ, p - 1 = 2 ^ j := by
  constructor
  · intro no
    have h {q : ℕ} (pq : q.Prime) (dq : q ∣ p - 1) : q = 2 := by
      by_contra different
      exact no ⟨q, 2, pq, Nat.prime_two, different, dq, oddPrimeMinusOneEven p odd⟩
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by have := prime.two_le; omega) h⟩
  · rintro ⟨j, eq⟩ ⟨q, r, pq, pr, different, dq, dr⟩
    rw [eq] at dq dr
    exact different ((((Nat.dvd_prime Nat.prime_two).mp (pq.dvd_of_dvd_pow dq)).resolve_left pq.ne_one).trans
      (((Nat.dvd_prime Nat.prime_two).mp (pr.dvd_of_dvd_pow dr)).resolve_left pr.ne_one).symm)

def UnitSplittingException (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p j : ℕ, p.Prime ∧ Odd p ∧ p = 2 ^ j + 1 ∧ (n = p ∨ n = 2 * p)

-- Exercise 20, steps 2 and 3 together.
theorem unitsSplitExactlyOutsideFermatExceptions (n : ℕ) (pos : 0 < n) :
    SplitsIntoProperSubgroups ((ZMod n)ˣ) ↔ ¬ UnitSplittingException n := by
  let : NeZero n := ⟨pos.ne'⟩
  have finite : Finite (ZMod n)ˣ := inferInstance
  by_cases shape : admissiblePrimitiveRootModulus n
  · let : IsCyclic (ZMod n)ˣ := (cyclicUnitsCriterionByInvolutions n pos).mpr shape
    rw [cyclicSplitsIffTwoPrimes, unitsCardEquation]
    rcases shape with rfl | rfl | rfl | ⟨p, a, prime, odd, aPos, eq⟩
    · simp [UnitSplittingException, twoPrimeDivisors]
    · simp [UnitSplittingException, twoPrimeDivisors]
    · have no : ¬ twoPrimeDivisors 2 := by
        rintro ⟨q, r, pq, pr, ne, dq, dr⟩
        exact ne (((Nat.dvd_prime Nat.prime_two).mp dq).resolve_left pq.ne_one |>.trans
          (((Nat.dvd_prime Nat.prime_two).mp dr).resolve_left pr.ne_one).symm)
      simp [UnitSplittingException, show Nat.totient 4 = 2 by decide, no]
    · obtain ⟨phi₁, phi₂⟩ := oddPrimePowerUnitTotient p a prime odd aPos
      have phi : n.totient = p ^ (a - 1) * (p - 1) := by
        rcases eq with h | h
        · exact congrArg Nat.totient h |>.trans phi₁
        · exact congrArg Nat.totient h |>.trans phi₂
      rw [phi]
      have pBig : 3 ≤ p := by have := prime.two_le; obtain ⟨j, h⟩ := odd; omega
      have distinguish (q : ℕ) (qprime : q.Prime) (qodd : Odd q)
          (target : n = q ∨ n = 2 * q) : p = q ∧ a = 1 := by
        have paOdd : Odd (p ^ a) := odd.pow
        have impossible (z : ℕ) (hz : Odd z) : ¬ Odd (2 * z) := by
          intro h
          obtain ⟨j, eq⟩ := h
          omega
        have matchPow : p ^ a = q := by
          rcases eq with h | h <;> rcases target with t | t
          · exact h.symm.trans t
          · exact (impossible q qodd ((h.symm.trans t) ▸ paOdd)).elim
          · exact (impossible (p ^ a) paOdd ((t.symm.trans h) ▸ qodd)).elim
          · omega
        have pDiv : p ∣ q := matchPow ▸ dvd_pow_self p (by omega : a ≠ 0)
        have same := ((Nat.dvd_prime qprime).mp pDiv).resolve_left prime.ne_one
        refine ⟨same, ?_⟩
        have powerEq : p ^ a = p ^ 1 := by simpa only [pow_one, same] using matchPow
        exact (Nat.pow_right_injective prime.one_lt) powerEq
      have small : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
        have paBig : 3 ≤ p ^ a := pBig.trans (by simpa only [pow_one] using Nat.pow_le_pow_right prime.pos aPos)
        have paOdd : Odd (p ^ a) := odd.pow
        obtain ⟨j, hj⟩ := paOdd
        rcases eq with h | h <;> omega
      by_cases aOne : a = 1
      · rw [aOne, Nat.sub_self, pow_zero, one_mul]
        have equivalent : ¬ twoPrimeDivisors (p - 1) ↔ UnitSplittingException n := by
          refine (oddPrimeMinusOneNoTwoPrimesIffPowerOfTwo p prime odd).trans ?_
          constructor
          · rintro ⟨j, h⟩
            exact Or.inr (Or.inr (Or.inr ⟨p, j, prime, odd, by omega, by simpa only [aOne, pow_one] using eq⟩))
          · rintro (h | h | h | ⟨q, j, pq, oq, eqQ, candidate⟩)
            · exact (small.1 h).elim
            · exact (small.2.1 h).elim
            · exact (small.2.2 h).elim
            · have qp := (distinguish q pq oq candidate).1
              exact ⟨j, by omega⟩
        classical
        simpa only [not_not] using not_congr equivalent
      · have large : 2 ≤ a := by omega
        refine ⟨fun _ h => ?_, fun _ => repeatedOddPrimeTotientHasTwoPrimes p a prime odd large⟩
        rcases h with h | h | h | ⟨q, _, pq, oq, _, candidate⟩
        · exact small.1 h
        · exact small.2.1 h
        · exact small.2.2 h
        · exact aOne (distinguish q pq oq candidate).2
  · constructor
    · intro _ h
      apply shape
      rcases h with h | h | h | ⟨p, _, pq, oq, _, eq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨p, 1, pq, oq, by decide, by simpa only [pow_one] using eq⟩))
    · intro _
      rcases nonAdmissibleUnitModulusSplitCases n pos shape with ⟨k, large, eq⟩ | ⟨s, t, hs, ht, co, eq⟩
      · exact eq.symm ▸ unitTwoPowerSplitByReductionToFour k large
      · exact eq.symm ▸ unitSplitsByCoprimeModuli co hs ht

theorem unitExercise20SmallCases :
    (¬ SplitsIntoProperSubgroups ((ZMod 1)ˣ)) ∧ (¬ SplitsIntoProperSubgroups ((ZMod 2)ˣ)) ∧
    (¬ SplitsIntoProperSubgroups ((ZMod 3)ˣ)) ∧ (¬ SplitsIntoProperSubgroups ((ZMod 4)ˣ)) ∧
    (¬ SplitsIntoProperSubgroups ((ZMod 5)ˣ)) ∧ (¬ SplitsIntoProperSubgroups ((ZMod 6)ˣ)) ∧
    (¬ SplitsIntoProperSubgroups ((ZMod 10)ˣ)) ∧
    SplitsIntoProperSubgroups ((ZMod 7)ˣ) ∧ SplitsIntoProperSubgroups ((ZMod 8)ˣ) ∧
    SplitsIntoProperSubgroups ((ZMod 9)ˣ) ∧ SplitsIntoProperSubgroups ((ZMod 12)ˣ) ∧
    SplitsIntoProperSubgroups ((ZMod 15)ˣ) := by
  have fails (n : ℕ) (pos : 0 < n) (exception : UnitSplittingException n) :
      ¬ SplitsIntoProperSubgroups ((ZMod n)ˣ) := fun h =>
    (unitsSplitExactlyOutsideFermatExceptions n pos).mp h exception
  have cyclicSix (n : ℕ) [NeZero n] (cyclic : IsCyclic (ZMod n)ˣ) (card : n.totient = 6) :
      SplitsIntoProperSubgroups ((ZMod n)ˣ) := by
    let := cyclic
    apply cyclicSplitsByTwoPrimeDivisors
    rw [unitsCardEquation, card]
    exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by decide⟩
  refine ⟨fails 1 (by decide) (Or.inl rfl), fails 2 (by decide) (Or.inr (Or.inl rfl)),
    fails 3 (by decide) (Or.inr (Or.inr (Or.inr ⟨3, 1, Nat.prime_three, by decide, rfl, Or.inl rfl⟩))),
    fails 4 (by decide) (Or.inr (Or.inr (Or.inl rfl))),
    fails 5 (by decide) (Or.inr (Or.inr (Or.inr ⟨5, 2, by decide, by decide, rfl, Or.inl rfl⟩))),
    fails 6 (by decide) (Or.inr (Or.inr (Or.inr ⟨3, 1, Nat.prime_three, by decide, rfl, Or.inr rfl⟩))),
    fails 10 (by decide) (Or.inr (Or.inr (Or.inr ⟨5, 2, by decide, by decide, rfl, Or.inr rfl⟩))),
    cyclicSix 7 (ZMod.isCyclic_units_prime (by decide)) (by decide), ?_,
    cyclicSix 9 (ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) 2) (by decide),
    unitSplitsByCoprimeModuli (m := 3) (n := 4) (by decide) (by decide) (by decide),
    unitSplitsByCoprimeModuli (m := 3) (n := 5) (by decide) (by decide) (by decide)⟩
  exact unitTwoPowerSplitByReductionToFour 3 (by decide)

end UnitSplittings

end

section

section GeneralLinearScalarExamples

open Subgroup
open Matrix
open scoped Pointwise

abbrev InternalGL (n : ℕ) (F : Type*) [CommRing F] := GeneralLinearGroup (Fin n) F

def internalScalarGroup (n : ℕ) (F : Type*) [Field F] : Subgroup (InternalGL n F) :=
  (GeneralLinearGroup.scalar (Fin n) : Fˣ →* InternalGL n F).range

def internalSpecialLinearGroup (n : ℕ) (F : Type*) [Field F] : Subgroup (InternalGL n F) :=
  (GeneralLinearGroup.det : InternalGL n F →* Fˣ).ker

private theorem idpScalarInjective (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Function.Injective (GeneralLinearGroup.scalar (Fin n) : Fˣ →* InternalGL n F) := by
  intro a b h
  apply Units.ext
  have eq := congrArg (fun m : InternalGL n F => m (0 : Fin n) (0 : Fin n)) h
  simpa only [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply_eq] using eq

private theorem idpScalarDet (n : ℕ) (F : Type*) [Field F] (u : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) u) = u^n := by
  simpa only [Fintype.card_fin] using GeneralLinearGroup.det_scalar (n := Fin n) u

theorem internalScalarAndSpecialNormal (n : ℕ) (F : Type*) [Field F] :
    internalScalarGroup n F ≤ center (InternalGL n F) ∧
    (internalScalarGroup n F).Normal ∧ (internalSpecialLinearGroup n F).Normal := by
  have le : internalScalarGroup n F ≤ center (InternalGL n F) := by
    rintro g ⟨u,rfl⟩
    exact Subgroup.mem_center_iff.mpr (fun x => (GeneralLinearGroup.scalar_commute u x).symm)
  have sl : (internalSpecialLinearGroup n F).Normal := by
    unfold internalSpecialLinearGroup
    infer_instance
  refine ⟨le,⟨fun g hg x => ?_⟩,sl⟩
  have c := Subgroup.mem_center_iff.mp (le hg) x
  rwa [c,mul_assoc,mul_inv_cancel,mul_one]

local instance (n : ℕ) (F : Type*) [Field F] : (internalScalarGroup n F).Normal :=
  (internalScalarAndSpecialNormal n F).2.1
local instance (n : ℕ) (F : Type*) [Field F] : (internalSpecialLinearGroup n F).Normal :=
  (internalScalarAndSpecialNormal n F).2.2

theorem internalScalarIntersectionDescription (n : ℕ) (F : Type*) [Field F]
    (g : InternalGL n F) :
    g ∈ internalScalarGroup n F ⊓ internalSpecialLinearGroup n F ↔
      ∃ u : Fˣ, u^n=1 ∧ GeneralLinearGroup.scalar (Fin n) u=g := by
  constructor
  · rintro ⟨⟨u,rfl⟩,hm⟩
    have d := MonoidHom.mem_ker.mp hm
    rw [idpScalarDet] at d
    exact ⟨u,d,rfl⟩
  · rintro ⟨u,p,rfl⟩
    exact ⟨⟨u,rfl⟩,MonoidHom.mem_ker.mpr ((idpScalarDet n F u).trans p)⟩

theorem internalScalarProductDescription (n : ℕ) (F : Type*) [Field F] (g : InternalGL n F) :
    g ∈ ((internalScalarGroup n F : Set (InternalGL n F)) * ((internalSpecialLinearGroup n F : Set (InternalGL n F)))) ↔
      ∃ u : Fˣ, GeneralLinearGroup.det g=u^n := by
  constructor
  · intro hm
    obtain ⟨a,⟨u,rfl⟩,s,hs,rfl⟩ := Set.mem_mul.mp hm
    exact ⟨u,by rw [map_mul,idpScalarDet,MonoidHom.mem_ker.mp hs,mul_one]⟩
  · rintro ⟨u,p⟩
    let a := GeneralLinearGroup.scalar (Fin n) u
    let s := a⁻¹*g
    have hs : s ∈ internalSpecialLinearGroup n F := by
      apply MonoidHom.mem_ker.mpr
      change GeneralLinearGroup.det (a⁻¹*g) = 1
      rw [map_mul,map_inv,p,show GeneralLinearGroup.det a=u^n from idpScalarDet n F u,inv_mul_cancel]
    exact Set.mem_mul.mpr ⟨a,⟨u,rfl⟩,s,hs,by simp [s]⟩

theorem internalScalarProductCriterion (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    (internalScalarGroup n F ⊓ internalSpecialLinearGroup n F = ⊥ ↔
      Function.Injective (fun u : Fˣ => u^n)) ∧
    (((internalScalarGroup n F : Set (InternalGL n F)) * ((internalSpecialLinearGroup n F : Set (InternalGL n F)))) = Set.univ ↔
      Function.Surjective (fun u : Fˣ => u^n)) := by
  constructor
  · constructor
    · intro meet
      apply (MonoidHom.ker_eq_bot_iff (powMonoidHom n : Fˣ →* Fˣ)).mp
      ext u
      rw [MonoidHom.mem_ker,Subgroup.mem_bot]
      constructor
      · intro hu
        have hg := (internalScalarIntersectionDescription n F _).mpr ⟨u,hu,rfl⟩
        rw [meet,Subgroup.mem_bot] at hg
        apply idpScalarInjective n F
        exact hg.trans (map_one _).symm
      · rintro rfl
        exact map_one _
    · intro inj
      apply bot_unique
      intro g hg
      obtain ⟨u,hu,rfl⟩ := (internalScalarIntersectionDescription n F g).mp hg
      have u1 : u=1 := inj (hu.trans (one_pow n).symm)
      rw [u1,map_one]
      exact one_mem _
  · constructor
    · intro full y
      obtain ⟨g,eg⟩ := GeneralLinearGroup.det_surjective (n := Fin n) y
      have hg : g ∈ ((internalScalarGroup n F : Set (InternalGL n F)) * ((internalSpecialLinearGroup n F : Set (InternalGL n F)))) := by
        rw [full]
        trivial
      obtain ⟨u,eq⟩ := (internalScalarProductDescription n F g).mp hg
      exact ⟨u,eq.symm.trans eg⟩
    · intro onto
      apply Set.eq_univ_of_forall
      intro g
      obtain ⟨u,eq⟩ := onto (GeneralLinearGroup.det g)
      exact (internalScalarProductDescription n F g).mpr ⟨u,eq.symm⟩

noncomputable def internalScalarSpecialIso (n : ℕ) [NeZero n] (F : Type*) [Field F]
    (bij : Function.Bijective (fun u : Fˣ => u^n)) :
    (↥(internalScalarGroup n F) × ↥(internalSpecialLinearGroup n F)) ≃* InternalGL n F := by
  have meet := (internalScalarProductCriterion n F).1.mpr bij.1
  have prod := (internalScalarProductCriterion n F).2.mpr bij.2
  exact internalIsoByMultiplication _ _ meet prod

noncomputable def internalScalarEquivUnits (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fˣ ≃* internalScalarGroup n F := MonoidHom.ofInjective (idpScalarInjective n F)

theorem internalScalarSpecialDimensionOne :
    ∀ (F : Type*) [Field F], internalSpecialLinearGroup 1 F = ⊥ := by
  intro F _
  apply bot_unique
  intro g h
  apply Subgroup.mem_bot.mpr
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  have eq : GeneralLinearGroup.det g = 1 := MonoidHom.mem_ker.mp h
  have val := congrArg (fun u : Fˣ => u.val) eq
  change Matrix.det g.val = 1 at val
  change g.val 0 0 = (1 : Matrix (Fin 1) (Fin 1) F) 0 0
  rw [Matrix.one_apply_eq]
  exact (Matrix.det_fin_one _).symm.trans val

private theorem idpPositiveRealHasRoot (n : ℕ) (nonzero : n≠0) (x : ℝ) (positive : 0<x) :
    ∃ r : ℝ, 0<r ∧ r^n=x := by
  let r := x ^ (n : ℝ)⁻¹
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast nonzero
  refine ⟨r,Real.rpow_pos_of_pos positive _,?_⟩
  change (x ^ (n : ℝ)⁻¹)^n=x
  rw [← Real.rpow_natCast,← Real.rpow_mul positive.le,inv_mul_cancel₀ n0,Real.rpow_one]

private theorem idpOddRealPowers (n : ℕ) (odd : Odd n) :
    Function.Bijective (fun u : ℝˣ => u^n) := by
  have n0 : n ≠ 0 := by rintro rfl; norm_num at odd
  constructor
  · intro a b eq
    exact Units.ext (odd.strictMono_pow.injective (congrArg Units.val eq))
  · intro u
    rcases (lt_or_gt_of_ne u.ne_zero) with neg|pos
    · obtain ⟨r,rp,h⟩ := idpPositiveRealHasRoot n n0 (-u.val) (by linarith)
      refine ⟨Units.mk0 (-r) (by linarith),Units.ext ?_⟩
      change (-r)^n=u.val
      rw [odd.neg_pow,h,neg_neg]
    · obtain ⟨r,rp,h⟩ := idpPositiveRealHasRoot n n0 u.val pos
      exact ⟨Units.mk0 r rp.ne',Units.ext h⟩

noncomputable def internalRealOddScalarSpecialIso (n : ℕ) [NeZero n] (odd : Odd n) :
    (↥(internalScalarGroup n ℝ) × ↥(internalSpecialLinearGroup n ℝ)) ≃* InternalGL n ℝ :=
  internalScalarSpecialIso n ℝ (idpOddRealPowers n odd)

theorem internalRealEvenScalarDeterminantPositive (n : ℕ) [NeZero n] (even : Even n)
    (g : InternalGL n ℝ) :
    g ∈ ((internalScalarGroup n ℝ : Set (InternalGL n ℝ)) * ((internalSpecialLinearGroup n ℝ : Set (InternalGL n ℝ)))) ↔
      0 < (GeneralLinearGroup.det g : ℝ) := by
  rw [internalScalarProductDescription]
  constructor
  · rintro ⟨u,eq⟩
    rw [eq]
    change 0<u.val^n
    exact even.pow_pos u.ne_zero
  · intro pos
    obtain ⟨r,rp,hr⟩ := idpPositiveRealHasRoot n (NeZero.ne n) (GeneralLinearGroup.det g : ℝ) pos
    exact ⟨Units.mk0 r rp.ne',(Units.ext hr).symm⟩

theorem internalRealEvenScalarIntersection (n : ℕ) [NeZero n] (even : Even n) (g : InternalGL n ℝ) :
    g ∈ internalScalarGroup n ℝ ⊓ internalSpecialLinearGroup n ℝ ↔
      g=1 ∨ g=GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ) := by
  rw [internalScalarIntersectionDescription]
  constructor
  · rintro ⟨u,p,rfl⟩
    have normPow : |u.val|^n=1 := by
      have eq : u.val^n=1 := congrArg Units.val p
      rw [← abs_pow,eq,abs_one]
    have abs : |u.val|=1 :=
      (pow_left_inj₀ (abs_nonneg _) zero_le_one (NeZero.ne n)).mp (normPow.trans (one_pow n).symm)
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp abs with e|e
    · exact .inl (by rw [show u=(1:ℝˣ) from Units.ext e,map_one])
    · exact .inr (by rw [show u=(-1:ℝˣ) from Units.ext e])
  · rintro (rfl|rfl)
    · exact ⟨1,one_pow _,map_one _⟩
    · exact ⟨-1,even.neg_one_pow,rfl⟩

end GeneralLinearScalarExamples

end

section

section MatrixScalarFieldCases

open Matrix Subgroup
open scoped Pointwise
open Arche.Lessons.Products.DirectProduct

theorem internalComplexScalarPowers (n : ℕ) [NeZero n] :
    Function.Surjective (fun u : ℂˣ => u^n) ∧
    Nat.card (powMonoidHom n : ℂˣ →* ℂˣ).ker = n := by
  constructor
  · intro u
    obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq u.val (NeZero.pos n)
    have nz : z≠0 := by
      intro eq
      rw [eq,zero_pow (NeZero.ne n)] at h
      exact u.ne_zero h.symm
    exact ⟨Units.mk0 z nz,Units.ext h⟩
  · have eq : (powMonoidHom n : ℂˣ →* ℂˣ).ker = rootsOfUnity n ℂ := by
      ext u
      rw [MonoidHom.mem_ker, mem_rootsOfUnity]
      rfl
    rw [eq,Complex.card_rootsOfUnity]

theorem internalComplexScalarFactorsFail (n : ℕ) [NeZero n] (large : 2≤n) :
    (internalScalarGroup n ℂ : Set (InternalGL n ℂ)) *
      (internalSpecialLinearGroup n ℂ : Set (InternalGL n ℂ)) = Set.univ ∧
    internalScalarGroup n ℂ ⊓ internalSpecialLinearGroup n ℂ ≠ ⊥ := by
  obtain ⟨onto,card⟩ := internalComplexScalarPowers n
  refine ⟨(internalScalarProductCriterion n ℂ).2.mpr onto,?_⟩
  intro meet
  have inj := (internalScalarProductCriterion n ℂ).1.mp meet
  have bot := (MonoidHom.ker_eq_bot_iff (powMonoidHom n : ℂˣ →* ℂˣ)).mpr inj
  rw [bot,Subgroup.card_bot] at card
  omega

private theorem idpRationalTwoNotNthPower (n : ℕ) (large : 2≤n) (x : ℚ) :
    x^n ≠ 2 := by
  intro power
  have d0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  rw [← Rat.num_div_den x, div_pow, div_eq_iff (pow_ne_zero _ d0)] at power
  have intEq : x.num^n = (2 : ℤ)*(x.den : ℤ)^n := by exact_mod_cast power
  have eq : x.num.natAbs^n = 2*x.den^n := by
    have d := congrArg Int.natAbs intEq
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,show (2 : ℤ).natAbs = 2 from rfl] using d
  have a2 : 2 ∣ x.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨x.den^n,eq⟩
  have an : 2^n ∣ x.num.natAbs^n := pow_dvd_pow_of_dvd a2 _
  have four : (4 : ℕ) ∣ x.num.natAbs^n := (pow_dvd_pow 2 large).trans an
  rw [eq] at four
  obtain ⟨k,hk⟩ := four
  have two : 2 ∣ x.den^n := ⟨k,by omega⟩
  have b2 : 2 ∣ x.den := Nat.prime_two.dvd_of_dvd_pow two
  have d := Nat.dvd_gcd a2 b2
  rw [x.reduced] at d
  exact (by decide : ¬ (2:ℕ) ∣ 1) d

theorem internalRationalScalarProductProper (n : ℕ) [NeZero n] (large : 2≤n) :
    (internalScalarGroup n ℚ : Set (InternalGL n ℚ)) *
      (internalSpecialLinearGroup n ℚ : Set (InternalGL n ℚ)) ≠ Set.univ := by
  intro all
  have h := (internalScalarProductCriterion n ℚ).2.mp all
  obtain ⟨u,eq⟩ := h (Units.mk0 (2:ℚ) (by norm_num))
  exact idpRationalTwoNotNthPower n large u.val (congrArg Units.val eq)

private noncomputable def idpRealSign : ℝˣ →* DirectProductC2 where
  toFun x := if 0 < x.val then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := ite_eq_left (by change 0<(1:ℝ); norm_num)
  map_mul' x y := by
    have other : (Multiplicative.ofAdd (1:ZMod 2) : DirectProductC2)*
      Multiplicative.ofAdd (1:ZMod 2)=1 := by decide
    rcases (lt_or_gt_of_ne x.ne_zero) with xn|xp <;> rcases (lt_or_gt_of_ne y.ne_zero) with yn|yp
    · simp only [Units.val_mul,ite_eq_left (mul_pos_of_neg_of_neg xn yn),
        ite_eq_right xn.not_gt,ite_eq_right yn.not_gt,other]
    · simp only [Units.val_mul,ite_eq_right (mul_neg_of_neg_of_pos xn yp).not_gt,
        ite_eq_right xn.not_gt,ite_eq_left yp,mul_one]
    · simp only [Units.val_mul,ite_eq_right (mul_neg_of_pos_of_neg xp yn).not_gt,
        ite_eq_left xp,ite_eq_right yn.not_gt,one_mul]
    · simp only [Units.val_mul,ite_eq_left (mul_pos xp yp),ite_eq_left xp,ite_eq_left yp,mul_one]

private theorem idpRealSignOnto : Function.Surjective idpRealSign := by
  intro t
  rcases (by decide : ∀ t : DirectProductC2, t=1 ∨ t=Multiplicative.ofAdd (1:ZMod 2)) t with rfl|e
  · exact ⟨1,idpRealSign.map_one⟩
  · exact ⟨Units.mk0 (-1:ℝ) (by norm_num), (ite_eq_right (by change ¬ 0 < (-1:ℝ); norm_num)).trans e.symm⟩

noncomputable def internalRealPositiveDeterminant (n : ℕ) : Subgroup (InternalGL n ℝ) :=
  (idpRealSign.comp GeneralLinearGroup.det).ker

theorem internalRealEvenProductHasIndexTwo (n : ℕ) [NeZero n] (even : Even n) :
    (internalRealPositiveDeterminant n : Set (InternalGL n ℝ)) =
      (internalScalarGroup n ℝ : Set (InternalGL n ℝ)) *
      (internalSpecialLinearGroup n ℝ : Set (InternalGL n ℝ)) ∧
    (internalRealPositiveDeterminant n).index=2 := by
  constructor
  · ext g
    change g ∈ internalRealPositiveDeterminant n ↔ _
    rw [internalRealEvenScalarDeterminantPositive _ even]
    change (idpRealSign (GeneralLinearGroup.det g)=1) ↔ _
    by_cases h : 0 < (GeneralLinearGroup.det g : ℝ)
    · rw [show idpRealSign (GeneralLinearGroup.det g)=1 from ite_eq_left h]
      exact iff_of_true rfl h
    · have eq : idpRealSign (GeneralLinearGroup.det g) = Multiplicative.ofAdd (1:ZMod 2) := ite_eq_right h
      rw [eq]
      exact iff_of_false (by decide) h
  · have onto : Function.Surjective
        (idpRealSign.comp (GeneralLinearGroup.det : InternalGL n ℝ →* ℝˣ)) :=
      idpRealSignOnto.comp (GeneralLinearGroup.det_surjective (n:=Fin n))
    rw [internalRealPositiveDeterminant,Subgroup.index_ker,
      MonoidHom.range_eq_top_of_surjective _ onto]
    exact Subgroup.card_top.trans (Nat.card_zmod 2)

theorem internalFiniteScalarPowers (n : ℕ) (F : Type*) [Field F] [Finite F] :
    Function.Bijective (fun u : Fˣ => u^n) ↔ Nat.Coprime n (Nat.card F-1) := by
  have roots : Nat.card (powMonoidHom n : Fˣ →* Fˣ).ker = (Nat.card F-1).gcd n := by
    rw [IsCyclic.card_powMonoidHom_ker,Nat.card_units]
  refine ⟨fun bi => ?_,fun cop => ?_⟩
  · rw [(MonoidHom.ker_eq_bot_iff _).mpr bi.1,Subgroup.card_bot] at roots
    exact (Nat.coprime_comm.mp roots.symm)
  · have inj : Function.Injective (powMonoidHom n : Fˣ →* Fˣ) :=
      (MonoidHom.ker_eq_bot_iff _).mp ((Subgroup.eq_bot_iff_card _).mpr (roots.trans cop.symm))
    exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

def internalScalarSpecialProduct (n : ℕ) (F : Type*) [Field F] : Subgroup (InternalGL n F) :=
  ((powMonoidHom n : Fˣ →* Fˣ).range).comap GeneralLinearGroup.det

theorem internalFiniteScalarProductSize (n : ℕ) [NeZero n] (F : Type*) [Field F] [Finite F] :
    (internalScalarSpecialProduct n F : Set (InternalGL n F)) =
      (internalScalarGroup n F : Set (InternalGL n F)) *
      (internalSpecialLinearGroup n F : Set (InternalGL n F)) ∧
    Nat.card (internalScalarSpecialProduct n F) =
      Nat.card (InternalGL n F) / Nat.gcd n (Nat.card F-1) := by
  constructor
  · ext x
    rw [internalScalarProductDescription]
    exact exists_congr fun u => eq_comm
  · have index : (internalScalarSpecialProduct n F).index = Nat.gcd n (Nat.card F-1) := by
      rw [internalScalarSpecialProduct,Subgroup.index_comap_of_surjective _
        (GeneralLinearGroup.det_surjective (n:=Fin n)),IsCyclic.index_powMonoidHom_range,
        Nat.card_units,Nat.gcd_comm]
    have num := (internalScalarSpecialProduct n F).card_mul_index
    rw [index] at num
    have pos : 0 < Nat.gcd n (Nat.card F-1) := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
    exact (Nat.mul_div_cancel _ pos).symm.trans (congrArg (fun m => m / Nat.gcd n (Nat.card F-1)) num)

theorem internalFiniteNamedScalarExamples :
    Function.Bijective (fun u : (GaloisField 2 2)ˣ => u^2) ∧
    Function.Bijective (fun u : (ZMod 5)ˣ => u^3) ∧
    ¬ Function.Bijective (fun u : (ZMod 3)ˣ => u^2) ∧
    GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) ∈
      internalScalarGroup 2 (ZMod 3) ⊓ internalSpecialLinearGroup 2 (ZMod 3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_,?_,?_,(internalScalarIntersectionDescription 2 (ZMod 3) _).mpr ⟨-1,by decide,rfl⟩⟩
  · rw [internalFiniteScalarPowers,GaloisField.card 2 2 (by decide : (2:ℕ) ≠ 0)]
    decide
  · rw [internalFiniteScalarPowers,Nat.card_zmod]
    decide
  · rw [internalFiniteScalarPowers,Nat.card_zmod]
    decide

end MatrixScalarFieldCases

end

section

section SmallInternalProductOpenings

open Finset Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.DirectProduct

private def idpFiniteCarrier {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,one⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)

private theorem idpCarrierCard {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (idpFiniteCarrier S one div) = S.card := Nat.card_eq_finsetCard S

private theorem idpCarrierProduct {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H K : Subgroup G) (S T : Finset G) (A : (H : Set G)=S) (B : (K : Set G)=T)
    (product : S*T=Finset.univ) : (H : Set G) * (K : Set G) = Set.univ := by
  rw [A,B,← Finset.coe_mul,product,Finset.coe_univ]

private theorem idpCarrierMeet {G : Type*} [Group G] [DecidableEq G]
    (H K : Subgroup G) (S T : Finset G) (A : (H : Set G)=S) (B : (K : Set G)=T)
    (intersection : S∩T={1}) : H⊓K=⊥ := by
  ext x
  change x ∈ (H : Set G) ∧ x ∈ (K : Set G) ↔ x ∈ ⊥
  rw [A,B,Finset.mem_coe,Finset.mem_coe,← Finset.mem_inter,intersection,Finset.mem_singleton,
    Subgroup.mem_bot]

private theorem idpIndexTwoOfCard {G : Type*} [Group G] (H : Subgroup G) (k : ℕ)
    (hc : Nat.card H=k) (gcard : Nat.card G=k*2) (pos : 0<k) : H.index=2 := by
  have eq := H.card_mul_index
  rw [hc,gcard] at eq
  exact Nat.eq_of_mul_eq_mul_left pos eq

private theorem idpFiniteCyclicCarrier {G : Type*} [Group G] [Finite G] (g : G) (H : Subgroup G)
    (inH : g ∈ H) (size : Nat.card H=orderOf g) : zpowers g=H := by
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr inH)
  rw [Nat.card_zpowers,size]

private abbrev IdpC (n : ℕ) := Multiplicative (ZMod n)
private abbrev idpCg (n : ℕ) := automorphismsCyclicGenerator n
private abbrev IdpC6 := IdpC 6
private def idpC6H : Finset IdpC6 := {1,idpCg 6^3}
private def idpC6K : Finset IdpC6 := {1,idpCg 6^2,idpCg 6^4}
def internalOpeningCyclicTwo : Subgroup IdpC6 := idpFiniteCarrier idpC6H (by decide) (by decide)
def internalOpeningCyclicThree : Subgroup IdpC6 := idpFiniteCarrier idpC6K (by decide) (by decide)

theorem internalOpeningC6NamedProducts :
    List.ofFn (fun i : Fin 6 => (idpCg 6^(([0,0,0,3,3,3] : List ℕ).get i)) *
      idpCg 6^(([0,2,4,0,2,4] : List ℕ).get i)) =
      [1,idpCg 6^2,idpCg 6^4,idpCg 6^3,idpCg 6^5,idpCg 6] ∧
    (internalOpeningCyclicTwo : Set IdpC6) * (internalOpeningCyclicThree : Set IdpC6) = Set.univ ∧
    internalOpeningCyclicTwo ⊓ internalOpeningCyclicThree=⊥ ∧
    Nat.card internalOpeningCyclicTwo=2 ∧ Nat.card internalOpeningCyclicThree=3 ∧
    zpowers (idpCg 6^3)=internalOpeningCyclicTwo ∧ zpowers (idpCg 6^2)=internalOpeningCyclicThree := by
  have h : Nat.card internalOpeningCyclicTwo=2 := (idpCarrierCard _ _).trans (by decide)
  have k : Nat.card internalOpeningCyclicThree=3 := (idpCarrierCard _ _).trans (by decide)
  have o : orderOf (idpCg 6)=6 := ZMod.addOrderOf_one _
  refine ⟨by decide,idpCarrierProduct _ _ _ _ rfl rfl (by decide),
    idpCarrierMeet _ _ _ _ rfl rfl (by decide),h,k,?_ ,?_⟩
  · apply idpFiniteCyclicCarrier _ _
      (show idpCg 6^3 ∈ idpC6H by decide)
    rw [h,orderOf_pow,o]
    decide
  · apply idpFiniteCyclicCarrier _ _
      (show idpCg 6^2 ∈ idpC6K by decide)
    rw [k,orderOf_pow,o]
    decide

noncomputable def internalOpeningC6Multiplication :
    internalOpeningCyclicTwo × internalOpeningCyclicThree ≃* IdpC6 :=
  internalIsoByMultiplication _ _ internalOpeningC6NamedProducts.2.2.1 internalOpeningC6NamedProducts.2.1

theorem internalOpeningC6MultiplicationByWrittenFactors
    (h : internalOpeningCyclicTwo) (k : internalOpeningCyclicThree) :
    internalOpeningC6Multiplication (h,k) = h.val*k.val := rfl

noncomputable def internalOpeningC6IsoC2C3 : IdpC6 ≃* (IdpC 2 × IdpC 3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a : internalOpeningCyclicTwo ≃* IdpC 2 :=
    mulEquivOfPrimeCardEq internalOpeningC6NamedProducts.2.2.2.1 (Nat.card_zmod 2)
  let b : internalOpeningCyclicThree ≃* IdpC 3 :=
    mulEquivOfPrimeCardEq internalOpeningC6NamedProducts.2.2.2.2.1 (Nat.card_zmod 3)
  exact internalOpeningC6Multiplication.symm.trans (a.prodCongr b)

private abbrev IdpS3 := DirectProductS3
private abbrev idpST := automorphismsS3t12
private abbrev idpSC := automorphismsS3cycle
private abbrev idpST13 := automorphismsS3t13
private abbrev idpST23 := automorphismsS3t23
private def idpS3H : Finset IdpS3 := {1,idpSC,idpSC⁻¹}
private def idpS3K : Finset IdpS3 := {1,idpST}
def internalOpeningAlternating : Subgroup IdpS3 := idpFiniteCarrier idpS3H (by decide) (by decide)
def internalOpeningTransposition : Subgroup IdpS3 := idpFiniteCarrier idpS3K (by decide) (by decide)

private theorem idpS3Card : Nat.card IdpS3=6 := Nat.card_eq_fintype_card.trans (by decide)
private theorem idpS3HCard : Nat.card internalOpeningAlternating=3 :=
  (idpCarrierCard _ _).trans (by decide)
private theorem idpS3KCard : Nat.card internalOpeningTransposition=2 :=
  (idpCarrierCard _ _).trans (by decide)

theorem internalOpeningS3NamedProducts :
    List.ofFn (fun i : Fin 6 =>
      (![1,1,idpSC,idpSC,idpSC⁻¹,idpSC⁻¹] i) * (![1,idpST,1,idpST,1,idpST] i)) =
      [1,idpST,idpSC,idpST13,idpSC⁻¹,idpST23] ∧
    (internalOpeningAlternating : Set IdpS3) * (internalOpeningTransposition : Set IdpS3) = Set.univ ∧
    internalOpeningAlternating ⊓ internalOpeningTransposition = ⊥ ∧
    internalOpeningAlternating.index=2 ∧ internalOpeningAlternating.Normal ∧
    ¬ internalOpeningTransposition.Normal ∧
    idpSC*idpST=idpST13 ∧ idpST*idpSC=idpST23 ∧
    idpSC*idpST*idpSC⁻¹=idpST23 := by
  have ind := idpIndexTwoOfCard _ 3 idpS3HCard idpS3Card (by decide)
  refine ⟨by decide,idpCarrierProduct _ _ _ _ rfl rfl (by decide),
    idpCarrierMeet _ _ _ _ rfl rfl (by decide),ind,normal_of_index_eq_two ind,?_,by decide,by decide,by decide⟩
  intro hn
  exact (by decide : idpSC*idpST*idpSC⁻¹ ∉ idpS3K)
    (hn.conj_mem idpST (show idpST ∈ idpS3K by decide) idpSC)

theorem internalOpeningS3MultiplicationOnlySetBijection :
    Function.Bijective (fun p : internalOpeningAlternating × internalOpeningTransposition =>
      p.1.val*p.2.val) ∧
    (¬ ∃ f : internalOpeningAlternating × internalOpeningTransposition →* IdpS3,
      ∀ p, f p=p.1.val*p.2.val) ∧
    ¬ Nonempty (IdpS3 ≃* (IdpC 3 × IdpC 2)) := by
  have normals := internalOpeningS3NamedProducts
  refine ⟨⟨(uniqueRepresentationIffTrivialMeet _ _).mpr normals.2.2.1,
      (multiplyFactorsOntoIffProduct _ _).mpr normals.2.1⟩, ?_, directProductS3Indecomposable⟩
  intro ⟨f,formula⟩
  let a : internalOpeningAlternating × internalOpeningTransposition :=
    (⟨idpSC,show idpSC ∈ idpS3H by decide⟩,1)
  let b : internalOpeningAlternating × internalOpeningTransposition :=
    (1,⟨idpST,show idpST ∈ idpS3K by decide⟩)
  have commute : a*b=b*a := Prod.ext (by change _ * 1 = 1 * _; simp)
    (by change 1 * _ = _ * 1; simp)
  have eq := congrArg f commute
  rw [map_mul,map_mul,formula a,formula b] at eq
  change (idpSC*1)*(1*idpST) = (1*idpST)*(idpSC*1) at eq
  simp only [one_mul,mul_one] at eq
  exact (by decide : idpSC*idpST≠idpST*idpSC) eq

private theorem idpFiniteCoprimeByCard {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (coprime : Nat.Coprime (Nat.card H) (Nat.card K))
    (size : Nat.card H * Nat.card K = Nat.card G) :
    H ⊓ K=⊥ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have mk : Nat.card (H⊓K : Subgroup G) ∣ Nat.card H := card_dvd_of_le inf_le_left
  have nk : Nat.card (H⊓K : Subgroup G) ∣ Nat.card K := card_dvd_of_le inf_le_right
  have one := Nat.dvd_gcd mk nk
  rw [coprime] at one
  have meet : H⊓K=⊥ := (Subgroup.eq_bot_iff_card _).mpr (Nat.dvd_one.mp one)
  let f (z : H×K) := z.1.val*z.2.val
  have inj := (uniqueRepresentationIffTrivialMeet H K).mpr meet
  have bf := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,(Nat.card_prod _ _).trans size⟩
  exact ⟨meet,(multiplyFactorsOntoIffProduct H K).mp bf.2⟩

private def idpCSub (n d : ℕ) : Subgroup (IdpC n) := zpowers ((idpCg n)^d)
private theorem idpCSubCard (n d : ℕ) [NeZero n] : Nat.card (idpCSub n d)=n/(n.gcd d) := by
  have g : orderOf (idpCg n)=n := ZMod.addOrderOf_one n
  rw [idpCSub,Nat.card_zpowers,orderOf_pow,g]

theorem internalCyclicCoprimeNamedFactors (m n : ℕ) (mp : 0 < m) (np : 0 < n) (coprime : Nat.Coprime m n) :
    Nat.card (idpCSub (m*n) n)=m ∧ Nat.card (idpCSub (m*n) m)=n ∧
    idpCSub (m*n) n ⊓ idpCSub (m*n) m=⊥ ∧
    (idpCSub (m*n) n : Set (IdpC (m*n))) * (idpCSub (m*n) m : Set (IdpC (m*n))) = Set.univ := by
  let _ : NeZero (m*n) := ⟨Nat.mul_ne_zero mp.ne' np.ne'⟩
  have a : Nat.card (idpCSub (m*n) n)=m := by
    rw [idpCSubCard,Nat.gcd_eq_right (dvd_mul_left n m),Nat.mul_div_cancel _ np]
  have b : Nat.card (idpCSub (m*n) m)=n := by
    rw [idpCSubCard,Nat.gcd_eq_right (dvd_mul_right m n),Nat.mul_comm m n,Nat.mul_div_cancel _ mp]
  exact ⟨a,b,idpFiniteCoprimeByCard _ _ (by rw [a,b]; exact coprime)
    (by rw [a,b]; exact (Nat.card_zmod (m*n)).symm)⟩

theorem internalCyclicTwelveAdditiveInside :
    Function.Bijective (fun x : Fin 3 × Fin 4 => (4*x.1.val+3*x.2.val : ZMod 12)) := by decide

end SmallInternalProductOpenings

end

section

section SmallInternalDihedralExamples

open Finset Subgroup
open scoped Pointwise
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev IdpD6 := DihedralGroup 6
private def idpD6r : IdpD6 := DihedralGroup.r 1
private def idpD6s : IdpD6 := DihedralGroup.sr 0
private def idpD6H : Finset IdpD6 := {1,idpD6r^3}
private def idpD6K : Finset IdpD6 := {1,idpD6r^2,idpD6r^4,idpD6s,idpD6r^2*idpD6s,idpD6r^4*idpD6s}
def internalHexagonCentralFactor : Subgroup IdpD6 := idpFiniteCarrier idpD6H (by decide) (by decide)
def internalHexagonTriangleFactor : Subgroup IdpD6 := idpFiniteCarrier idpD6K (by decide) (by decide)

theorem internalHexagonCentreAndTriangleProducts :
    center IdpD6=internalHexagonCentralFactor ∧
    closure ({idpD6r^2,idpD6s} : Set IdpD6)=internalHexagonTriangleFactor ∧
    (internalHexagonTriangleFactor : Set IdpD6) * (internalHexagonCentralFactor : Set IdpD6) = Set.univ ∧
    (internalHexagonCentralFactor : Set IdpD6) * (internalHexagonTriangleFactor : Set IdpD6) = Set.univ ∧
    internalHexagonCentralFactor ⊓ internalHexagonTriangleFactor=⊥ ∧
    Nat.card internalHexagonCentralFactor=2 ∧ Nat.card internalHexagonTriangleFactor=6 ∧
    internalHexagonTriangleFactor.index=2 ∧ idpD6r^3 ∉ internalHexagonTriangleFactor := by
  have h : Nat.card internalHexagonCentralFactor=2 := (idpCarrierCard _ _).trans (by decide)
  have k : Nat.card internalHexagonTriangleFactor=6 := (idpCarrierCard _ _).trans (by decide)
  have ix := idpIndexTwoOfCard _ 6 k (show Nat.card IdpD6=12 from DihedralGroup.nat_card) (by decide)
  refine ⟨?_,?_,idpCarrierProduct _ _ _ _ rfl rfl (by decide),
    idpCarrierProduct _ _ _ _ rfl rfl (by decide),idpCarrierMeet _ _ _ _ rfl rfl (by decide),h,k,ix,
    (show idpD6r^3 ∉ idpD6K by decide)⟩
  · ext x
    rw [Subgroup.mem_center_iff]
    exact (by decide : ∀ x : IdpD6, (∀ a : IdpD6, a*x=x*a) ↔ x ∈ idpD6H) x
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      exact fun _ h => by
        rcases Set.mem_insert_iff.mp h with e|e
        · exact e.symm ▸ (show idpD6r^2 ∈ idpD6K by decide)
        · exact (Set.mem_singleton_iff.mp e).symm ▸ (show idpD6s ∈ idpD6K by decide)
    · intro x hx
      let F := closure ({idpD6r^2,idpD6s} : Set IdpD6)
      have r : idpD6r^2 ∈ F := subset_closure (by simp)
      have s : idpD6s ∈ F := subset_closure (by simp)
      obtain ⟨i,e⟩ := (by decide : ∀ x : IdpD6, x ∈ idpD6K → ∃ i : Fin 3,
        (idpD6r^2)^i.val=x ∨ (idpD6r^2)^i.val*idpD6s=x) x hx
      rcases e with eq|eq
      · exact eq ▸ F.pow_mem r i.val
      · exact eq ▸ F.mul_mem (F.pow_mem r i.val) s

theorem internalHexagonWrittenReflectionRules :
    orderOf idpD6r=6 ∧ orderOf idpD6s=2 ∧
    idpD6s*idpD6r*idpD6s⁻¹=idpD6r⁻¹ ∧
    idpD6s*(idpD6r^3)*idpD6s⁻¹=idpD6r^3 ∧
    idpD6s*idpD6r^2*idpD6s⁻¹=(idpD6r^2)⁻¹ ∧
    idpD6s*idpD6r^2=idpD6r^4*idpD6s ∧ idpD6s*idpD6r^2 ≠ idpD6r^2*idpD6s ∧
    ∀ i j : Fin 6,
      idpD6r*(idpD6r^i.val*idpD6s)*idpD6r⁻¹=idpD6r^(i.val+2)*idpD6s ∧
      (idpD6r^i.val*idpD6s)*(idpD6r^j.val*idpD6s)
        = idpD6r^((i.val : ℤ)-(j.val : ℤ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨DihedralGroup.orderOf_r_one,orderOf_eq_prime (by decide) (by decide),
    by decide,by decide,by decide,by decide,by decide,by decide⟩

private theorem idpD6TriangleParity (x : IdpD6) :
    x ∈ internalHexagonTriangleFactor ↔ directProductHexagonTriangle x=0 :=
  (by decide : ∀ x : IdpD6, x ∈ idpD6K ↔ directProductHexagonTriangle x=0) x

noncomputable def internalHexagonEvenTriangleIsoS3 :
    internalHexagonTriangleFactor ≃* IdpS3 := by
  let f := (MonoidHom.fst DirectProductS3 DirectProductC2).comp
      (directProductHexagonIso.toMonoidHom.comp internalHexagonTriangleFactor.subtype)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply directProductHexagonIso.injective
    refine Prod.ext he ?_
    have a : directProductHexagonTriangle x.val=0 := (idpD6TriangleParity _).mp x.property
    have b : directProductHexagonTriangle y.val=0 := (idpD6TriangleParity _).mp y.property
    change directProductHexagonTriangle x.val=directProductHexagonTriangle y.val
    exact a.trans b.symm
  have d : Nat.card internalHexagonTriangleFactor = Nat.card IdpS3 :=
    internalHexagonCentreAndTriangleProducts.2.2.2.2.2.2.1.trans idpS3Card.symm
  exact MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,d⟩)

theorem internalHexagonOppositeChoiceOfReflection :
    directProductHexagonTriangle idpD6s=0 ∧
    directProductHexagonTriangle (idpD6r*idpD6s)=1 ∧
    closure ({idpD6r^2,idpD6r*idpD6s} : Set IdpD6) ≠ internalHexagonTriangleFactor ∧
    closure ({idpD6r^2,idpD6r*(idpD6r*idpD6s)} : Set IdpD6) = internalHexagonTriangleFactor := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro e
    have mem : idpD6r*idpD6s ∈ closure ({idpD6r^2,idpD6r*idpD6s} : Set IdpD6) :=
      subset_closure (by simp)
    rw [e] at mem
    exact (by decide : idpD6r*idpD6s ∉ idpD6K) mem
  · have eq : idpD6r*(idpD6r*idpD6s) = idpD6r^2*idpD6s := by decide
    rw [eq]
    apply le_antisymm
    · exact (Subgroup.closure_le _).mpr (by
        intro x hx
        have test := (by decide : ∀ x : IdpD6, x=idpD6r^2 ∨ x=idpD6r^2*idpD6s → x ∈ idpD6K)
        apply test
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx)
    · rw [← internalHexagonCentreAndTriangleProducts.2.1]
      apply (Subgroup.closure_le _).mpr
      intro x hx
      let L := closure ({idpD6r^2,idpD6r^2*idpD6s} : Set IdpD6)
      have a : idpD6r^2 ∈ L := subset_closure (by simp)
      have b : idpD6r^2*idpD6s ∈ L := subset_closure (by simp)
      have s := L.mul_mem (L.inv_mem a) b
      rw [inv_mul_cancel_left] at s
      rcases Set.mem_insert_iff.mp hx with e|e
      · exact e.symm ▸ a
      · exact (Set.mem_singleton_iff.mp e).symm ▸ s

noncomputable def internalHexagonSplitsByNamedFactors : IdpD6 ≃* (IdpC 2 × IdpS3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c := internalHexagonCentreAndTriangleProducts
  have nH : internalHexagonCentralFactor.Normal := by rw [← c.1]; infer_instance
  let _ := nH
  let _ := normal_of_index_eq_two c.2.2.2.2.2.2.2.1
  let split := internalIsoByMultiplication _ _ c.2.2.2.2.1 c.2.2.2.1
  let e : internalHexagonCentralFactor ≃* IdpC 2 :=
    mulEquivOfPrimeCardEq c.2.2.2.2.2.1 (Nat.card_zmod 2)
  exact split.symm.trans (e.prodCongr internalHexagonEvenTriangleIsoS3)

private theorem idpNormalTwoCentral {G : Type*} [Group G] (H : Subgroup G) (hn : H.Normal)
    (two : Nat.card H=2) : H ≤ center G := by
  intro x hx
  by_cases e : x=1
  · exact e.symm ▸ one_mem _
  have subNot : (⟨x,hx⟩ : H) ≠ 1 := fun h => e (congrArg Subtype.val h)
  have dvd := orderOf_dvd_natCard (⟨x,hx⟩ : H)
  rw [two] at dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one|twoOrder
  · exact (subNot (orderOf_eq_one_iff.mp one)).elim
  · have ord : orderOf x=2 :=
      (orderOf_injective H.subtype Subtype.coe_injective (⟨x,hx⟩ : H)).trans twoOrder
    let _ : Finite H := (Nat.card_pos_iff.mp (by rw [two]; decide : 0 < Nat.card H)).2
    have span : zpowers x=H := by
      apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx)
      rw [Nat.card_zpowers,ord,two]
    apply Subgroup.mem_center_iff.mpr
    intro g
    have gy := hn.conj_mem x hx g
    rw [← span] at gy
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp gy
    rw [← zpow_mod_orderOf,ord] at hi
    change x^(i%(2:ℤ))=g*x*g⁻¹ at hi
    have possibilities : i%2=0 ∨ i%2=1 := by omega
    rcases possibilities with zero|one
    · have h : 1=g*x*g⁻¹ := by simpa only [zero,zpow_zero] using hi
      have q := congrArg (fun y : G => g⁻¹*y*g) h
      exact (e (by simpa [mul_assoc] using q.symm)).elim
    · have h : x=g*x*g⁻¹ := by simpa only [one,zpow_one] using hi
      have q := congrArg (fun y : G => y*g) h.symm
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using q

private abbrev IdpD4 := AutomorphismsD4
private abbrev idpD4r := automorphismsD4r
private abbrev idpD4s := automorphismsD4s
private def idpD4Z : Finset IdpD4 := {1,idpD4r^2}
private def idpD4R : Finset IdpD4 := {1,idpD4r,idpD4r^2,idpD4r^3}
private def idpD4A : Finset IdpD4 := {1,idpD4r^2,idpD4s,idpD4r^2*idpD4s}
private def idpD4B : Finset IdpD4 := {1,idpD4r^2,idpD4r*idpD4s,idpD4r^3*idpD4s}

private theorem idpD4CentreSize : Nat.card (center IdpD4)=2 := by
  change Nat.card (center IdpD4 : Set IdpD4)=2
  rw [automorphismsD4ConjugacyAndCentre.2.2.2.2.2]
  exact (Nat.card_eq_finsetCard (s := idpD4Z)).trans (by decide)

private theorem idpD4OrderFourContainsHalfTurn (H : Subgroup IdpD4) (four : Nat.card H=4) :
    idpD4r^2 ∈ H := by
  have size : Nat.card IdpD4=8 := Nat.card_eq_fintype_card.trans (by decide)
  have n := normal_of_index_eq_two (idpIndexTwoOfCard _ 4 four size (by decide))
  obtain ⟨S,rep,normal⟩ := Arche.Lessons.Cosets.NormalSubgroups.exercise02DihedralFourNormal H
  have s := normal.mp n
  change S ∈ ({{1},idpD4Z,idpD4R,idpD4A,idpD4B,Finset.univ} : Finset (Finset IdpD4)) at s
  have c : S.card=4 := by
    rw [← Nat.card_eq_finsetCard S]
    change Nat.card (S : Set IdpD4)=4
    rw [← rep]
    exact four
  change idpD4r^2 ∈ (H : Set IdpD4)
  rw [rep,Finset.mem_coe]
  exact (by decide : ∀ S :
      ({{1},idpD4Z,idpD4R,idpD4A,idpD4B,Finset.univ} : Finset (Finset IdpD4)),
      S.val.card=4 → idpD4r^2 ∈ S.val) ⟨S,s⟩ c

theorem internalSquareCannotSplitIntoProperFactors (H K : Subgroup IdpD4)
    (nH : H.Normal) (nK : K.Normal) (hproper : H≠⊤) (kproper : K≠⊤)
    (size : Nat.card H * Nat.card K = 8) :
    H ⊓ K ≠ ⊥ := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  have kpos : 0 < Nat.card K := Nat.card_pos
  have hle : Nat.card H < 8 := by
    have d := Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top hproper)
    rw [Subgroup.card_top,show Nat.card IdpD4=8 by rw [Nat.card_eq_fintype_card]; decide] at d
    exact d
  have kle : Nat.card K < 8 := by
    have d := Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top kproper)
    rw [Subgroup.card_top,show Nat.card IdpD4=8 by rw [Nat.card_eq_fintype_card]; decide] at d
    exact d
  have c := (by decide : ∀ a b : Fin 8, 0<a.val → 0<b.val → a.val*b.val=8 →
    (a.val=2 ∧ b.val=4) ∨ (a.val=4 ∧ b.val=2)) ⟨Nat.card H,hle⟩ ⟨Nat.card K,kle⟩ hpos kpos size
  have equals (T : Subgroup IdpD4) (n : T.Normal) (t : Nat.card T=2) : T = center IdpD4 :=
    Subgroup.eq_of_le_of_card_ge (idpNormalTwoCentral T n t) (idpD4CentreSize.trans t.symm).le
  have half : idpD4r^2 ∈ center IdpD4 := by
    change idpD4r^2 ∈ (center IdpD4 : Set IdpD4)
    rw [automorphismsD4ConjugacyAndCentre.2.2.2.2.2]
    exact (show idpD4r^2 ∈ idpD4Z by decide)
  intro e
  have both : idpD4r^2 ∈ H⊓K := by
    rcases c with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨(equals _ nH h).symm ▸ half,idpD4OrderFourContainsHalfTurn _ k⟩
    · exact ⟨idpD4OrderFourContainsHalfTurn _ h,(equals _ nK k).symm ▸ half⟩
  rw [e,Subgroup.mem_bot] at both
  exact (by decide : idpD4r^2≠1) both

end SmallInternalDihedralExamples

end

section

section SmallInternalUnitGroupExamples

open Finset Subgroup
open scoped Pointwise

private abbrev IdpUnits (n : ℕ) := (ZMod n)ˣ
private def idpUnit (n d : ℕ) (coprime : Nat.Coprime d n) : IdpUnits n := ZMod.unitOfCoprime d coprime
private def idpU83 := idpUnit 8 3 (by decide)
private def idpU85 := idpUnit 8 5 (by decide)
private def idpU1511 := idpUnit 15 11 (by decide)
private def idpU157 := idpUnit 15 7 (by decide)
private def idpU8H : Finset (IdpUnits 8) := {1,idpU83}
private def idpU8K : Finset (IdpUnits 8) := {1,idpU85}
private def idpU15H : Finset (IdpUnits 15) := {1,idpU1511}
private def idpU15K : Finset (IdpUnits 15) := {1,idpU157,idpU157^2,idpU157^3}
def internalUnitsEightThree : Subgroup (IdpUnits 8) := idpFiniteCarrier idpU8H (by decide) (by decide)
def internalUnitsEightFive : Subgroup (IdpUnits 8) := idpFiniteCarrier idpU8K (by decide) (by decide)
def internalUnitsFifteenEleven : Subgroup (IdpUnits 15) := idpFiniteCarrier idpU15H (by decide) (by decide)
def internalUnitsFifteenSeven : Subgroup (IdpUnits 15) := idpFiniteCarrier idpU15K (by decide) (by decide)

private theorem idpUnitCoprime {n : ℕ} [NeZero n] (u : IdpUnits n) :
    Nat.Coprime u.val.val n := by
  apply (ZMod.isUnit_iff_coprime u.val.val n).mp
  rw [ZMod.natCast_zmod_val]
  exact u.isUnit

private theorem idpUnitsEightEnumerate (u : IdpUnits 8) :
    u = 1 ∨ u = idpU83 ∨ u = idpU85 ∨ u = idpU83*idpU85 := by
  have p := (by decide : ∀ a : ZMod 8, Nat.Coprime a.val 8 →
    a=1 ∨ a=3 ∨ a=5 ∨ a=7) u.val (idpUnitCoprime u)
  rcases p with a|a|a|a
  · exact .inl (Units.ext a)
  · exact .inr (.inl (Units.ext a))
  · exact .inr (.inr (.inl (Units.ext a)))
  · exact .inr (.inr (.inr (Units.ext a)))

theorem internalUnitsEightNamedMultiplication :
    (internalUnitsEightThree : Set (IdpUnits 8)) * (internalUnitsEightFive : Set (IdpUnits 8)) = Set.univ ∧
    internalUnitsEightThree ⊓ internalUnitsEightFive = ⊥ ∧
    Nat.card internalUnitsEightThree=2 ∧ Nat.card internalUnitsEightFive=2 ∧
    (idpU83*idpU85 : IdpUnits 8).val = (7 : ZMod 8) ∧ (∀ u : IdpUnits 8, u^2=1) ∧
    ¬ IsCyclic (IdpUnits 8) := by
  have sq (u : IdpUnits 8) : u^2=1 :=
    Units.ext ((by decide : ∀ a : ZMod 8, Nat.Coprime a.val 8 → a^2=1) u.val (idpUnitCoprime u))
  refine ⟨?_,idpCarrierMeet _ _ _ _ rfl rfl (by decide),
    (idpCarrierCard _ _).trans (by decide),(idpCarrierCard _ _).trans (by decide),by decide,sq,?_⟩
  · apply Set.eq_univ_of_forall
    intro u
    apply Set.mem_mul.mpr
    rcases idpUnitsEightEnumerate u with rfl|rfl|rfl|rfl
    · exact ⟨1,internalUnitsEightThree.one_mem,1,internalUnitsEightFive.one_mem,mul_one _⟩
    · exact ⟨idpU83,show idpU83 ∈ idpU8H by decide,1,internalUnitsEightFive.one_mem,mul_one _⟩
    · exact ⟨1,internalUnitsEightThree.one_mem,idpU85,show idpU85 ∈ idpU8K by decide,one_mul _⟩
    · exact ⟨idpU83,show idpU83 ∈ idpU8H by decide,idpU85,show idpU85 ∈ idpU8K by decide,rfl⟩
  · intro cyclic
    obtain ⟨u,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    have d := orderOf_dvd_iff_pow_eq_one.mpr (sq u)
    have c : Nat.card (IdpUnits 8)=4 := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
      decide
    rw [orderOf_eq_card_of_zpowers_eq_top gen,c] at d
    exact (by decide : ¬ (4:ℕ) ∣ 2) d

private theorem idpUnitsFifteenEnumerate (u : IdpUnits 15) :
    ∃ (i : Fin 2) (j : Fin 4), idpU1511^i.val * idpU157^j.val=u := by
  obtain ⟨i,j,e⟩ := (by decide : ∀ a : ZMod 15, Nat.Coprime a.val 15 →
    ∃ (i : Fin 2) (j : Fin 4), (11 : ZMod 15)^i.val*(7 : ZMod 15)^j.val=a) u.val (idpUnitCoprime u)
  exact ⟨i,j,Units.ext e⟩

theorem internalUnitsFifteenNamedMultiplication :
    (internalUnitsFifteenEleven : Set (IdpUnits 15)) * (internalUnitsFifteenSeven : Set (IdpUnits 15)) = Set.univ ∧
    internalUnitsFifteenEleven ⊓ internalUnitsFifteenSeven=⊥ ∧
    (∀ i : Fin 2, ∀ j : Fin 4, (idpU1511^i.val*idpU157^j.val).val =
      ![![1,7,4,13],![11,2,14,8]] i j) ∧
    Nat.card internalUnitsFifteenEleven=2 ∧ Nat.card internalUnitsFifteenSeven=4 ∧
    zpowers idpU1511 = internalUnitsFifteenEleven ∧ zpowers idpU157 = internalUnitsFifteenSeven := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o2 : orderOf idpU1511=2 := orderOf_eq_prime (by decide) (by decide)
  have o4 : orderOf idpU157=4 := orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
  have c2 : Nat.card internalUnitsFifteenEleven=2 := (idpCarrierCard _ _).trans (by decide)
  have c4 : Nat.card internalUnitsFifteenSeven=4 := (idpCarrierCard _ _).trans (by decide)
  refine ⟨?_,idpCarrierMeet _ _ _ _ rfl rfl (by decide),by decide,c2,c4,
    idpFiniteCyclicCarrier _ _ (show idpU1511 ∈ idpU15H by decide) (c2.trans o2.symm),
    idpFiniteCyclicCarrier _ _ (show idpU157 ∈ idpU15K by decide) (c4.trans o4.symm)⟩
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨i,j,e⟩ := idpUnitsFifteenEnumerate u
  exact Set.mem_mul.mpr ⟨idpU1511^i.val,(by decide : ∀ i : Fin 2, idpU1511^i.val ∈ idpU15H) i,
    idpU157^j.val,(by decide : ∀ j : Fin 4, idpU157^j.val ∈ idpU15K) j,e⟩

noncomputable def internalUnitsEightSplit :
    internalUnitsEightThree × internalUnitsEightFive ≃* IdpUnits 8 :=
  internalIsoByMultiplication _ _ internalUnitsEightNamedMultiplication.2.1 internalUnitsEightNamedMultiplication.1

noncomputable def internalUnitsFifteenSplit :
    internalUnitsFifteenEleven × internalUnitsFifteenSeven ≃* IdpUnits 15 :=
  internalIsoByMultiplication _ _ internalUnitsFifteenNamedMultiplication.2.1
    internalUnitsFifteenNamedMultiplication.1

end SmallInternalUnitGroupExamples

end

section

section SmallInternalQuaternionAndRationalExamples

open Finset Subgroup AddSubgroup
open scoped Pointwise

set_option maxHeartbeats 1400000

private abbrev IdpQ8 := QuaternionGroup 2
private def idpQz : IdpQ8 := QuaternionGroup.a 2
private def idpQi : IdpQ8 := QuaternionGroup.a 1
private def idpQj : IdpQ8 := QuaternionGroup.xa 0
private def idpQk : IdpQ8 := idpQi*idpQj
private def idpQH : Finset IdpQ8 := {1,idpQz,idpQi,idpQz*idpQi}
private def idpQK : Finset IdpQ8 := {1,idpQz,idpQj,idpQz*idpQj}
private def idpQZ : Finset IdpQ8 := {1,idpQz}
def internalQuaternionI : Subgroup IdpQ8 := idpFiniteCarrier idpQH (by decide) (by decide)
def internalQuaternionJ : Subgroup IdpQ8 := idpFiniteCarrier idpQK (by decide) (by decide)
def internalQuaternionCentre : Subgroup IdpQ8 := idpFiniteCarrier idpQZ (by decide) (by decide)

theorem internalQuaternionEveryNontrivialSubgroupContainsMinusOne (H : Subgroup IdpQ8)
    (nontrivial : H≠⊥) : H.Normal ∧ idpQz ∈ H := by
  refine ⟨Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal H,?_⟩
  have xExists : ∃ x ∈ H, x≠1 := by
    by_contra! h
    apply nontrivial
    exact le_bot_iff.mp (fun x hx => Subgroup.mem_bot.mpr (h x hx))
  obtain ⟨x,hx,xne⟩ := xExists
  have list := (by decide : ∀ x : IdpQ8, x≠1 → x=idpQz ∨ x^2=idpQz) x xne
  rcases list with e|e
  · exact e ▸ hx
  · exact e ▸ H.pow_mem hx 2

theorem internalQuaternionNoPairWithTrivialMeet (H K : Subgroup IdpQ8)
    (hn : H≠⊥) (kn : K≠⊥) : H⊓K ≠ ⊥ := by
  intro e
  have z : idpQz ∈ H⊓K := ⟨(internalQuaternionEveryNontrivialSubgroupContainsMinusOne H hn).2,
    (internalQuaternionEveryNontrivialSubgroupContainsMinusOne K kn).2⟩
  rw [e,Subgroup.mem_bot] at z
  exact (by decide : idpQz≠1) z

theorem internalQuaternionNamedTwoNormalFactors :
    (internalQuaternionI : Set IdpQ8) * (internalQuaternionJ : Set IdpQ8)=Set.univ ∧
    internalQuaternionI ⊓ internalQuaternionJ=internalQuaternionCentre ∧
    internalQuaternionI.index=2 ∧ internalQuaternionJ.index=2 ∧
    internalQuaternionI.Normal ∧ internalQuaternionJ.Normal ∧
    Nat.card internalQuaternionI=4 ∧ Nat.card internalQuaternionJ=4 ∧ Nat.card internalQuaternionCentre=2 ∧
    idpQi*idpQj=idpQk ∧ idpQj*idpQi=idpQz*idpQk ∧ idpQi*idpQj*idpQi⁻¹*idpQj⁻¹=idpQz := by
  have i : Nat.card internalQuaternionI=4 := (idpCarrierCard _ _).trans (by decide)
  have j : Nat.card internalQuaternionJ=4 := (idpCarrierCard _ _).trans (by decide)
  have z : Nat.card internalQuaternionCentre=2 := (idpCarrierCard _ _).trans (by decide)
  have size : Nat.card IdpQ8=8 := Nat.card_eq_fintype_card.trans (by decide)
  have ii := idpIndexTwoOfCard _ 4 i size (by decide)
  have ji := idpIndexTwoOfCard _ 4 j size (by decide)
  have meet : internalQuaternionI ⊓ internalQuaternionJ = internalQuaternionCentre := by
    ext x
    exact (by decide : ∀ x : IdpQ8, (x ∈ idpQH ∧ x ∈ idpQK) ↔ x ∈ idpQZ) x
  have full : (internalQuaternionI : Set IdpQ8) * (internalQuaternionJ : Set IdpQ8) = Set.univ :=
    idpCarrierProduct _ _ _ _ rfl rfl (by decide)
  have swapped : idpQj*idpQi=idpQz*idpQk := by decide
  have commutator : idpQi*idpQj*idpQi⁻¹*idpQj⁻¹=idpQz := by decide
  have inorm : internalQuaternionI.Normal :=
    Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal internalQuaternionI
  have jnorm : internalQuaternionJ.Normal :=
    Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal internalQuaternionJ
  have product : idpQi*idpQj=idpQk := rfl
  exact ⟨full,meet,ii,ji,inorm,jnorm,i,j,z,product,swapped,commutator⟩

theorem internalQuaternionTwoFactorsFailEvenAsHom :
    (¬ Function.Injective (fun p : internalQuaternionI × internalQuaternionJ => p.1.val*p.2.val)) ∧
    ¬ ∃ f : internalQuaternionI × internalQuaternionJ →* IdpQ8, ∀ p, f p=p.1.val*p.2.val := by
  constructor
  · intro inj
    let x : internalQuaternionI := ⟨idpQz,show idpQz ∈ idpQH by decide⟩
    let y : internalQuaternionJ := ⟨idpQz,show idpQz ∈ idpQK by decide⟩
    let f (p : internalQuaternionI × internalQuaternionJ) := p.1.val*p.2.val
    have e : f (x,y)=f (1,1) := by change x.val*y.val=(1:IdpQ8)*1; decide
    have impossible := inj e
    exact (by decide : idpQz≠1) (congrArg (fun p : internalQuaternionI × internalQuaternionJ => p.1.val) impossible)
  · rintro ⟨f,formula⟩
    let a : internalQuaternionI × internalQuaternionJ :=
      (⟨idpQi,show idpQi ∈ idpQH by decide⟩,1)
    let b : internalQuaternionI × internalQuaternionJ :=
      (1,⟨idpQj,show idpQj ∈ idpQK by decide⟩)
    have h : a*b=b*a := Prod.ext (by change _ * 1 = 1 * _; simp)
      (by change 1 * _ = _ * 1; simp)
    have eq := congrArg f h
    rw [map_mul,map_mul,formula a,formula b] at eq
    change (idpQi*1)*(1*idpQj) = (1*idpQj)*(idpQi*1) at eq
    simp only [one_mul,mul_one] at eq
    exact (by decide : idpQi*idpQj≠idpQj*idpQi) eq

private theorem idpAddNonzeroElement {G : Type*} [AddGroup G] {H : AddSubgroup G} (h : H≠⊥) :
    ∃ x ∈ H, x≠0 := by
  by_contra! fail
  apply h
  exact le_bot_iff.mp (fun x hx => AddSubgroup.mem_bot.mpr (fail x hx))

theorem internalIntegersNonzeroSubgroupsMeet (H K : AddSubgroup ℤ) (hn : H≠⊥) (kn : K≠⊥) :
    ∃ x ∈ H⊓K, x≠0 := by
  obtain ⟨a,ha,an⟩ := idpAddNonzeroElement hn
  obtain ⟨b,hb,bn⟩ := idpAddNonzeroElement kn
  refine ⟨a*b,⟨?_,?_⟩,mul_ne_zero an bn⟩
  · have eq : b • a = a*b := by rw [zsmul_eq_mul,mul_comm]; rfl
    exact eq ▸ H.zsmul_mem ha b
  · have eq : a • b = a*b := by rw [zsmul_eq_mul]; rfl
    exact eq ▸ K.zsmul_mem hb a

theorem internalRationalsNonzeroSubgroupsMeet (H K : AddSubgroup ℚ) (hn : H≠⊥) (kn : K≠⊥) :
    ∃ x ∈ H⊓K, x≠0 := by
  obtain ⟨a,ha,an⟩ := idpAddNonzeroElement hn
  obtain ⟨b,hb,bn⟩ := idpAddNonzeroElement kn
  have aNum : (a.num : ℚ)≠0 := by
    intro e
    exact an (by rw [← Rat.num_div_den a,e,zero_div])
  have bNum : (b.num : ℚ)≠0 := by
    intro e
    exact bn (by rw [← Rat.num_div_den b,e,zero_div])
  refine ⟨a.num*b.num,⟨?_,?_⟩,mul_ne_zero aNum bNum⟩
  · have den : a * (a.den : ℚ) = a.num :=
      ((div_eq_iff (by exact_mod_cast a.den_nz : (a.den : ℚ)≠0)).mp (Rat.num_div_den a)).symm
    have same : ((a.den : ℤ)*b.num) • a = (a.num : ℚ)*b.num := by
      rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,show (a.den : ℚ)*b.num*a =
        (a*(a.den : ℚ))*b.num by ring,den]
    exact same ▸ H.zsmul_mem ha ((a.den : ℤ)*b.num)
  · have den : b * (b.den : ℚ) = b.num :=
      ((div_eq_iff (by exact_mod_cast b.den_nz : (b.den : ℚ)≠0)).mp (Rat.num_div_den b)).symm
    have same : (a.num*(b.den : ℤ)) • b = (a.num : ℚ)*b.num := by
      rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,show (a.num : ℚ)*b.den*b =
        (a.num : ℚ)*(b*(b.den : ℚ)) by ring,den]
    exact same ▸ K.zsmul_mem hb (a.num*(b.den : ℤ))

end SmallInternalQuaternionAndRationalExamples

end

section

section SmallInternalProductFalseNeighbours

open Finset Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.DirectProduct

private abbrev IdpV4 := AutomorphismsV4
private abbrev idpVa := automorphismsV4a
private abbrev idpVb := automorphismsV4b
private def idpVRep (i : Fin 3) : IdpV4 := ![idpVa,idpVb,idpVa*idpVb] i
private def idpVLines (i : Fin 3) : Finset IdpV4 := {1,idpVRep i}
def internalKleinThreeLines (i : Fin 3) : Subgroup IdpV4 :=
  idpFiniteCarrier (idpVLines i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem internalKleinPairwiseMeetFailsIndependence :
    (∀ i, (internalKleinThreeLines i).Normal ∧ Nat.card (internalKleinThreeLines i)=2) ∧
    (∀ i j : Fin 3, i≠j → internalKleinThreeLines i ⊓ internalKleinThreeLines j=⊥) ∧
    (internalKleinThreeLines 0 : Set IdpV4) * (internalKleinThreeLines 1 : Set IdpV4)=Set.univ ∧
    internalKleinThreeLines 2 ≤ internalKleinThreeLines 0 ⊔ internalKleinThreeLines 1 ∧
    idpVa*idpVb*(idpVa*idpVb)=1 ∧
    Nat.card (internalKleinThreeLines 0 × internalKleinThreeLines 1 × internalKleinThreeLines 2)=8 ∧
    Nat.card IdpV4=4 := by
  have card (i : Fin 3) : Nat.card (internalKleinThreeLines i)=2 :=
    (idpCarrierCard _ _).trans ((by decide : ∀ i : Fin 3, (idpVLines i).card=2) i)
  have full : (internalKleinThreeLines 0 : Set IdpV4) *
      (internalKleinThreeLines 1 : Set IdpV4)=Set.univ :=
    idpCarrierProduct _ _ _ _ rfl rfl (by decide)
  refine ⟨fun i => ⟨inferInstance,card i⟩,fun i j ne => ?_,full,?_,by decide,?_,
    Nat.card_eq_fintype_card.trans (by decide)⟩
  · exact idpCarrierMeet _ _ _ _ rfl rfl
      ((by decide : ∀ i j : Fin 3, i≠j → idpVLines i ∩ idpVLines j={1}) i j ne)
  · have join : internalKleinThreeLines 0 ⊔ internalKleinThreeLines 1 = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp (full.symm ▸ Set.mem_univ x)
      exact mul_mem_sup ha hb
    rw [join]
    exact le_top
  · rw [Nat.card_prod,Nat.card_prod,card,card,card]

private theorem idpCSubIndex (n d : ℕ) [NeZero n] (dvd : d∣n) (pos : 0<d) :
    (idpCSub n d).index=d := by
  have total : Nat.card (IdpC n)=n := Nat.card_zmod n
  have size := (idpCSub n d).card_mul_index
  rw [total,idpCSubCard,Nat.gcd_eq_right dvd] at size
  have h := Nat.div_mul_cancel dvd
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) dvd) pos)
    (size.trans h.symm)

private noncomputable def idpCyclicQuotient (n d : ℕ) [NeZero n] [NeZero d] (dvd : d∣n) :
    (IdpC n ⧸ idpCSub n d) ≃* IdpC d := by
  let f : IdpC n →* IdpC d := (ZMod.castHom dvd (ZMod d)).toAddMonoidHom.toMultiplicative
  have onto : Function.Surjective f :=
    ZMod.castHom_surjective dvd
  have ki : f.ker.index=d := by
    rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective _ onto,Subgroup.card_top]
    exact Nat.card_zmod d
  have ker : f.ker = idpCSub n d :=
    IsCyclic.subgroup_eq_iff_index_eq.mpr (ki.trans (idpCSubIndex n d dvd (NeZero.pos d)).symm)
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

private noncomputable def idpSubgroupOfCyclicIso {n : ℕ} [NeZero n]
    (H : Subgroup (IdpC n)) (k : ℕ) (size : Nat.card H=k) : H ≃* IdpC k :=
  Eq.mp (congrArg (fun m => H ≃* IdpC m) size) (zmodCyclicMulEquiv (inferInstance : IsCyclic H)).symm

theorem internalCyclicFourAndEightMutualQuotientWitnesses :
    let A := idpCSub 4 2
    let B := idpCSub 8 2
    let C := idpCSub 8 4
    Nonempty ((IdpC 4 ⧸ A) ≃* A) ∧
    Nonempty ((IdpC 8 ⧸ B) ≃* C) ∧ Nonempty ((IdpC 8 ⧸ C) ≃* B) ∧
    C < B ∧ ¬ Nonempty (IdpC 4 ≃* (A × A)) ∧ ¬ Nonempty (IdpC 8 ≃* (B × C)) := by
  intro A B C
  have a : Nat.card A=2 := (idpCSubCard 4 2).trans (by decide)
  have b : Nat.card B=4 := (idpCSubCard 8 2).trans (by decide)
  have c : Nat.card C=2 := (idpCSubCard 8 4).trans (by decide)
  let aIso := idpSubgroupOfCyclicIso A 2 a
  let bIso := idpSubgroupOfCyclicIso B 4 b
  let cIso := idpSubgroupOfCyclicIso C 2 c
  have proper : C<B := by
    refine lt_of_le_of_ne (IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [c,b]; decide)) ?_
    intro eq
    rw [eq,b] at c
    omega
  refine ⟨⟨(idpCyclicQuotient 4 2 (by decide)).trans aIso.symm⟩,
    ⟨(idpCyclicQuotient 8 2 (by decide)).trans cIso.symm⟩,
    ⟨(idpCyclicQuotient 8 4 (by decide)).trans bIso.symm⟩,proper,?_,?_⟩
  · rintro ⟨e⟩
    let f := e.trans (aIso.prodCongr aIso)
    have power := (by decide : ∀ x : IdpC 2 × IdpC 2, x^2=1) (f (idpCg 4))
    rw [← map_pow,← map_one f] at power
    exact (by decide : idpCg 4^2 ≠ 1) (f.injective power)
  · rintro ⟨e⟩
    let f := e.trans (bIso.prodCongr cIso)
    have power := (by decide : ∀ x : IdpC 4 × IdpC 2, x^4=1) (f (idpCg 8))
    rw [← map_pow,← map_one f] at power
    exact (by decide : idpCg 8^4 ≠ 1) (f.injective power)

theorem internalCyclicFourAndEightOrdersAloneFail :
    let A := idpCSub 4 2
    let B := idpCSub 8 2
    let C := idpCSub 8 4
    Nat.card A*Nat.card A=Nat.card (IdpC 4) ∧ Nat.card B*Nat.card C=Nat.card (IdpC 8) ∧
    (A : Set (IdpC 4))*(A : Set (IdpC 4))=(A : Set (IdpC 4)) ∧
    (B : Set (IdpC 8))*(C : Set (IdpC 8))=(B : Set (IdpC 8)) ∧
    A ≠ ⊤ ∧ B ≠ ⊤ := by
  intro A B C
  have a : Nat.card A=2 := (idpCSubCard 4 2).trans (by decide)
  have b : Nat.card B=4 := (idpCSubCard 8 2).trans (by decide)
  have c : Nat.card C=2 := (idpCSubCard 8 4).trans (by decide)
  have d : Nat.card (IdpC 4)=4 := Nat.card_zmod 4
  have e : Nat.card (IdpC 8)=8 := Nat.card_zmod 8
  have inclusion : C ≤ B := internalCyclicFourAndEightMutualQuotientWitnesses.2.2.2.1.le
  refine ⟨by rw [a,d],by rw [b,c,e],?_,?_,?_,?_⟩
  · refine Set.Subset.antisymm ?_ (fun x hx => Set.mem_mul.mpr ⟨x,hx,1,A.one_mem,mul_one _⟩)
    intro w hw
    obtain ⟨x,xmem,y,ymem,eq⟩ := Set.mem_mul.mp hw
    exact eq ▸ A.mul_mem xmem ymem
  · refine Set.Subset.antisymm ?_ (fun x hx => Set.mem_mul.mpr ⟨x,hx,1,C.one_mem,mul_one _⟩)
    intro w hw
    obtain ⟨x,xmem,y,ymem,eq⟩ := Set.mem_mul.mp hw
    exact eq ▸ B.mul_mem xmem (inclusion ymem)
  · intro eq
    rw [eq,Subgroup.card_top,d] at a
    omega
  · intro eq
    rw [eq,Subgroup.card_top,e] at b
    omega

theorem internalCommonDenominatorBelowDisjointFactors {G : Type*} [Group G]
    (A B N : Subgroup G) (disjoint : A⊓B=⊥) (left : N≤A) (right : N≤B) : N=⊥ :=
  le_bot_iff.mp (disjoint ▸ le_inf left right)

theorem internalSpanningProperFactorsBelowEightMeetTrivially {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (small : Nat.card G<8) (properH : H≠⊤) (properK : K≠⊤)
    (spans : (H : Set G)*(K : Set G) = Set.univ) : H⊓K=⊥ := by
  by_contra non
  have posG : 0 < Nat.card G := Nat.card_pos
  have dvH := H.card_subgroup_dvd_card
  have dvK := K.card_subgroup_dvd_card
  have dvL : Nat.card (H⊓K : Subgroup G) ∣ Nat.card H := card_dvd_of_le inf_le_left
  have dvR : Nat.card (H⊓K : Subgroup G) ∣ Nat.card K := card_dvd_of_le inf_le_right
  have boundH : Nat.card H < Nat.card G :=
    (Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top properH)).trans_eq Subgroup.card_top
  have boundK : Nat.card K < Nat.card G :=
    (Subgroup.card_lt_of_lt (lt_of_le_of_ne le_top properK)).trans_eq Subgroup.card_top
  have boundL : Nat.card (H⊓K : Subgroup G) ≤ Nat.card H := card_le_of_le inf_le_left
  have two : 1 < Nat.card (H⊓K : Subgroup G) := by
    have pos : 0 < Nat.card (H⊓K : Subgroup G) := Nat.card_pos
    have one : Nat.card (H⊓K : Subgroup G) ≠ 1 := fun e => non ((Subgroup.eq_bot_iff_card _).mpr e)
    omega
  have choices : Nat.card (H⊓K : Subgroup G) = Nat.card H ∨
      Nat.card (H⊓K : Subgroup G) = Nat.card K :=
    (by decide : ∀ n a b k : Fin 8, 0<n.val → a.val<n.val → b.val<n.val → 1<k.val →
      a.val ∣ n.val → b.val ∣ n.val → k.val ∣ a.val → k.val ∣ b.val →
      k.val=a.val ∨ k.val=b.val)
      ⟨Nat.card G,small⟩ ⟨Nat.card H,boundH.trans small⟩ ⟨Nat.card K,boundK.trans small⟩
      ⟨Nat.card (H⊓K : Subgroup G),boundL.trans_lt (boundH.trans small)⟩
      posG boundH boundK two dvH dvK dvL dvR
  rcases choices with h|k
  · have meet : H⊓K=H := Subgroup.eq_of_le_of_card_ge inf_le_left h.symm.le
    have incl : H≤K := meet ▸ inf_le_right
    apply properK
    apply top_unique
    intro x _
    obtain ⟨a,ha,b,hb,eq⟩ := Set.mem_mul.mp (spans.symm ▸ Set.mem_univ x)
    exact eq ▸ K.mul_mem (incl ha) hb
  · have meet : H⊓K=K := Subgroup.eq_of_le_of_card_ge inf_le_right k.symm.le
    have incl : K≤H := meet ▸ inf_le_left
    apply properH
    apply top_unique
    intro x _
    obtain ⟨a,ha,b,hb,eq⟩ := Set.mem_mul.mp (spans.symm ▸ Set.mem_univ x)
    exact eq ▸ H.mul_mem ha (incl hb)

end SmallInternalProductFalseNeighbours

end

section

section InternalProductExerciseTools

open scoped Pointwise

private abbrev idpExC (n : ℕ) := Multiplicative (ZMod n)

private abbrev idpExS3 := Equiv.Perm (Fin 3)

private def idpExInternal {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ H ⊓ K=⊥ ∧ H ⊔ K=⊤

private theorem idpExTrivialMeetByCoprime {G : Type*} [Group G] (H K : Subgroup G)
    (cop : (Nat.card H).Coprime (Nat.card K)) : H ⊓ K = ⊥ := by
  have div := Nat.dvd_gcd (Subgroup.card_dvd_of_le (inf_le_left : H ⊓ K ≤ H))
    (Subgroup.card_dvd_of_le (inf_le_right : H ⊓ K ≤ K))
  rw [cop.gcd_eq_one] at div
  exact (H ⊓ K).eq_bot_of_card_eq (Nat.dvd_one.mp div)

private noncomputable def idpExUniqueProductsByMeet {G : Type*} [Group G] (H K : Subgroup G)
    (meet : H ⊓ K = ⊥) : H × K ≃ ↥((H : Set G) * (K : Set G)) := by
  let f (z : H × K) : ↥((H : Set G) * (K : Set G)) :=
    ⟨z.1.val*z.2.val,⟨z.1.val,z.1.property,z.2.val,z.2.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact (uniqueRepresentationIffTrivialMeet H K).mpr meet (congrArg Subtype.val he)
  · rintro ⟨x, ⟨h,hh,k,hk,rfl⟩⟩
    exact ⟨⟨⟨h,hh⟩,⟨k,hk⟩⟩,rfl⟩

private theorem idpExProductSizeByMeet {G : Type*} [Group G] (H K : Subgroup G)
    (meet : H ⊓ K = ⊥) : Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card H*Nat.card K :=
  (Nat.card_congr (idpExUniqueProductsByMeet H K meet).symm).trans (Nat.card_prod _ _)

private theorem idpExProductAllByCard {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (meet : H ⊓ K=⊥) (size : Nat.card H * Nat.card K=Nat.card G) :
    (H : Set G) * (K : Set G) = Set.univ := by
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ]
  change Nat.card G ≤ Nat.card ↥((H : Set G) * (K : Set G))
  exact ((idpExProductSizeByMeet H K meet).trans size).symm.le

private theorem idpExInternalByMeetAndCard {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (meet : H ⊓ K=⊥) (size : Nat.card H*Nat.card K=Nat.card G) :
    idpExInternal H K := by
  refine ⟨inferInstance,inferInstance,meet,?_⟩
  apply le_antisymm le_top
  intro x _
  change x∈((H ⊔ K : Subgroup G) : Set G)
  rw [Subgroup.mul_normal,idpExProductAllByCard H K meet size]
  exact Set.mem_univ x

private theorem idpExCardFromInternal {G : Type*} [Group G] (H K : Subgroup G)
    (h : idpExInternal H K) : Nat.card H * Nat.card K=Nat.card G := by
  let : K.Normal := h.2.1
  have eq := idpExProductSizeByMeet H K h.2.2.1
  rw [← Subgroup.mul_normal H K, h.2.2.2] at eq
  exact eq.symm.trans Subgroup.card_top

private theorem idpExInternalSymm {G : Type*} [Group G] {H K : Subgroup G}
    (h : idpExInternal H K) : idpExInternal K H := by
  unfold idpExInternal at *
  rw [inf_comm K H,sup_comm K H]
  exact ⟨h.2.1,h.1,h.2.2⟩

private theorem idpExSubgroupCountNotBot {G : Type*} [Group G] (H : Subgroup G)
    (h : Nat.card H ≠ 1) : H ≠ ⊥ := by
  rintro rfl
  exact h Subgroup.card_bot

private def idpExTableSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (idmem : 1 ∈ S) (divmem : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,idmem⟩ (fun a ha b hb => by
    change a*b⁻¹∈S
    simpa only [div_eq_mul_inv] using divmem a ha b hb)

private theorem idpExTableCard {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (idpExTableSubgroup S one div) = S.card := by
  change Nat.card {x // x∈S} = S.card
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem idpExPowersTable {G : Type*} [Group G] (a : G) (H : Subgroup G)
    (ha : a∈H) (cover : ∀ x∈H, ∃ k : ℕ, a^k=x) : Subgroup.zpowers a = H := by
  apply le_antisymm (Subgroup.zpowers_le.mpr ha)
  intro x hx
  obtain ⟨k,rfl⟩ := cover x hx
  exact (Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers a) k

private theorem idpExOrderOfResidue (n a : ℕ) [NeZero n] :
    orderOf (Multiplicative.ofAdd (a : ZMod n)) = n / n.gcd a :=
  ZMod.addOrderOf_coe a (NeZero.ne _)

-- Exercise 04: the second bracketing is a product of the conjugate and the inverse in K.
theorem internalDirectProductEx04MissingStep {G : Type*} [Group G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (meet : H ⊓ K=⊥) (h k : G) (hh : h∈H) (hk : k∈K) :
    h*k*h⁻¹*k⁻¹∈K ∧ h*k=k*h := by
  have inH : h*k*h⁻¹*k⁻¹∈H := by
    rw [show h*k*h⁻¹*k⁻¹=h*(k*h⁻¹*k⁻¹) by group]
    exact H.mul_mem hh (Subgroup.Normal.conj_mem _ (H.inv_mem hh) _)
  have inK : h*k*h⁻¹*k⁻¹∈K :=
    K.mul_mem (Subgroup.Normal.conj_mem _ hk _) (K.inv_mem hk)
  have inBoth : h*k*h⁻¹*k⁻¹∈H ⊓ K := ⟨inH,inK⟩
  rw [meet] at inBoth
  have trivial := Subgroup.mem_bot.mp inBoth
  refine ⟨inK,?_⟩
  calc h*k = (h*k*h⁻¹*k⁻¹)*(k*h) := by group
       _ = k*h := by rw [trivial,one_mul]

-- Exercise 06 applies the ordered-prefix induction and identifies the last prefix with G.
theorem internalDirectProductEx06OrderedInduction {G : Type*} [Group G]
    (H : ℕ → Subgroup G) (normals : ∀ i, (H i).Normal) (n : ℕ)
    (meet : ∀ k, 0<k → k<n → prefixJoin H k ⊓ H k=⊥) (full : prefixJoin H n=⊤) :
    ∃ e : (∀ i : Fin n, H i.val) ≃* G, ∀ x, e x=orderedPrefixProduct H n x := by
  have allMeets (k : ℕ) (hk : k<n) : prefixJoin H k ⊓ H k=⊥ := by
    by_cases zero : k=0
    · subst k
      simp [prefixJoin]
    · exact meet k (Nat.pos_of_ne_zero zero) hk
  obtain ⟨e,he⟩ := orderedPrefixIsoByInduction H normals n allMeets
  let up := (MulEquiv.subgroupCongr full).trans Subgroup.topEquiv
  exact ⟨e.trans up,he⟩

private def idpExCoordinateQuotientMap {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] :
    G×H →* (G ⧸ A) × (H ⧸ B) :=
  ((QuotientGroup.mk' A).comp (MonoidHom.fst _ _)).prod
    ((QuotientGroup.mk' B).comp (MonoidHom.snd _ _))

-- Exercise 09: project each coordinate to its quotient, and compute the exact kernel.
theorem internalDirectProductEx09CoordinateKernel {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] :
    (idpExCoordinateQuotientMap A B).ker=A.prod B := by
  ext x
  rw [MonoidHom.mem_ker,Subgroup.mem_prod]
  change ((x.1 : G ⧸ A),(x.2 : H ⧸ B))=(1,1) ↔ _
  rw [Prod.mk.injEq,QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]

theorem internalDirectProductEx09CoordinateQuotientOnto {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] :
    Function.Surjective (idpExCoordinateQuotientMap A B) := by
  rintro ⟨a,b⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨(g,h),rfl⟩

theorem internalDirectProductEx09NormalByKernel {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] : (A.prod B).Normal := by
  rw [← internalDirectProductEx09CoordinateKernel]
  infer_instance

noncomputable def internalDirectProductEx09QuotientByCoordinateKernel {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) [A.Normal] [B.Normal] :
    (G×H) ⧸ (A.prod B) ≃* (G ⧸ A) × (H ⧸ B) :=
  (QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    change (idpExCoordinateQuotientMap A B).ker.map (MonoidHom.id _) = _
    rw [Subgroup.map_id,internalDirectProductEx09CoordinateKernel])).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (internalDirectProductEx09CoordinateQuotientOnto A B))

-- Exercise 10: solve for the last factor in both remaining intersections.
theorem internalDirectProductEx10ThreeTrivialMeets {G : Type*} [Group G]
    (H K L : Subgroup G) [H.Normal] [K.Normal] [L.Normal]
    (firstTwo : H ⊓ K=⊥) (lastJoin : (H ⊔ K) ⊓ L=⊥) :
    H ⊓ (K ⊔ L)=⊥ ∧ K ⊓ (H ⊔ L)=⊥ ∧ L ⊓ (H ⊔ K)=⊥ := by
  refine ⟨?_,?_,(inf_comm _ _).trans lastJoin⟩
  · apply le_antisymm ?_ bot_le
    intro h hh
    have hKL : h ∈ (K : Set G) * (L : Set G) := Subgroup.mul_normal K L ▸ hh.2
    obtain ⟨k,hk,l,hl,eq⟩ := hKL
    have hlHK : l∈H ⊔ K := by
      have solve : l=k⁻¹*h := by rw [← eq,inv_mul_cancel_left]
      rw [solve]
      exact (H ⊔ K).mul_mem ((H ⊔ K).inv_mem ((show K ≤ H ⊔ K from le_sup_right) hk)) ((show H ≤ H ⊔ K from le_sup_left) hh.1)
    have hlOne : l=1 := Subgroup.mem_bot.mp (lastJoin ▸ (show l∈(H ⊔ K) ⊓ L from ⟨hlHK,hl⟩))
    have same : k=h := by simpa only [hlOne,mul_one] using eq
    exact firstTwo ▸ (show h∈H ⊓ K from ⟨hh.1,same ▸ hk⟩)
  · apply le_antisymm ?_ bot_le
    intro k hk
    have kHL : k ∈ (H : Set G) * (L : Set G) := Subgroup.mul_normal H L ▸ hk.2
    obtain ⟨h,hh,l,hl,eq⟩ := kHL
    have hlHK : l∈H ⊔ K := by
      have solve : l=h⁻¹*k := by rw [← eq,inv_mul_cancel_left]
      rw [solve]
      exact (H ⊔ K).mul_mem ((H ⊔ K).inv_mem ((show H ≤ H ⊔ K from le_sup_left) hh)) ((show K ≤ H ⊔ K from le_sup_right) hk.1)
    have hlOne : l=1 := Subgroup.mem_bot.mp (lastJoin ▸ (show l∈(H ⊔ K) ⊓ L from ⟨hlHK,hl⟩))
    have same : h=k := by simpa only [hlOne,mul_one] using eq
    exact firstTwo ▸ (show k∈H ⊓ K from ⟨same ▸ hh,hk.1⟩)

private theorem idpExThreeOthers {G : Type*} [Group G] (F : Fin 3 → Subgroup G)
    (i j k : Fin 3) (hj : j≠i) (hk : k≠i)
    (cover : ∀ a : Fin 3, a≠i → a=j ∨ a=k) :
    othersJoin F i = F j ⊔ F k := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨a,ha⟩
    rcases cover a ha with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (factorLeOthersJoin F hj) (factorLeOthersJoin F hk)

theorem internalDirectProductEx10Independent {G : Type*} [Group G]
    (H K L : Subgroup G) [H.Normal] [K.Normal] [L.Normal]
    (firstTwo : H ⊓ K=⊥) (lastJoin : (H ⊔ K) ⊓ L=⊥) :
    IndependentFactors (![H,K,L] : Fin 3 → Subgroup G) := by
  have h := internalDirectProductEx10ThreeTrivialMeets H K L firstTwo lastJoin
  intro i
  fin_cases i
  · change H ⊓ othersJoin ![H,K,L] 0=⊥
    rw [idpExThreeOthers _ 0 1 2 (by decide) (by decide) (by decide)]
    exact h.1
  · change K ⊓ othersJoin ![H,K,L] 1=⊥
    rw [idpExThreeOthers _ 1 0 2 (by decide) (by decide) (by decide)]
    exact h.2.1
  · change L ⊓ othersJoin ![H,K,L] 2=⊥
    rw [idpExThreeOthers _ 2 0 1 (by decide) (by decide) (by decide)]
    exact h.2.2

end InternalProductExerciseTools

end

section

section CyclicTwelveExercises

private def idpExResidue (n a : ℕ) : idpExC n := Multiplicative.ofAdd (a : ZMod n)
private abbrev idpExC12 := idpExC 12
private abbrev idpExC12Power (k : ℕ) := Subgroup.zpowers (idpExResidue 12 k)

private theorem idpExC12Order : Nat.card idpExC12=12 := Nat.card_zmod 12
private theorem idpExC12GeneratedSize (k : ℕ) :
    Nat.card (idpExC12Power k)=12 / (12 : ℕ).gcd k := by
  rw [Nat.card_zpowers]
  exact idpExOrderOfResidue 12 k

-- Exercise 01(a): subgroup orders three and four are coprime and multiply to twelve.
theorem internalDirectProductEx01CyclicTwelveSplit :
    Nat.card (idpExC12Power 4)=3 ∧ Nat.card (idpExC12Power 3)=4 ∧
      idpExInternal (idpExC12Power 4) (idpExC12Power 3) := by
  have h3 : Nat.card (idpExC12Power 4)=3 := (idpExC12GeneratedSize 4).trans (by decide)
  have h4 : Nat.card (idpExC12Power 3)=4 := (idpExC12GeneratedSize 3).trans (by decide)
  refine ⟨h3,h4,idpExInternalByMeetAndCard _ _ (idpExTrivialMeetByCoprime _ _ ?_) ?_⟩
  · rw [h3,h4]; decide
  · rw [h3,h4,idpExC12Order]

private theorem idpExC12SixMember :
    idpExResidue 12 6 ∈ idpExC12Power 2 ∧ idpExResidue 12 6 ∈ idpExC12Power 3 := by
  refine ⟨?_,?_⟩
  · have eq : idpExResidue 12 2 ^ 3 = idpExResidue 12 6 := by decide
    exact eq ▸ (idpExC12Power 2).pow_mem (Subgroup.mem_zpowers _) 3
  · have eq : idpExResidue 12 3 ^ 2 = idpExResidue 12 6 := by decide
    exact eq ▸ (idpExC12Power 3).pow_mem (Subgroup.mem_zpowers _) 2

theorem internalDirectProductEx01CyclicTwelveNontrivialMeet :
    Nat.card (idpExC12Power 2)=6 ∧ Nat.card (idpExC12Power 3)=4 ∧
      idpExC12Power 2 ⊓ idpExC12Power 3=idpExC12Power 6 ∧
      ¬ idpExInternal (idpExC12Power 2) (idpExC12Power 3) := by
  have h6 : Nat.card (idpExC12Power 2)=6 := (idpExC12GeneratedSize 2).trans (by decide)
  have h4 : Nat.card (idpExC12Power 3)=4 := (idpExC12GeneratedSize 3).trans (by decide)
  have h2 : Nat.card (idpExC12Power 6)=2 := (idpExC12GeneratedSize 6).trans (by decide)
  have incl : idpExC12Power 6 ≤ idpExC12Power 2 ⊓ idpExC12Power 3 :=
    Subgroup.zpowers_le.mpr idpExC12SixMember
  have div := Nat.dvd_gcd
    (Subgroup.card_dvd_of_le (inf_le_left : idpExC12Power 2 ⊓ idpExC12Power 3 ≤ idpExC12Power 2))
    (Subgroup.card_dvd_of_le (inf_le_right : idpExC12Power 2 ⊓ idpExC12Power 3 ≤ idpExC12Power 3))
  rw [h6,h4,show Nat.gcd 6 4=2 by decide] at div
  have meet := (Subgroup.eq_of_le_of_card_ge incl ((Nat.le_of_dvd (by decide : 0<2) div).trans h2.symm.le)).symm
  refine ⟨h6,h4,meet,?_⟩
  intro hi
  exact idpExSubgroupCountNotBot _ (by rw [h2]; decide) (meet.symm.trans hi.2.2.1)

private theorem idpExC12SubgroupsBySize (H : Subgroup idpExC12) :
    (Nat.card H=1 → H=⊥) ∧ (Nat.card H=2 → H=idpExC12Power 6) ∧
      (Nat.card H=3 → H=idpExC12Power 4) ∧ (Nat.card H=4 → H=idpExC12Power 3) ∧
      (Nat.card H=6 → H=idpExC12Power 2) ∧ (Nat.card H=12 → H=⊤) := by
  let : IsCyclic idpExC12 := isCyclic_multiplicative_iff.mpr inferInstance
  have uniqueSize (k d : ℕ) (size : Nat.card H=d) (genSize : 12 / (12 : ℕ).gcd k=d) :
      H=idpExC12Power k :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (size.trans ((idpExC12GeneratedSize k).trans genSize).symm)
  exact ⟨H.eq_bot_of_card_eq,fun h => uniqueSize 6 2 h (by decide),
    fun h => uniqueSize 4 3 h (by decide),fun h => uniqueSize 3 4 h (by decide),
    fun h => uniqueSize 2 6 h (by decide),fun h => H.eq_top_of_card_eq (h.trans idpExC12Order.symm)⟩

private theorem idpExC12OrderTwoLeOrderSix : idpExC12Power 6 ≤ idpExC12Power 2 :=
  Subgroup.zpowers_le.mpr idpExC12SixMember.1

private theorem idpExC12NoOrderTwoAndSix :
    ¬ idpExInternal (idpExC12Power 6) (idpExC12Power 2) := by
  intro hh
  have meet := hh.2.2.1
  rw [inf_eq_left.mpr idpExC12OrderTwoLeOrderSix] at meet
  exact idpExSubgroupCountNotBot _ (by rw [idpExC12GeneratedSize]; decide) meet

-- Exercise 02: the six size pairs leave four after excluding the two with a common element six.
theorem internalDirectProductEx02CyclicTwelvePairs (H K : Subgroup idpExC12) :
    idpExInternal H K ↔ (H=⊥ ∧ K=⊤) ∨ (H=⊤ ∧ K=⊥) ∨
      (H=idpExC12Power 4 ∧ K=idpExC12Power 3) ∨ (H=idpExC12Power 3 ∧ K=idpExC12Power 4) := by
  constructor
  · intro hi
    have size := (idpExCardFromInternal H K hi).trans idpExC12Order
    have div : Nat.card H∣12 := ⟨Nat.card K,size.symm⟩
    have le := Nat.le_of_dvd (by decide : 0<12) div
    have pos : 0<Nat.card H := Nat.card_pos
    have cases : Nat.card H=1 ∨ Nat.card H=2 ∨ Nat.card H=3 ∨ Nat.card H=4 ∨
        Nat.card H=6 ∨ Nat.card H=12 :=
      (by decide : ∀ a : Fin 13, 0<a.val → a.val∣12 →
        a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 ∨ a.val=6 ∨ a.val=12)
        ⟨Nat.card H,by omega⟩ pos div
    obtain ⟨h1,h2,h3,h4,h6,h12⟩ := idpExC12SubgroupsBySize H
    obtain ⟨k1,k2,k3,k4,k6,k12⟩ := idpExC12SubgroupsBySize K
    rcases cases with c1|c2|c3|c4|c6|c12
    · rw [c1] at size
      exact Or.inl ⟨h1 c1,k12 (by omega)⟩
    · rw [c2] at size
      rw [h2 c2,k6 (by omega)] at hi
      exact False.elim (idpExC12NoOrderTwoAndSix hi)
    · rw [c3] at size
      exact Or.inr (Or.inr (Or.inl ⟨h3 c3,k4 (by omega)⟩))
    · rw [c4] at size
      exact Or.inr (Or.inr (Or.inr ⟨h4 c4,k3 (by omega)⟩))
    · rw [c6] at size
      rw [h6 c6,k2 (by omega)] at hi
      exact False.elim (idpExC12NoOrderTwoAndSix (idpExInternalSymm hi))
    · rw [c12] at size
      exact Or.inr (Or.inl ⟨h12 c12,k1 (by omega)⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨inferInstance,inferInstance,by simp,by simp⟩
    · exact ⟨inferInstance,inferInstance,by simp,by simp⟩
    · exact internalDirectProductEx01CyclicTwelveSplit.2.2
    · exact idpExInternalSymm internalDirectProductEx01CyclicTwelveSplit.2.2

theorem internalDirectProductEx02AdditiveCyclicTwelvePairs (H K : AddSubgroup (ZMod 12)) :
    H ⊓ K=⊥ ∧ H ⊔ K=⊤ ↔ (H=⊥ ∧ K=⊤) ∨ (H=⊤ ∧ K=⊥) ∨
      (H=AddSubgroup.zmultiples 4 ∧ K=AddSubgroup.zmultiples 3) ∨
      (H=AddSubgroup.zmultiples 3 ∧ K=AddSubgroup.zmultiples 4) := by
  have eq := internalDirectProductEx02CyclicTwelvePairs H.toSubgroup K.toSubgroup
  constructor
  · intro hk
    have cases := eq.mp ⟨inferInstance,inferInstance,
      congrArg AddSubgroup.toSubgroup hk.1,by simpa only [OrderIso.map_sup,OrderIso.map_top] using congrArg AddSubgroup.toSubgroup hk.2⟩
    rcases cases with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨congrArg Subgroup.toAddSubgroup h,congrArg Subgroup.toAddSubgroup k⟩
    · exact Or.inr (Or.inl ⟨congrArg Subgroup.toAddSubgroup h,congrArg Subgroup.toAddSubgroup k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨congrArg Subgroup.toAddSubgroup h,congrArg Subgroup.toAddSubgroup k⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨congrArg Subgroup.toAddSubgroup h,congrArg Subgroup.toAddSubgroup k⟩))
  · intro hk
    have cases : H.toSubgroup=⊥ ∧ K.toSubgroup=⊤ ∨ H.toSubgroup=⊤ ∧ K.toSubgroup=⊥ ∨
        H.toSubgroup=idpExC12Power 4 ∧ K.toSubgroup=idpExC12Power 3 ∨
        H.toSubgroup=idpExC12Power 3 ∧ K.toSubgroup=idpExC12Power 4 := by
      rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
    have ih := eq.mpr cases
    refine ⟨congrArg Subgroup.toAddSubgroup ih.2.2.1,?_⟩
    apply AddSubgroup.toSubgroup.injective
    rw [OrderIso.map_sup,OrderIso.map_top]
    exact ih.2.2.2

end CyclicTwelveExercises

end

section

section DihedralAndQuaternionExercises

open scoped Pointwise

private abbrev idpExD6 := DihedralGroup 6
private abbrev idpExD6r : idpExD6 := DihedralGroup.r 1
private abbrev idpExD6s : idpExD6 := DihedralGroup.sr 0
private abbrev idpExD6R (i : ZMod 6) : idpExD6 := DihedralGroup.r i

private def idpExD6HTab : Finset idpExD6 := {1,idpExD6r^3}
private def idpExD6KTab : Finset idpExD6 :=
  {1,idpExD6r^2,idpExD6r^4,idpExD6r*idpExD6s,idpExD6r^3*idpExD6s,idpExD6r^5*idpExD6s}

private def idpExD6H : Subgroup idpExD6 := idpExTableSubgroup idpExD6HTab (by decide) (by decide)
private def idpExD6K : Subgroup idpExD6 := idpExTableSubgroup idpExD6KTab (by decide) (by decide)

-- The written word rules preserve the parity classes of rotations and reflections.
theorem internalDirectProductEx01HexagonWords (a b : ZMod 6) :
    idpExD6R a*idpExD6R b=idpExD6R (a+b) ∧
    idpExD6R a*(idpExD6R b*idpExD6s)=idpExD6R (a+b)*idpExD6s ∧
    (idpExD6R a*idpExD6s)*idpExD6R b=idpExD6R (a-b)*idpExD6s ∧
    (idpExD6R a*idpExD6s)*(idpExD6R b*idpExD6s)=idpExD6R (a-b) := by
  refine ⟨rfl,?_,?_,?_⟩ <;>
    simp only [DihedralGroup.r_mul_sr,DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr,zero_sub,DihedralGroup.sr.injEq,DihedralGroup.r.injEq] <;> ring

theorem internalDirectProductEx01HexagonNamedFactors :
    Subgroup.zpowers (idpExD6r^3) = idpExD6H ∧
    Subgroup.closure ({idpExD6r^2,idpExD6r*idpExD6s} : Set idpExD6) = idpExD6K := by
  constructor
  · apply idpExPowersTable _ _ (show idpExD6r^3∈idpExD6HTab by decide)
    intro x hx
    obtain ⟨k,hk⟩ :=
      (by decide : ∀ x∈idpExD6HTab, ∃ k : Fin 2, (idpExD6r^3)^k.val=x) x hx
    exact ⟨k.val,hk⟩
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      rcases (show x=idpExD6r^2 ∨ x=idpExD6r*idpExD6s from hx) with rfl | rfl
      · exact (by decide : idpExD6r^2∈idpExD6KTab)
      · exact (by decide : idpExD6r*idpExD6s∈idpExD6KTab)
    · intro x hx
      let S := Subgroup.closure ({idpExD6r^2,idpExD6r*idpExD6s} : Set idpExD6)
      have hr : idpExD6r^2∈S := Subgroup.subset_closure (by simp)
      have hs : idpExD6r*idpExD6s∈S := Subgroup.subset_closure (by simp)
      obtain ⟨k,e|e⟩ := (by decide : ∀ x∈idpExD6KTab, ∃ k : Fin 3,
        (idpExD6r^2)^k.val=x ∨ (idpExD6r^2)^k.val*(idpExD6r*idpExD6s)=x) x hx
      · exact e ▸ S.pow_mem hr _
      · exact e ▸ S.mul_mem (S.pow_mem hr _) hs

theorem internalDirectProductEx01HexagonSplit :
    idpExD6H ≤ Subgroup.center idpExD6 ∧ idpExD6K.index=2 ∧ idpExInternal idpExD6H idpExD6K := by
  have hc : idpExD6H ≤ Subgroup.center idpExD6 := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    exact (by decide : ∀ x∈idpExD6HTab, ∀ g : idpExD6, g*x=x*g) x hx
  have h2 : Nat.card idpExD6H=2 := (idpExTableCard _ _ _).trans (by decide)
  have h6 : Nat.card idpExD6K=6 := (idpExTableCard _ _ _).trans (by decide)
  have card : Nat.card idpExD6=12 := DihedralGroup.nat_card
  have index : idpExD6K.index=2 := by
    have eq := idpExD6K.card_mul_index
    rw [h6,card] at eq
    omega
  let : idpExD6H.Normal := Subgroup.normal_of_le_center hc
  let : idpExD6K.Normal := Subgroup.normal_of_index_eq_two index
  have meet : idpExD6H ⊓ idpExD6K=⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    exact (by decide : ∀ x∈idpExD6HTab, x∈idpExD6KTab → x=1) x hx.1 hx.2
  exact ⟨hc,index,idpExInternalByMeetAndCard _ _ meet (by rw [h2,h6,card])⟩

private abbrev idpExD4 := DihedralGroup 4
private abbrev idpExD4r : idpExD4 := DihedralGroup.r 1
private abbrev idpExD4s : idpExD4 := DihedralGroup.sr 0
private def idpExD4STab : Finset idpExD4 := {1,idpExD4s}
private def idpExD4K : Subgroup idpExD4 := idpExTableSubgroup idpExD4STab (by decide) (by decide)

theorem internalDirectProductEx01SquareSemidirectWitness :
    Subgroup.zpowers idpExD4s=idpExD4K ∧
      (Subgroup.zpowers idpExD4r ⊓ idpExD4K)=⊥ ∧
      (↑(Subgroup.zpowers idpExD4r) : Set idpExD4) * (idpExD4K : Set idpExD4)=Set.univ ∧
      idpExD4r*idpExD4s*idpExD4r⁻¹=idpExD4r^2*idpExD4s ∧
      ¬ idpExD4K.Normal ∧ ¬ idpExInternal (Subgroup.zpowers idpExD4r) idpExD4K := by
  have powers : Subgroup.zpowers idpExD4s=idpExD4K := by
    apply idpExPowersTable _ _ (show idpExD4s∈idpExD4STab by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x∈idpExD4STab, ∃ k : Fin 2, idpExD4s^k.val=x) x hx
    exact ⟨k.val,hk⟩
  have rcard : Nat.card (Subgroup.zpowers idpExD4r)=4 := by
    rw [Nat.card_zpowers]
    exact DihedralGroup.orderOf_r_one
  have scard : Nat.card idpExD4K=2 := (idpExTableCard _ _ _).trans (by decide)
  have meet : Subgroup.zpowers idpExD4r ⊓ idpExD4K=⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have h : x∈idpExD4STab := hx.2
    simp only [idpExD4STab,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Subgroup.one_mem _
    · obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hx.1
      rw [DihedralGroup.r_zpow] at hn
      cases hn
  have full := idpExProductAllByCard _ _ meet (by rw [rcard,scard,DihedralGroup.nat_card])
  have conj : idpExD4r*idpExD4s*idpExD4r⁻¹=idpExD4r^2*idpExD4s := by decide
  have notNormal : ¬ idpExD4K.Normal := by
    intro norm
    have mem := norm.conj_mem idpExD4s
      (show idpExD4s∈idpExD4STab from by decide) idpExD4r
    rw [conj] at mem
    exact (by decide : idpExD4r^2*idpExD4s∉idpExD4STab) mem
  exact ⟨powers,meet,full,conj,notNormal,fun h => notNormal h.2.1⟩

private abbrev idpExQ8 := QuaternionGroup 2
private abbrev idpExQi : idpExQ8 := QuaternionGroup.a 1
private abbrev idpExQj : idpExQ8 := QuaternionGroup.xa 0
private abbrev idpExQMinus : idpExQ8 := QuaternionGroup.a 2
private def idpExQiTab : Finset idpExQ8 := {1,idpExQi,idpExQi^2,idpExQi^3}
private def idpExQjTab : Finset idpExQ8 := {1,idpExQj,idpExQj^2,idpExQj^3}
private def idpExQH := idpExTableSubgroup idpExQiTab (by decide) (by decide)
private def idpExQK := idpExTableSubgroup idpExQjTab (by decide) (by decide)

theorem internalDirectProductEx01QuaternionIntersection :
    (∀ x : idpExQ8, x∈Subgroup.zpowers idpExQi ⊓ Subgroup.zpowers idpExQj ↔ x=1 ∨ x=idpExQMinus) ∧
      ¬ idpExInternal (Subgroup.zpowers idpExQi) (Subgroup.zpowers idpExQj) := by
  have i : Subgroup.zpowers idpExQi=idpExQH := by
    apply idpExPowersTable _ _ (show idpExQi∈idpExQiTab by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x∈idpExQiTab, ∃ k : Fin 4, idpExQi^k.val=x) x hx
    exact ⟨k.val,hk⟩
  have j : Subgroup.zpowers idpExQj=idpExQK := by
    apply idpExPowersTable _ _ (show idpExQj∈idpExQjTab by decide)
    intro x hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x∈idpExQjTab, ∃ k : Fin 4, idpExQj^k.val=x) x hx
    exact ⟨k.val,hk⟩
  have eq (x : idpExQ8) : x∈Subgroup.zpowers idpExQi ⊓ Subgroup.zpowers idpExQj ↔ x=1 ∨ x=idpExQMinus := by
    rw [i,j]
    change x∈idpExQiTab ∧ x∈idpExQjTab ↔ _
    decide +revert
  refine ⟨eq,?_⟩
  intro hi
  have h := (eq idpExQMinus).mpr (Or.inr rfl)
  rw [hi.2.2.1] at h
  exact (by decide : idpExQMinus≠1) (Subgroup.mem_bot.mp h)

end DihedralAndQuaternionExercises

end

section

section SymmetricThreeExercises

open scoped Pointwise

private abbrev idpExS3T : idpExS3 := Equiv.swap 0 1
private abbrev idpExS3U : idpExS3 := Equiv.swap 0 2
private abbrev idpExS3V : idpExS3 := Equiv.swap 1 2
private abbrev idpExS3a : idpExS3 := idpExS3T*idpExS3V
private abbrev idpExA3 := alternatingGroup (Fin 3)

private def idpExS3TTab : Finset idpExS3 := {1,idpExS3T}
private def idpExS3UTab : Finset idpExS3 := {1,idpExS3U}
private def idpExS3K : Subgroup idpExS3 := idpExTableSubgroup idpExS3TTab (by decide) (by decide)
private def idpExS3K' : Subgroup idpExS3 := idpExTableSubgroup idpExS3UTab (by decide) (by decide)

private theorem idpExS3KAsPowers : Subgroup.zpowers idpExS3T=idpExS3K := by
  apply idpExPowersTable _ _ (show idpExS3T∈idpExS3TTab by decide)
  intro x hx
  obtain ⟨k,he⟩ := (by decide : ∀ x∈idpExS3TTab, ∃ k : Fin 2, idpExS3T^k.val=x) x hx
  exact ⟨k.val,he⟩

private theorem idpExS3UAsPowers : Subgroup.zpowers idpExS3U=idpExS3K' := by
  apply idpExPowersTable _ _ (show idpExS3U∈idpExS3UTab by decide)
  intro x hx
  obtain ⟨k,he⟩ := (by decide : ∀ x∈idpExS3UTab, ∃ k : Fin 2, idpExS3U^k.val=x) x hx
  exact ⟨k.val,he⟩

private theorem idpExA3Card : Nat.card idpExA3=3 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

private theorem idpExS3Card : Nat.card idpExS3=6 := by
  rw [Nat.card_perm,Nat.card_fin]
  decide

private theorem idpExA3KMeet : idpExA3 ⊓ idpExS3K=⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have l : x∈idpExS3TTab := hx.2
  simp only [idpExS3TTab,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl | rfl
  · exact Subgroup.one_mem _
  · have sign := Equiv.Perm.mem_alternatingGroup.mp hx.1
    exact False.elim ((by decide : Equiv.Perm.sign idpExS3T ≠ 1) sign)

private theorem idpExS3KNotNormal : ¬ idpExS3K.Normal := by
  intro norm
  have h := norm.conj_mem idpExS3T (show idpExS3T∈idpExS3TTab by decide) idpExS3U
  have eq : idpExS3U*idpExS3T*idpExS3U⁻¹=idpExS3V := by decide
  rw [eq] at h
  exact (by decide : idpExS3V∉idpExS3TTab) h

private theorem idpExA3KFull : (idpExA3 : Set idpExS3) * (idpExS3K : Set idpExS3)=Set.univ :=
  idpExProductAllByCard _ _ idpExA3KMeet (by
    rw [idpExA3Card,idpExS3Card,show Nat.card idpExS3K=2 from (idpExTableCard _ _ _).trans (by decide)])

private theorem idpExCycleEven : idpExS3a ∈ idpExA3 :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)

-- Exercise 05: the mixed products give unique expressions but the transposition and cycle do not commute.
theorem internalDirectProductEx05SymmetricThreeFlaw :
    idpExA3.index=2 ∧ idpExA3.Normal ∧ idpExA3 ⊓ idpExS3K=⊥ ∧
      (idpExA3 : Set idpExS3) * (idpExS3K : Set idpExS3)=Set.univ ∧
      Function.Bijective (fun p : idpExA3 × idpExS3K => p.1.val*p.2.val) ∧
      ¬ idpExS3K.Normal ∧ idpExS3T*idpExS3a=idpExS3V ∧ idpExS3a*idpExS3T=idpExS3U ∧
      ¬ FactorsCommute idpExA3 idpExS3K := by
  have ind : idpExA3.index=2 := alternatingGroup.index_eq_two
  refine ⟨ind,Subgroup.normal_of_index_eq_two ind,idpExA3KMeet,idpExA3KFull,
    ⟨(uniqueRepresentationIffTrivialMeet _ _).mpr idpExA3KMeet,
      (multiplyFactorsOntoIffProduct _ _).mpr idpExA3KFull⟩,
    idpExS3KNotNormal,by decide,by decide,?_⟩
  intro commute
  have eq := (commute idpExS3a idpExCycleEven idpExS3T
    (show idpExS3T∈idpExS3TTab by decide)).eq
  exact (by decide : idpExS3a*idpExS3T≠idpExS3T*idpExS3a) eq

theorem internalDirectProductEx05ProductMapNotHom :
    ¬ ∃ f : idpExA3 × idpExS3K →* idpExS3, ∀ p : idpExA3 × idpExS3K, f p=p.1.val*p.2.val := by
  rintro ⟨f,h⟩
  exact internalDirectProductEx05SymmetricThreeFlaw.2.2.2.2.2.2.2.2
    (binaryCommutationByMultiplicationHom _ _ f (fun a b => h (a,b)))

private abbrev idpExS3C2 := idpExS3 × idpExC 2
private abbrev idpExC2a : idpExC 2 := Multiplicative.ofAdd 1

private abbrev idpExS3Coord := (⊤ : Subgroup idpExS3).prod (⊥ : Subgroup (idpExC 2))
private abbrev idpExC2Coord := (⊥ : Subgroup idpExS3).prod (⊤ : Subgroup (idpExC 2))

theorem internalDirectProductEx01ExternalFactorsInside :
    Subgroup.zpowers ((1,idpExC2a) : idpExS3C2)=idpExC2Coord ∧
      idpExInternal idpExS3Coord idpExC2Coord := by
  refine ⟨?_,⟨inferInstance,inferInstance,?_,?_⟩⟩
  · refine idpExPowersTable ((1,idpExC2a) : idpExS3C2) idpExC2Coord ?_ ?_
    · exact ⟨Subgroup.one_mem _,Subgroup.mem_top _⟩
    rintro ⟨g,c⟩ h
    have e : g=1 := Subgroup.mem_bot.mp h.1
    subst g
    obtain ⟨k,hk⟩ := (by decide : ∀ c : idpExC 2, ∃ k : Fin 2, idpExC2a^k.val=c) c
    exact ⟨k.val,Prod.ext (one_pow k.val) hk⟩
  · apply le_antisymm ?_ bot_le
    intro x hx
    exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp hx.2.1) (Subgroup.mem_bot.mp hx.1.2))
  · apply le_antisymm le_top
    rintro ⟨g,c⟩ _
    change (g,c)∈((idpExS3Coord ⊔ idpExC2Coord : Subgroup idpExS3C2) : Set idpExS3C2)
    rw [Subgroup.mul_normal]
    exact ⟨(g,1),⟨Subgroup.mem_top _,Subgroup.one_mem _⟩,(1,c),⟨Subgroup.one_mem _,Subgroup.mem_top _⟩,
      Prod.ext (mul_one _) (one_mul _)⟩

private abbrev idpExEvenCoordinate := idpExA3.prod (⊤ : Subgroup (idpExC 2))
private def idpExMixedTable : Finset idpExS3C2 := {1,(idpExS3T,idpExC2a)}
private def idpExMixedK : Subgroup idpExS3C2 := idpExTableSubgroup idpExMixedTable (by decide) (by decide)

theorem internalDirectProductEx01MixedCoordinateNotNormal :
    Subgroup.zpowers ((idpExS3T,idpExC2a) : idpExS3C2)=idpExMixedK ∧
      idpExEvenCoordinate.index=2 ∧ idpExEvenCoordinate.Normal ∧
      idpExEvenCoordinate ⊓ idpExMixedK=⊥ ∧
      (idpExEvenCoordinate : Set idpExS3C2) * (idpExMixedK : Set idpExS3C2)=Set.univ ∧
      ¬ idpExMixedK.Normal ∧ ¬ idpExInternal idpExEvenCoordinate idpExMixedK := by
  have powers : Subgroup.zpowers ((idpExS3T,idpExC2a) : idpExS3C2)=idpExMixedK := by
    apply idpExPowersTable _ _ (show (idpExS3T,idpExC2a)∈idpExMixedTable by decide)
    intro x hx
    rcases (by decide : ∀ x∈idpExMixedTable,
      ((idpExS3T,idpExC2a) : idpExS3C2)^0=x ∨ ((idpExS3T,idpExC2a) : idpExS3C2)^1=x) x hx with hk|hk
    · exact ⟨0,hk⟩
    · exact ⟨1,hk⟩
  have meet : idpExEvenCoordinate ⊓ idpExMixedK=⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have r : x∈idpExMixedTable := hx.2
    simp only [idpExMixedTable,Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl | rfl
    · exact Subgroup.one_mem _
    · have h := Equiv.Perm.mem_alternatingGroup.mp hx.1.1
      exact False.elim ((by decide : Equiv.Perm.sign idpExS3T≠1) h)
  have size : Nat.card idpExEvenCoordinate=6 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,idpExA3Card,
      Subgroup.card_top,show Nat.card (idpExC 2)=2 from Nat.card_zmod 2]
  have ambient : Nat.card idpExS3C2=12 := by
    rw [Nat.card_prod,idpExS3Card,show Nat.card (idpExC 2)=2 from Nat.card_zmod 2]
  have i : idpExEvenCoordinate.index=2 := by
    have h := idpExEvenCoordinate.card_mul_index
    rw [size,ambient] at h
    omega
  have full := idpExProductAllByCard _ _ meet (by
    rw [size,ambient,show Nat.card idpExMixedK=2 from (idpExTableCard _ _ _).trans (by decide)])
  have bad : ¬ idpExMixedK.Normal := by
    intro norm
    have m := norm.conj_mem (idpExS3T,idpExC2a) (show (idpExS3T,idpExC2a)∈idpExMixedTable by decide)
      (idpExS3U,1)
    have conj : ((idpExS3U,1) : idpExS3C2)*(idpExS3T,idpExC2a)*(idpExS3U,1)⁻¹=
        (idpExS3V,idpExC2a) := by decide
    rw [conj] at m
    exact (by decide : (idpExS3V,idpExC2a)∉idpExMixedTable) m
  exact ⟨powers,i,Subgroup.normal_of_index_eq_two i,meet,full,bad,fun h => bad h.2.1⟩

theorem internalDirectProductEx07TranspositionsWitness :
    idpExS3K ⊓ idpExS3K'=⊥ ∧ Nat.card idpExS3=6 ∧
      idpExS3T*idpExS3U=idpExS3a⁻¹ ∧ idpExS3U*idpExS3T=idpExS3a ∧
      ¬ FactorsCommute (Subgroup.zpowers idpExS3T) (Subgroup.zpowers idpExS3U) := by
  have meet : idpExS3K ⊓ idpExS3K'=⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    exact (by decide : ∀ x∈idpExS3TTab, x∈idpExS3UTab → x=1) x hx.1 hx.2
  refine ⟨meet,idpExS3Card,by decide,by decide,?_⟩
  intro c
  exact (by decide : idpExS3T*idpExS3U≠idpExS3U*idpExS3T)
    (c _ (Subgroup.mem_zpowers _) _ (Subgroup.mem_zpowers _)).eq

theorem internalDirectProductEx07OneNormalWitness :
    idpExA3.Normal ∧ idpExA3 ⊓ Subgroup.zpowers idpExS3T=⊥ ∧
      ¬ FactorsCommute idpExA3 (Subgroup.zpowers idpExS3T) := by
  rw [idpExS3KAsPowers]
  exact ⟨internalDirectProductEx05SymmetricThreeFlaw.2.1,idpExA3KMeet,
    internalDirectProductEx05SymmetricThreeFlaw.2.2.2.2.2.2.2.2⟩

private theorem idpExPrimeCardAbelian {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (h : Nat.card G=p) : ∀ x y : G, x*y=y*x := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic G := isCyclic_of_prime_card h
  exact IsCyclic.isMulCommutative.is_comm.comm

theorem internalDirectProductEx07NoSmaller {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 6) : ∀ x y : G, x*y=y*x := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cases : Nat.card G=1 ∨ Nat.card G=2 ∨ Nat.card G=3 ∨ Nat.card G=4 ∨ Nat.card G=5 := by omega
  rcases cases with h1|h2|h3|h4|h5
  · intro x y
    exact (Nat.card_eq_one_iff_unique.mp h1).1.elim _ _
  · exact idpExPrimeCardAbelian (by decide) h2
  · exact idpExPrimeCardAbelian (by decide) h3
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=2) h4).is_comm.comm
  · exact idpExPrimeCardAbelian (by decide) h5

end SymmetricThreeExercises

end

section

section PrimeOrderComplementCounts

open scoped BigOperators

private abbrev idpExCpSquared (p : ℕ) := idpExC p × idpExC p
private abbrev idpExLine (p : ℕ) :=
  {H : Subgroup (idpExCpSquared p) // Nat.card H=p}

private theorem idpExCpSquaredCard (p : ℕ) :
    Nat.card (idpExCpSquared p)=p*p := by
  rw [Nat.card_prod]
  exact congrArg₂ Nat.mul (Nat.card_zmod p) (Nat.card_zmod p)

private theorem idpExCpOrderOfNonidentity (p : ℕ) [Fact p.Prime] (x : idpExCpSquared p)
    (hx : x≠1) : orderOf x=p := by
  apply orderOf_eq_prime ?_ hx
  change (x.1^p,x.2^p)=(1,1)
  have hc : Nat.card (idpExC p)=p := Nat.card_zmod p
  apply Prod.ext
  · change x.1 ^ p = 1
    have h := pow_card_eq_one' (x := x.1)
    rwa [hc] at h
  · change x.2 ^ p = 1
    have h := pow_card_eq_one' (x := x.2)
    rwa [hc] at h

private theorem idpExPowersAreTheirLine (p : ℕ) [Fact p.Prime] (H : idpExLine p)
    (x : idpExCpSquared p) (hx : x∈H.val) (hne : x≠1) : Subgroup.zpowers x=H.val := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
  rw [Nat.card_zpowers,idpExCpOrderOfNonidentity p x hne,H.property]

private theorem idpExNonidentityCount (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G // x≠1} = Nat.card G-1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  rw [Fintype.card_subtype_eq]

-- Exercise 03: each nonidentity element belongs to its unique subgroup of order p.
private noncomputable def idpExPrimeLinePartition (p : ℕ) [Fact p.Prime] :
    (Σ H : idpExLine p, {x : H.val // x≠1}) ≃ {x : idpExCpSquared p // x≠1} := by
  let f (z : Σ H : idpExLine p, {x : H.val // x≠1}) : {x : idpExCpSquared p // x≠1} :=
    ⟨z.2.val.val,fun he => z.2.property (Subtype.ext he)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨H,⟨⟨x,hx⟩,hne⟩⟩ ⟨K,⟨⟨y,hy⟩,hyn⟩⟩ same
    have eq : x=y := congrArg Subtype.val same
    subst y
    have xne : x≠1 := fun h => hne (Subtype.ext h)
    have hK : H=K := Subtype.ext ((idpExPowersAreTheirLine p H x hx xne).symm.trans
      (idpExPowersAreTheirLine p K x hy xne))
    subst K
    rfl
  · intro x
    let H : idpExLine p := ⟨Subgroup.zpowers x.val,
      (Nat.card_zpowers x.val).trans (idpExCpOrderOfNonidentity p x.val x.property)⟩
    exact ⟨⟨H,⟨⟨x.val,Subgroup.mem_zpowers _⟩,fun h => x.property (congrArg Subtype.val h)⟩⟩,rfl⟩

theorem internalDirectProductEx03NumberOfPrimeSubgroups (p : ℕ) [Fact p.Prime] :
    Nat.card (idpExLine p)=p+1 := by
  classical
  have hp := Fact.out (p:=p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fintype (idpExLine p) := Fintype.ofFinite _
  have total := Nat.card_congr (idpExPrimeLinePartition p)
  rw [Nat.card_sigma,idpExNonidentityCount,idpExCpSquaredCard] at total
  have individual (H : idpExLine p) : Nat.card {x : H.val // x≠1}=p-1 := by
    rw [idpExNonidentityCount,H.property]
  simp_rw [individual] at total
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at total
  have factor : p*p-1=(p+1)*(p-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,add_mul,one_mul]
    omega
  exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) (total.trans factor)

private theorem idpExDistinctLinesComplement (p : ℕ) [Fact p.Prime] (H K : idpExLine p)
    (ne : H≠K) : idpExInternal H.val K.val := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  have div := (Subgroup.card_dvd_of_le (inf_le_left : H.val ⊓ K.val ≤ H.val)).trans
    (show Nat.card H.val ∣ p from H.property.symm ▸ dvd_rfl)
  have pPrime := Fact.out (p:=p.Prime)
  have meet : H.val ⊓ K.val=⊥ := by
    rcases (Nat.dvd_prime pPrime).mp div with h1 | hP
    · exact (H.val ⊓ K.val).eq_bot_of_card_eq h1
    · have hH := Subgroup.eq_of_le_of_card_ge (inf_le_left : H.val ⊓ K.val ≤ H.val)
        (H.property.trans hP.symm).le
      have hK := Subgroup.eq_of_le_of_card_ge (inf_le_right : H.val ⊓ K.val ≤ K.val)
        (K.property.trans hP.symm).le
      exact False.elim (ne (Subtype.ext (hH.symm.trans hK)))
  exact idpExInternalByMeetAndCard _ _ meet (by rw [H.property,K.property,idpExCpSquaredCard])

private theorem idpExComplementOfLineIsOtherLine (p : ℕ) [Fact p.Prime] (H : idpExLine p)
    (K : Subgroup (idpExCpSquared p)) (split : idpExInternal H.val K) :
    ∃ h : Nat.card K=p, (⟨K,h⟩ : idpExLine p)≠H := by
  have hp := Fact.out (p:=p.Prime)
  have size := idpExCardFromInternal _ _ split
  rw [H.property,idpExCpSquaredCard] at size
  have h := Nat.eq_of_mul_eq_mul_left hp.pos size
  refine ⟨h,?_⟩
  intro he
  have pairs : K=H.val := congrArg Subtype.val he
  have bad := split.2.2.1
  rw [pairs,inf_idem] at bad
  exact idpExSubgroupCountNotBot _ (by rw [H.property]; exact hp.ne_one) bad

private noncomputable def idpExFixedLineComplements (p : ℕ) [Fact p.Prime] (H : idpExLine p) :
    {K : idpExLine p // K≠H} ≃ {K : Subgroup (idpExCpSquared p) // idpExInternal H.val K} := by
  let f (K : {K : idpExLine p // K≠H}) : {K : Subgroup (idpExCpSquared p) // idpExInternal H.val K} :=
    ⟨K.val.val,idpExDistinctLinesComplement p H K.val K.property.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {K : Subgroup (idpExCpSquared p) // idpExInternal H.val K} => z.val) he
  · intro K
    obtain ⟨size,different⟩ := idpExComplementOfLineIsOtherLine p H K.val K.property
    exact ⟨⟨⟨K.val,size⟩,different⟩,rfl⟩

private theorem idpExOtherLinesCard (p : ℕ) [Fact p.Prime] (H : idpExLine p) :
    Nat.card {K : idpExLine p // K≠H}=p := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let : Fintype (idpExLine p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card,internalDirectProductEx03NumberOfPrimeSubgroups]
  exact Nat.add_sub_cancel p 1

theorem internalDirectProductEx03FixedPrimeComplements (p : ℕ) [Fact p.Prime] (H : idpExLine p) :
    Nat.card {K : Subgroup (idpExCpSquared p) // idpExInternal H.val K}=p :=
  (Nat.card_congr (idpExFixedLineComplements p H).symm).trans (idpExOtherLinesCard p H)

private theorem idpExPairClassification (p : ℕ) [Fact p.Prime]
    (H K : Subgroup (idpExCpSquared p)) (hi : idpExInternal H K) :
    (H=⊥ ∧ K=⊤) ∨ (H=⊤ ∧ K=⊥) ∨
      ∃ (h : Nat.card H=p) (k : Nat.card K=p), (⟨K,k⟩ : idpExLine p)≠⟨H,h⟩ := by
  have hp := Fact.out (p:=p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  have card : Nat.card (idpExCpSquared p)=p^2 := (idpExCpSquaredCard p).trans (pow_two p).symm
  have div := H.card_subgroup_dvd_card
  rw [card] at div
  obtain ⟨i,hiBound,hiCard⟩ := (Nat.dvd_prime_pow hp).mp div
  have product := idpExCardFromInternal H K hi
  rw [idpExCpSquaredCard] at product
  interval_cases i
  · rw [pow_zero] at hiCard
    have one := H.eq_bot_of_card_eq hiCard
    rw [hiCard,one_mul] at product
    exact Or.inl ⟨one,K.eq_top_of_card_eq (product.trans (idpExCpSquaredCard p).symm)⟩
  · rw [pow_one] at hiCard
    exact Or.inr (Or.inr ⟨hiCard,idpExComplementOfLineIsOtherLine p ⟨H,hiCard⟩ K hi⟩)
  · have full := H.eq_top_of_card_eq (hiCard.trans card.symm)
    have size : Nat.card H=p*p := hiCard.trans (pow_two p)
    rw [size] at product
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
      (product.trans (Nat.mul_one _).symm)
    exact Or.inr (Or.inl ⟨full,K.eq_bot_of_card_eq eq⟩)

private abbrev idpExOrderedProductPairs (p : ℕ) :=
  {z : Subgroup (idpExCpSquared p) × Subgroup (idpExCpSquared p) // idpExInternal z.1 z.2}

private abbrev idpExOrderedDifferentLines (p : ℕ) := Σ H : idpExLine p, {K : idpExLine p // K≠H}

private noncomputable def idpExPrimeOrderedPairs (p : ℕ) [Fact p.Prime] :
    Bool ⊕ idpExOrderedDifferentLines p ≃ idpExOrderedProductPairs p := by
  have hp := Fact.out (p:=p.Prime)
  let left : idpExOrderedProductPairs p := ⟨(⊥,⊤),⟨inferInstance,inferInstance,by simp,by simp⟩⟩
  let right : idpExOrderedProductPairs p := ⟨(⊤,⊥),⟨inferInstance,inferInstance,by simp,by simp⟩⟩
  let f : Bool ⊕ idpExOrderedDifferentLines p → idpExOrderedProductPairs p :=
    Sum.elim (fun b => if b then right else left)
      (fun z => ⟨(z.1.val,z.2.val.val),idpExDistinctLinesComplement p z.1 z.2.val z.2.property.symm⟩)
  have cardNotTriv : Nat.card (idpExCpSquared p) ≠ 1 := by
    rw [idpExCpSquaredCard]
    intro eq
    have bound : 4 ≤ p*p := Nat.mul_le_mul hp.two_le hp.two_le
    omega
  have lr : left ≠ right := by
    intro he
    have eq : (⊥ : Subgroup (idpExCpSquared p))=⊤ :=
      congrArg (fun z : idpExOrderedProductPairs p => z.val.1) he
    have hc := congrArg (fun A : Subgroup (idpExCpSquared p) => Nat.card A) eq
    rw [Subgroup.card_bot,Subgroup.card_top] at hc
    exact cardNotTriv hc.symm
  have noMix (b : Bool) (z : idpExOrderedDifferentLines p) : f (Sum.inl b) ≠ f (Sum.inr z) := by
    intro he
    have eq := congrArg (fun z : idpExOrderedProductPairs p => Nat.card z.val.1) he
    cases b
    · change Nat.card (⊥ : Subgroup (idpExCpSquared p)) = Nat.card z.1.val at eq
      rw [Subgroup.card_bot,z.1.property] at eq
      exact hp.ne_one eq.symm
    · change Nat.card (⊤ : Subgroup (idpExCpSquared p)) = Nat.card z.1.val at eq
      rw [Subgroup.card_top,idpExCpSquaredCard,z.1.property] at eq
      have n := Nat.eq_of_mul_eq_mul_left hp.pos (eq.trans (Nat.mul_one _).symm)
      exact hp.ne_one n
  apply Equiv.ofBijective f
  constructor
  · rintro (a|⟨H,K⟩) (b|⟨L,M⟩) he
    · cases a <;> cases b
      · rfl
      · exact False.elim (lr he)
      · exact False.elim (lr he.symm)
      · rfl
    · exact False.elim (noMix _ _ he)
    · exact False.elim (noMix _ _ he.symm)
    · have first : H=L := Subtype.ext (congrArg (fun z : idpExOrderedProductPairs p => z.val.1) he)
      subst L
      have second : K=M :=
        Subtype.ext (Subtype.ext (congrArg (fun z : idpExOrderedProductPairs p => z.val.2) he))
      subst M
      rfl
  · rintro ⟨⟨H,K⟩,hk⟩
    rcases idpExPairClassification p H K hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨h,k,ne⟩
    · exact ⟨Sum.inl false,rfl⟩
    · exact ⟨Sum.inl true,rfl⟩
    · exact ⟨Sum.inr ⟨⟨H,h⟩,⟨⟨K,k⟩,ne⟩⟩,rfl⟩

theorem internalDirectProductEx03PrimeOrderedPairCount (p : ℕ) [Fact p.Prime] :
    Nat.card (idpExOrderedProductPairs p)=p*(p+1)+2 := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let : Fintype (idpExLine p) := Fintype.ofFinite _
  rw [Nat.card_congr (idpExPrimeOrderedPairs p).symm,Nat.card_sum,Nat.card_sigma]
  simp_rw [idpExOtherLinesCard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,internalDirectProductEx03NumberOfPrimeSubgroups]
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hb]
  change 2+(p+1)*p=p*(p+1)+2
  ac_rfl

theorem internalDirectProductEx03AtThree :
    Nat.card (idpExOrderedProductPairs 3)=14 ∧
      ∀ H : idpExLine 3, Nat.card {K : Subgroup (idpExCpSquared 3) // idpExInternal H.val K}=3 :=
  ⟨internalDirectProductEx03PrimeOrderedPairCount 3,internalDirectProductEx03FixedPrimeComplements 3⟩

end PrimeOrderComplementCounts

end

section

section SwappedQuotientFactors

variable {G : Type*} [Group G]

private def idpExQuotientByTrivial (H N : Subgroup G) [(N.subgroupOf H).Normal]
    (e : N = ⊥) : H ⧸ N.subgroupOf H ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq (by rw [e,Subgroup.bot_subgroupOf])).trans
    QuotientGroup.quotientBot

theorem internalDirectProductEx08DenominatorsFromTrivialMeet (H K N M : Subgroup G)
    (meet : H ⊓ K = ⊥) (nh : N ≤ H) (nk : N ≤ K) (mh : M ≤ H) (mk : M ≤ K) :
    N = ⊥ ∧ M = ⊥ := by
  constructor
  · exact le_bot_iff.mp (meet ▸ le_inf nh nk)
  · exact le_bot_iff.mp (meet ▸ le_inf mh mk)

def internalDirectProductEx08InternalSwap (H K N M : Subgroup G)
    [(N.subgroupOf H).Normal] [(M.subgroupOf K).Normal]
    [(M.subgroupOf H).Normal] [(N.subgroupOf K).Normal]
    (meet : H ⊓ K = ⊥) (nh : N ≤ H) (nk : N ≤ K) (mh : M ≤ H) (mk : M ≤ K) :
    (H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K) ≃*
      (H ⧸ M.subgroupOf H) × (K ⧸ N.subgroupOf K) :=
  let trivial := internalDirectProductEx08DenominatorsFromTrivialMeet H K N M meet nh nk mh mk
  ((idpExQuotientByTrivial H N trivial.1).prodCongr
    (idpExQuotientByTrivial K M trivial.2)).trans
    (((idpExQuotientByTrivial H M trivial.2).prodCongr
    (idpExQuotientByTrivial K N trivial.1)).symm)

def internalDirectProductEx08SameNumerator (H N M : Subgroup G)
    [(N.subgroupOf H).Normal] [(M.subgroupOf H).Normal] :
    (H ⧸ N.subgroupOf H) × (H ⧸ M.subgroupOf H) ≃*
      (H ⧸ M.subgroupOf H) × (H ⧸ N.subgroupOf H) :=
  MulEquiv.prodComm

def internalDirectProductEx08SameDenominator (H K N : Subgroup G)
    [(N.subgroupOf H).Normal] [(N.subgroupOf K).Normal] :
    (H ⧸ N.subgroupOf H) × (K ⧸ N.subgroupOf K) ≃*
      (H ⧸ N.subgroupOf H) × (K ⧸ N.subgroupOf K) :=
  MulEquiv.refl _

private theorem idpExRelativeLagrange (H N : Subgroup G)
    (inc : N ≤ H) : Nat.card N * Nat.card (H ⧸ N.subgroupOf H) = Nat.card H := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv]
  exact (N.subgroupOf H).card_mul_index

private theorem idpExCrossLagrange (H K N M : Subgroup G) (nh : N ≤ H) (mk : M ≤ K) :
    (Nat.card N * Nat.card M) * Nat.card ((H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K)) =
      Nat.card H * Nat.card K := by
  rw [Nat.card_prod]
  calc
    _ = (Nat.card N * Nat.card (H ⧸ N.subgroupOf H)) *
          (Nat.card M * Nat.card (K ⧸ M.subgroupOf K)) := by ac_rfl
    _ = _ := by rw [idpExRelativeLagrange H N nh,idpExRelativeLagrange K M mk]

private theorem idpExIsCyclicOfSmallCard (A : Type*) [Group A] [Finite A]
    (small : Nat.card A < 4) : IsCyclic A := by
  have pos : 0 < Nat.card A := Nat.card_pos
  have possibilities : Nat.card A = 1 ∨ Nat.card A = 2 ∨ Nat.card A = 3 := by omega
  rcases possibilities with one | two | three
  · let : Subsingleton A := (Nat.card_eq_one_iff_unique.mp one).1
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨1,Subsingleton.elim _ _⟩
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact isCyclic_of_prime_card two
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact isCyclic_of_prime_card three

theorem internalDirectProductEx08SmallOrders (H K N M : Subgroup G) [Finite H] [Finite K]
    (nh : N ≤ H) (nk : N ≤ K) (mh : M ≤ H) (mk : M ≤ K)
    (small : Nat.card H * Nat.card K < 4 * (Nat.card N * Nat.card M)) :
    Nat.card ((H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K)) =
      Nat.card ((H ⧸ M.subgroupOf H) × (K ⧸ N.subgroupOf K)) ∧
    Nat.card ((H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K)) < 4 := by
  have right := idpExCrossLagrange H K M N mh nk
  rw [mul_comm (Nat.card M) (Nat.card N)] at right
  have left := idpExCrossLagrange H K N M nh mk
  have pos : 0 < Nat.card N * Nat.card M := by
    by_contra! h
    have zero : Nat.card N * Nat.card M = 0 := by omega
    rw [zero,mul_zero] at small
    omega
  constructor
  · exact Nat.eq_of_mul_eq_mul_left pos (left.trans right.symm)
  · rw [← left,mul_comm 4] at small
    exact Nat.lt_of_mul_lt_mul_left small

noncomputable def internalDirectProductEx08SmallSwap (H K N M : Subgroup G) [Finite H] [Finite K]
    [(N.subgroupOf H).Normal] [(M.subgroupOf K).Normal]
    [(M.subgroupOf H).Normal] [(N.subgroupOf K).Normal]
    (nh : N ≤ H) (nk : N ≤ K) (mh : M ≤ H) (mk : M ≤ K)
    (small : Nat.card H * Nat.card K < 4 * (Nat.card N * Nat.card M)) :
    (H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K) ≃*
      (H ⧸ M.subgroupOf H) × (K ⧸ N.subgroupOf K) := by
  have info := internalDirectProductEx08SmallOrders H K N M nh nk mh mk small
  let : IsCyclic ((H ⧸ N.subgroupOf H) × (K ⧸ M.subgroupOf K)) :=
    idpExIsCyclicOfSmallCard _ info.2
  let : IsCyclic ((H ⧸ M.subgroupOf H) × (K ⧸ N.subgroupOf K)) :=
    idpExIsCyclicOfSmallCard _ (info.1 ▸ info.2)
  exact mulEquivOfCyclicCardEq info.1

abbrev internalDirectProductSwapC4 := Multiplicative (ZMod 4)
abbrev internalDirectProductSwapC2 := Multiplicative (ZMod 2)

def internalDirectProductSwapHalf : Subgroup internalDirectProductSwapC4 :=
  Subgroup.zpowers (idpExResidue 4 2)

abbrev internalDirectProductSwapLeft :=
  (internalDirectProductSwapC4 ⧸ (⊥ : Subgroup internalDirectProductSwapC4)) ×
    (internalDirectProductSwapHalf ⧸ (⊤ : Subgroup internalDirectProductSwapHalf))

abbrev internalDirectProductSwapRight :=
  (internalDirectProductSwapC4 ⧸ internalDirectProductSwapHalf) ×
    (internalDirectProductSwapHalf ⧸ (⊥ : Subgroup internalDirectProductSwapHalf))

theorem internalDirectProductSwapWitnessHypotheses :
    (⊥ : Subgroup internalDirectProductSwapC4) ≤ internalDirectProductSwapHalf ∧
      internalDirectProductSwapHalf.Normal ∧
      internalDirectProductSwapHalf.subgroupOf internalDirectProductSwapHalf = ⊤ ∧
      (⊥ : Subgroup internalDirectProductSwapC4).subgroupOf internalDirectProductSwapHalf = ⊥ :=
  ⟨bot_le,inferInstance,Subgroup.subgroupOf_self _,Subgroup.bot_subgroupOf _⟩

def internalDirectProductSwapWitnessLeftIso : internalDirectProductSwapLeft ≃*
    internalDirectProductSwapC4 := by
  let : Subsingleton (internalDirectProductSwapHalf ⧸ (⊤ : Subgroup internalDirectProductSwapHalf)) :=
    QuotientGroup.subsingleton_quotient_top
  let : Unique (internalDirectProductSwapHalf ⧸ (⊤ : Subgroup internalDirectProductSwapHalf)) :=
    { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
  exact MulEquiv.prodUnique.trans QuotientGroup.quotientBot

private theorem idpExSwapHalfOrder : Nat.card internalDirectProductSwapHalf = 2 := by
  rw [internalDirectProductSwapHalf,Nat.card_zpowers]
  have h := idpExOrderOfResidue 4 2
  exact h.trans (by decide)

private theorem idpExSwapQuotientOrder :
    Nat.card (internalDirectProductSwapC4 ⧸ internalDirectProductSwapHalf) = 2 := by
  have h := internalDirectProductSwapHalf.card_mul_index
  rw [idpExSwapHalfOrder] at h
  change 2 * Nat.card (internalDirectProductSwapC4 ⧸ internalDirectProductSwapHalf) =
    Nat.card internalDirectProductSwapC4 at h
  have four : Nat.card internalDirectProductSwapC4 = 4 := Nat.card_zmod 4
  omega

private noncomputable def idpExSwapOrderTwoIso (A : Type*) [Group A] (c : Nat.card A = 2) :
    A ≃* internalDirectProductSwapC2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : IsCyclic A := isCyclic_of_prime_card c
  have h : Nat.card internalDirectProductSwapC2 = 2 := Nat.card_zmod 2
  let : IsCyclic internalDirectProductSwapC2 := isCyclic_of_prime_card h
  exact mulEquivOfCyclicCardEq (c.trans h.symm)

noncomputable def internalDirectProductSwapWitnessRightIso : internalDirectProductSwapRight ≃*
    internalDirectProductSwapC2 × internalDirectProductSwapC2 :=
  (idpExSwapOrderTwoIso _ idpExSwapQuotientOrder).prodCongr
    (QuotientGroup.quotientBot.trans (idpExSwapOrderTwoIso _ idpExSwapHalfOrder))

theorem internalDirectProductSwapWitnessNotIso :
    ¬ Nonempty (internalDirectProductSwapLeft ≃* internalDirectProductSwapRight) := by
  rintro ⟨e⟩
  let iso := internalDirectProductSwapWitnessLeftIso.symm.trans
    (e.trans internalDirectProductSwapWitnessRightIso)
  let c : internalDirectProductSwapC4 := idpExResidue 4 1
  have hC2 (x : internalDirectProductSwapC2) : x ^ 2 = 1 := by
    have h : Nat.card internalDirectProductSwapC2 = 2 := Nat.card_zmod 2
    have hx := pow_card_eq_one' (x := x)
    rwa [h] at hx
  have squares (x : internalDirectProductSwapC2 × internalDirectProductSwapC2) : x ^ 2 = 1 := by
    exact Prod.ext (hC2 x.1) (hC2 x.2)
  have hc : c^2 = 1 := iso.injective (by rw [map_pow,map_one,squares])
  have c4 : c^2 ≠ 1 := by decide
  exact c4 hc

end SwappedQuotientFactors

end

section

section ExternalProductQuotientViaInternalFactors

open scoped Pointwise
open Arche.Lessons.Products.DirectProduct

noncomputable def internalDirectProductEx09ByApplyingInternalFactorQuotient
    {G H : Type*} [Group G] [Group H] (A : Subgroup G) [A.Normal] (B : Subgroup H) [B.Normal] :
    (G × H) ⧸ A.prod B ≃* (G ⧸ A) × (H ⧸ B) := by
  let L := firstFactor G H
  let R := secondFactor G H
  let eL : G ≃* L := firstFactorIso
  let eR : H ≃* R := secondFactorIso
  let AL : Subgroup L := A.map eL
  let BR : Subgroup R := B.map eR
  let : AL.Normal := (show A.Normal from inferInstance).map _ eL.surjective
  let : BR.Normal := (show B.Normal from inferInstance).map _ eR.surjective
  have meet : L ⊓ R = ⊥ := factorsMeetOnlyInIdentity
  have full : (L : Set (G × H)) * (R : Set (G × H)) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨g,h⟩
    exact ⟨(g,1),⟨Subgroup.mem_top _,Subgroup.one_mem _⟩,
      (1,h),⟨Subgroup.one_mem _,Subgroup.mem_top _⟩,(factorsCommuteAndMultiply g h).1⟩
  have eLval (g : G) : (eL g : G × H) = (g,1) := rfl
  have eRval (h : H) : (eR h : G × H) = (1,h) := rfl
  have product : (AL.map L.subtype : Set (G × H)) * (BR.map R.subtype : Set (G × H)) =
      (A.prod B : Set (G × H)) := by
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩,_,⟨_,⟨h,hh,rfl⟩,rfl⟩,rfl⟩
      change ((eL g : G × H) * (eR h : G × H)) ∈ A.prod B
      rw [eLval,eRval]
      change g*1∈A ∧ 1*h∈B
      exact ⟨(mul_one g).symm ▸ hg,(one_mul h).symm ▸ hh⟩
    · rintro ⟨hg,hh⟩
      refine ⟨(eL x.1 : G × H),⟨eL x.1,⟨x.1,hg,rfl⟩,rfl⟩,
        (eR x.2 : G × H),⟨eR x.2,⟨x.2,hh,rfl⟩,rfl⟩,?_⟩
      rw [eLval,eRval]
      exact (factorsCommuteAndMultiply x.1 x.2).1
  have kernel : (quotientCoordinatesOfProduct L R meet full AL BR).ker = A.prod B :=
    SetLike.coe_injective ((quotientCoordinatesOfProductKernel L R meet full AL BR).trans product)
  exact (QuotientGroup.quotientMulEquivOfEq kernel.symm).trans
    ((quotientProductByCoordinateSurjection L R meet full AL BR).trans
      (((QuotientGroup.congr A AL eL rfl).symm).prodCongr ((QuotientGroup.congr B BR eR rfl).symm)))

end ExternalProductQuotientViaInternalFactors

end

section

theorem internalDirectProductEx06LineFCounterexample :
    (∀ i j : Fin 3, i ≠ j → internalKleinThreeLines i ⊓ internalKleinThreeLines j = ⊥) ∧
      ¬ IndependentFactors internalKleinThreeLines := by
  have witness := internalKleinPairwiseMeetFailsIndependence
  refine ⟨witness.2.1,fun independent => ?_⟩
  have leJoin : internalKleinThreeLines 2 ≤ othersJoin internalKleinThreeLines 2 :=
    witness.2.2.2.1.trans
      (sup_le (factorLeOthersJoin internalKleinThreeLines (by decide : (0 : Fin 3) ≠ 2))
        (factorLeOthersJoin internalKleinThreeLines (by decide : (1 : Fin 3) ≠ 2)))
  have triv := independent 2
  rw [inf_eq_left.mpr leJoin] at triv
  have c := (witness.1 2).2
  rw [triv,Subgroup.card_bot] at c
  omega

end

section

section SmallOrders
open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem idpSetProductEqJoin (H K : Subgroup G) [K.Normal] :
    ((H : Set G) * (K : Set G) : Set G) = ↑(H ⊔ K : Subgroup G) := by
  ext x
  exact mem_sup_of_normal_right.symm

private noncomputable def idpDisjointJoinEquiv (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) : H × K ≃* (H ⊔ K : Subgroup G) := by
  let f := (multiplyFactorsHom H K (normalFactorsCommuteByCommutator H K meet)).codRestrict
    (H ⊔ K) (fun pair => mul_mem_sup pair.1.property pair.2.property)
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact (uniqueRepresentationIffTrivialMeet H K).mpr meet (congrArg Subtype.val eq)
  · intro x
    obtain ⟨h,hh,k,hk,e⟩ := mem_sup_of_normal_right.mp x.property
    exact ⟨(⟨h,hh⟩,⟨k,hk⟩),Subtype.ext e⟩

private theorem idpDisjointJoinCard (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) : Nat.card (H ⊔ K : Subgroup G) = Nat.card H * Nat.card K :=
  (Nat.card_congr (idpDisjointJoinEquiv H K meet).symm.toEquiv).trans (Nat.card_prod _ _)

private theorem idpFullFromCard [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (sizes : Nat.card H * Nat.card K = Nat.card G) :
    (H : Set G) * (K : Set G) = Set.univ := by
  have eq : H ⊔ K = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [idpDisjointJoinCard H K meet,sizes,Subgroup.card_top])
  rw [idpSetProductEqJoin,eq]
  rfl

private theorem idpDisjointByPrime [Finite G] (H K : Subgroup G) {p : ℕ}
    (prime : p.Prime) (hH : Nat.card H = p) (hK : Nat.card K = p) (distinct : H ≠ K) :
    H ⊓ K = ⊥ := by
  have div : Nat.card (H ⊓ K : Subgroup G) ∣ p := hH ▸ card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime prime).mp div with one|whole
  · exact Subgroup.card_eq_one.mp one
  · have l : H ⊓ K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hH,whole])
    have r : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hK,whole])
    exact (distinct (l.symm.trans r)).elim

private noncomputable def idpPrimeSubgroupIso (H : Subgroup G) {p : ℕ}
    (prime : p.Prime) (hc : Nat.card H = p) : H ≃* Multiplicative (ZMod p) := by
  let : Fact p.Prime := ⟨prime⟩
  have cyclic : IsCyclic H := isCyclic_of_prime_card hc
  subst p
  exact (zmodCyclicMulEquiv cyclic).symm

/-- The prime-order subgroups are complementary by their sizes and trivial intersection. -/
theorem exercise11DistinctPrimeSubgroups [Finite G] [IsMulCommutative G] (p : ℕ)
    (prime : p.Prime) (cardG : Nat.card G = p^2) (H K : Subgroup G)
    (hH : Nat.card H = p) (hK : Nat.card K = p) (distinct : H ≠ K) :
    H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ ∧
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have meet := idpDisjointByPrime H K prime hH hK distinct
  have full := idpFullFromCard H K meet (by rw [hH,hK,cardG,pow_two])
  exact ⟨meet,full,⟨(internalIsoByMultiplication H K meet full).symm.trans
    ((idpPrimeSubgroupIso H prime hH).prodCongr (idpPrimeSubgroupIso K prime hK))⟩⟩

private theorem idpMemOrderTwoZpowers {a x : G} (oa : orderOf a = 2) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨k,hk⟩
    change a^k = x at hk
    have e := zpow_mod_orderOf a k
    rw [oa] at e
    change a ^ (k % (2 : ℤ)) = a^k at e
    have low : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg _ (by decide)
    have high : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos _ (by decide)
    have cases : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
    rcases cases with h|h
    · left
      rw [h,zpow_zero] at e
      exact hk.symm.trans e.symm
    · right
      rw [h,zpow_one] at e
      exact hk.symm.trans e.symm
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact mem_zpowers _

private theorem idpGeneratedByFullOrder [Finite G] {a : G} (oa : orderOf a = Nat.card G) :
    ∀ x : G, x ∈ zpowers a := by
  have top : zpowers a = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
    (by rw [Nat.card_zpowers,Subgroup.card_top,oa])
  intro x
  rw [top]
  exact mem_top _

theorem exercise11GroupsOfOrderFour [Finite G] (cardG : Nat.card G = 4) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  by_cases has : ∃ a : G, orderOf a = 4
  · obtain ⟨a,oa⟩ := has
    exact Or.inl ⟨(zmodMulEquivOfGenerator (idpGeneratedByFullOrder (oa.trans cardG.symm)) cardG).symm⟩
  have small (a : G) : orderOf a = 1 ∨ orderOf a = 2 := by
    have hd := cardG ▸ orderOf_dvd_natCard a
    have allDvd : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide
    have upper : orderOf a < 5 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
    rcases allDvd ⟨orderOf a,upper⟩ hd with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (has ⟨a,h⟩).elim
  have square (a : G) : a^2 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rcases small a with e|e
    · rw [e]; decide
    · rw [e]
  have inv (a : G) : a⁻¹ = a := by
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using square a)
  let : IsMulCommutative G := ⟨⟨fun a b => by
    calc
      a*b = (a*b)⁻¹ := (inv _).symm
      _ = b*a := by rw [mul_inv_rev,inv b,inv a]⟩⟩
  let e : G ≃ Fin 4 := (Finite.equivFin G).trans (finCongr cardG)
  have existsAB : ∃ a b : Fin 4, a ≠ e 1 ∧ b ≠ e 1 ∧ a ≠ b :=
    (by decide : ∀ x : Fin 4, ∃ a b : Fin 4, a ≠ x ∧ b ≠ x ∧ a ≠ b) (e 1)
  obtain ⟨i,j,hi,hj,hij⟩ := existsAB
  let a := e.symm i
  let b := e.symm j
  have ha : a ≠ 1 := by intro h; exact hi (by simpa [a] using congrArg e h)
  have hb : b ≠ 1 := by intro h; exact hj (by simpa [b] using congrArg e h)
  have hab : a ≠ b := fun h => hij (e.symm.injective h)
  have oa : orderOf a = 2 := (small a).resolve_left (fun h => ha (orderOf_eq_one_iff.mp h))
  have ob : orderOf b = 2 := (small b).resolve_left (fun h => hb (orderOf_eq_one_iff.mp h))
  have distinct : zpowers a ≠ zpowers b := by
    intro eq
    have ma : a ∈ zpowers b := eq ▸ mem_zpowers a
    exact ((idpMemOrderTwoZpowers ob).mp ma).elim ha hab
  exact Or.inr (exercise11DistinctPrimeSubgroups 2 Nat.prime_two (cardG.trans rfl)
    _ _ ((Nat.card_zpowers a).trans oa) ((Nat.card_zpowers b).trans ob) distinct).2.2

private theorem idp12PrimeOrdersCoprime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) : p.Coprime q := by
  simpa only [pow_one] using Nat.coprime_pow_primes 1 1 hp hq ne

theorem exercise12NormalPrimeOrders [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (cardG : Nat.card G = p*q) (P Q : Subgroup G)
    [P.Normal] [Q.Normal] (cardP : Nat.card P = p) (cardQ : Nat.card Q = q) :
    (P : Set G) * (Q : Set G) = Set.univ ∧ IsCyclic G := by
  have cp := idp12PrimeOrdersCoprime hp hq ne
  have meet := disjoint_iff.mp (disjoint_of_coprime_natCard (cardP ▸ cardQ ▸ cp :
    (Nat.card P).Coprime (Nat.card Q)))
  have full := idpFullFromCard P Q meet (by rw [cardP,cardQ,cardG])
  let ip := idpPrimeSubgroupIso P hp cardP
  let iq := idpPrimeSubgroupIso Q hq cardQ
  let x := ip.symm (Multiplicative.ofAdd 1)
  let y := iq.symm (Multiplicative.ofAdd 1)
  have ox : orderOf (x : G) = p := by
    rw [show orderOf (x : G) = orderOf x from orderOf_injective P.subtype Subtype.coe_injective x]
    exact (orderOf_injective ip.symm.toMonoidHom ip.symm.injective _).trans (ZMod.addOrderOf_one p)
  have oy : orderOf (y : G) = q := by
    rw [show orderOf (y : G) = orderOf y from orderOf_injective Q.subtype Subtype.coe_injective y]
    exact (orderOf_injective iq.symm.toMonoidHom iq.symm.injective _).trans (ZMod.addOrderOf_one q)
  have comm := normalFactorsCommuteByCommutator P Q meet _ x.property _ y.property
  have generator : orderOf ((x : G)*(y : G)) = Nat.card G := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime comm (ox ▸ oy ▸ cp : (orderOf (x : G)).Coprime (orderOf (y : G))),
      ox,oy,cardG]
  exact ⟨full,isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,eq_top_iff.mpr (fun x _ => idpGeneratedByFullOrder generator x)⟩⟩

private theorem idp12SylowOfPrimeOrder [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (gcard : Nat.card G = p*q) (modNe : q % p ≠ 1) :
    ∃ P : Subgroup G, Nat.card P = p ∧ P.Normal := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have size : Nat.card P = p := by
    rw [P.card_eq_multiplicity,gcard,Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization_self,hq.factorization,ne]
  have idx : P.index = q := by
    have e := P.toSubgroup.card_mul_index
    change Nat.card P * P.index = Nat.card G at e
    rw [size,gcard] at e
    exact Nat.eq_of_mul_eq_mul_left hp.pos e
  have d := P.card_dvd_index
  rw [idx] at d
  have co := card_sylow_modEq_one p G
  have unique := ((Nat.dvd_prime hq).mp d).resolve_right (fun e => modNe (by
    change Nat.card (Sylow p G) % p = 1 % p at co
    rw [e,Nat.mod_eq_of_lt hp.one_lt] at co
    exact co))
  let : Subsingleton (Sylow p G) := (Finite.card_le_one_iff_subsingleton.mp (by omega))
  exact ⟨P,size,P.normal_of_subsingleton⟩

theorem exercise12Automatic [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (gcard : Nat.card G = p*q) (modNe : q % p ≠ 1) : IsCyclic G := by
  obtain ⟨P,hP,nP⟩ := idp12SylowOfPrimeOrder hp hq lt.ne gcard modNe
  obtain ⟨Q,hQ,nQ⟩ := idp12SylowOfPrimeOrder hq hp lt.ne.symm (gcard.trans (Nat.mul_comm _ _))
    (by rw [Nat.mod_eq_of_lt lt]; exact hp.ne_one)
  exact (exercise12NormalPrimeOrders hp hq lt.ne gcard P Q hP hQ).2

theorem exercise12Orders15_35_77 [Finite G] (h : Nat.card G = 15 ∨ Nat.card G = 35 ∨ Nat.card G = 77) :
    IsCyclic G := by
  rcases h with h|h|h
  · exact exercise12Automatic (p := 3) (q := 5) (by decide) (by decide) (by decide) h (by decide)
  · exact exercise12Automatic (p := 5) (q := 7) (by decide) (by decide) (by decide) h (by decide)
  · exact exercise12Automatic (p := 7) (q := 11) (by decide) (by decide) (by decide) h (by decide)

end SmallOrders

end

section

section CentreAndIntermediate
open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Comparison with an element of each factor cancels the opposite coordinate. -/
theorem exercise13CentreFactors (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) :
    let A := (center H).map H.subtype
    let B := (center K).map K.subtype
    A ≤ center G ∧ B ≤ center G ∧ A ⊓ B = ⊥ ∧
      (A : Set G) * (B : Set G) = (center G : Set G) ∧
      Nonempty (center H × center K ≃* center G) := by
  intro A B
  have comm := normalFactorsCommuteByCommutator H K meet
  have factors (g : G) : ∃ h ∈ H, ∃ k ∈ K, h*k = g := by
    have mem : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ g
    exact mem
  have inH : A ≤ H := fun _ ⟨h,_,e⟩ => e ▸ h.property
  have inK : B ≤ K := fun _ ⟨k,_,e⟩ => e ▸ k.property
  have za : A ≤ center G := by
    rintro _ ⟨h,zh,rfl⟩
    apply mem_center_iff.mpr
    intro g
    obtain ⟨x,hx,y,hy,rfl⟩ := factors g
    have left := congrArg Subtype.val ((mem_center_iff.mp zh) ⟨x,hx⟩)
    change x * (h : G) = h*x at left
    calc
      (x*y)*(h : G) = x*((h : G)*y) := by rw [mul_assoc,← (comm _ h.property _ hy).eq]
      _ = h*(x*y) := by rw [← mul_assoc,left,mul_assoc]
  have zb : B ≤ center G := by
    rintro _ ⟨k,zk,rfl⟩
    apply mem_center_iff.mpr
    intro g
    obtain ⟨x,hx,y,hy,rfl⟩ := factors g
    have right := congrArg Subtype.val ((mem_center_iff.mp zk) ⟨y,hy⟩)
    change y * (k : G) = k*y at right
    calc
      (x*y)*(k : G) = x*((k : G)*y) := by rw [mul_assoc,right]
      _ = k*(x*y) := by rw [← mul_assoc,(comm _ hx _ k.property).eq,mul_assoc]
  have shared : A ⊓ B = ⊥ := eq_bot_iff.mpr ((inf_le_inf inH inK).trans (le_of_eq meet))
  have p : (A : Set G) * (B : Set G) = (center G : Set G) := by
    ext z
    constructor
    · rintro ⟨h,hh,k,hk,rfl⟩
      exact (center G).mul_mem (za hh) (zb hk)
    · intro zc
      obtain ⟨h,hh,k,hk,rfl⟩ := factors z
      have zh : (⟨h,hh⟩ : H) ∈ center H := by
        apply mem_center_iff.mpr
        intro x
        apply Subtype.ext
        change (x : G)*h = h*x
        apply mul_right_cancel (b := k)
        calc
          (x*h)*k = x*(h*k) := mul_assoc _ _ _
          _ = (h*k)*x := mem_center_iff.mp zc x
          _ = (h*x)*k := by rw [mul_assoc,← (comm _ x.property _ hk).eq,mul_assoc]
      have zk : (⟨k,hk⟩ : K) ∈ center K := by
        apply mem_center_iff.mpr
        intro y
        apply Subtype.ext
        change (y : G)*k = k*y
        apply mul_left_cancel (a := h)
        calc
          h*(y*k) = y*(h*k) := by rw [← mul_assoc,(comm _ hh _ y.property).eq,mul_assoc]
          _ = (h*k)*y := mem_center_iff.mp zc y
          _ = h*(k*y) := mul_assoc _ _ _
      exact ⟨h,⟨⟨h,hh⟩,zh,rfl⟩,k,⟨⟨k,hk⟩,zk,rfl⟩,rfl⟩
  let Z := center G
  let A' := A.subgroupOf Z
  let B' := B.subgroupOf Z
  have d : A' ⊓ B' = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    apply mem_bot.mpr
    apply Subtype.ext
    have e : (x : G) ∈ A ⊓ B := h
    rw [shared] at e
    exact mem_bot.mp e
  have f : (A' : Set Z) * (B' : Set Z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : (x : G) ∈ (A : Set G) * (B : Set G) := p.symm ▸ x.property
    obtain ⟨a,ma,b,mb,e⟩ := hx
    exact ⟨⟨a,za ma⟩,ma,⟨b,zb mb⟩,mb,Subtype.ext e⟩
  let eA := (center H).equivMapOfInjective H.subtype Subtype.coe_injective
  let eB := (center K).equivMapOfInjective K.subtype Subtype.coe_injective
  let rA := Subgroup.subgroupOfEquivOfLe za
  let rB := Subgroup.subgroupOfEquivOfLe zb
  exact ⟨za,zb,shared,p,⟨((eA.trans rA.symm).prodCongr (eB.trans rB.symm)).trans
    (internalIsoByMultiplication A' B' d f)⟩⟩

theorem exercise13IntermediateFactors (H K L : Subgroup G) [H.Normal] [kn : K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ) (incl : H ≤ L) :
    let A := H.subgroupOf L
    let B := (L ⊓ K).subgroupOf L
    A.Normal ∧ B.Normal ∧ A ⊓ B = ⊥ ∧ (A : Set L) * (B : Set L) = Set.univ := by
  intro A B
  have normalA : A.Normal := inferInstanceAs (H.subgroupOf L).Normal
  have normalB : B.Normal := by
    constructor
    rintro x hx y
    change (y : G) * x * (y : G)⁻¹ ∈ L ⊓ K
    have hm : (x : G) ∈ L ⊓ K := hx
    exact ⟨(y*x*y⁻¹).property,kn.conj_mem _ hm.2 y⟩
  refine ⟨normalA,normalB,?_,?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    apply Subtype.ext
    have e : (x : G) ∈ H ⊓ K := ⟨hx.1,hx.2.2⟩
    rw [meet] at e
    exact mem_bot.mp e
  · apply Set.eq_univ_of_forall
    intro x
    have hx : (x : G) ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
    obtain ⟨h,hh,k,hk,e⟩ := hx
    have kL : k ∈ L := by
      have eq : k = h⁻¹ * (x : G) := by rw [← e]; group
      exact eq ▸ L.mul_mem (L.inv_mem (incl hh)) x.property
    exact ⟨⟨h,incl hh⟩,hh,⟨k,kL⟩,⟨kL,hk⟩,Subtype.ext e⟩

end CentreAndIntermediate

section BezoutFactors
open AddSubgroup
open scoped Pointwise
variable {A : Type*} [AddCommGroup A]

def exercise14Torsion (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {a | n • a = 0}
  zero_mem' := nsmul_zero n
  add_mem' := by intro a b ha hb; show n • (a+b)=0; rw [nsmul_add,ha,hb,add_zero]
  neg_mem' := by intro a ha; show n • (-a)=0; rw [smul_neg,ha,neg_zero]

theorem exercise14BezoutFactors (m n : ℕ) (cp : m.Coprime n) (kills : ∀ a : A, (m*n) • a = 0) :
    let H := exercise14Torsion A m
    let K := exercise14Torsion A n
    H ⊓ K = ⊥ ∧ (H : Set A) + (K : Set A) = Set.univ := by
  let u := Int.gcdA m n
  let v := Int.gcdB m n
  have gcd : Int.gcd (m : ℤ) n = 1 := cp
  have bezout : (m : ℤ)*u + (n : ℤ)*v = 1 := by
    simpa only [gcd,Int.natCast_one] using (Int.gcd_eq_gcd_ab (m : ℤ) n).symm
  have decomposition (a : A) : ((m : ℤ)*u) • a + ((n : ℤ)*v) • a = a := by
    rw [← add_zsmul,bezout,one_zsmul]
  intro H K
  constructor
  · apply eq_bot_iff.mpr
    intro a ha
    obtain ⟨hm,hn⟩ : m • a = 0 ∧ n • a = 0 := ha
    apply mem_bot.mpr
    have e := decomposition a
    rw [mul_comm (m : ℤ) u,mul_comm (n : ℤ) v,mul_zsmul,mul_zsmul,natCast_zsmul,natCast_zsmul,
      hm,hn,zsmul_zero,zsmul_zero,zero_add] at e
    exact e.symm
  · apply Set.eq_univ_of_forall
    intro a
    have h : ((n : ℤ)*v) • a ∈ H := by
      change m • (((n : ℤ)*v) • a) = 0
      rw [← natCast_zsmul,← mul_zsmul]
      have e : (m : ℤ)*((n : ℤ)*v) = v * ((m*n : ℕ) : ℤ) := by push_cast; ring
      rw [e,mul_zsmul,natCast_zsmul,kills,zsmul_zero]
    have k : ((m : ℤ)*u) • a ∈ K := by
      change n • (((m : ℤ)*u) • a) = 0
      rw [← natCast_zsmul,← mul_zsmul]
      have e : (n : ℤ)*((m : ℤ)*u) = u * ((m*n : ℕ) : ℤ) := by push_cast; ring
      rw [e,mul_zsmul,natCast_zsmul,kills,zsmul_zero]
    exact ⟨_,h,_,k,(add_comm _ _).trans (decomposition a)⟩

private theorem idp14TorsionComputation (n : ℕ) (a : ZMod 12)
    (test : ∀ x : ZMod 12, n • x = 0 ↔ ∃ k : ZMod 12, k*a = x)
    (kill : n • a = 0) : exercise14Torsion (ZMod 12) n = zmultiples a := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := (test x).mp hx
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective k
    exact ⟨j,by change j • a = x; rw [zsmul_eq_mul]; exact hk⟩
  · rintro ⟨j,rfl⟩
    change n • (j • a) = 0
    rw [← natCast_zsmul,← mul_zsmul,mul_comm,mul_zsmul,natCast_zsmul,kill,zsmul_zero]

theorem exercise14CyclicTwelve :
    exercise14Torsion (ZMod 12) 3 = zmultiples (4 : ZMod 12) ∧
    exercise14Torsion (ZMod 12) 4 = zmultiples (3 : ZMod 12) :=
  ⟨idp14TorsionComputation 3 4 (by decide) (by decide),
   idp14TorsionComputation 4 3 (by decide) (by decide)⟩

end BezoutFactors

end

section

section PrimeSquareCount
open Subgroup
open scoped BigOperators

private theorem idpCountExceptOne (X : Type*) [One X] [Finite X] :
    Nat.card {x : X // x ≠ 1} = Nat.card X - 1 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : X => x = 1),Fintype.card_subtype_eq]

theorem exercise11PrimeSquareCount {G : Type*} [Group G] [Finite G] (p : ℕ)
    (prime : p.Prime) (gcard : Nat.card G = p^2) (nc : ¬ IsCyclic G) :
    IsMulCommutative G ∧ (∀ x : G, x ≠ 1 → orderOf x = p) ∧
      Nat.card {L : Subgroup G // Nat.card L = p} = p+1 := by
  let : Fact p.Prime := ⟨prime⟩
  have orders (x : G) (ne : x ≠ 1) : orderOf x = p := by
    obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow prime).mp (gcard ▸ orderOf_dvd_natCard x)
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact (ne (orderOf_eq_one_iff.mp h)).elim
    · simpa only [pow_one] using h
    · exact (nc (isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨x,eq_top_iff.mpr (fun z _ => idpGeneratedByFullOrder (h.trans gcard.symm) z)⟩)).elim
  refine ⟨IsPGroup.isMulCommutative_of_card_eq_prime_sq gcard,orders,?_⟩
  classical
  let Ls := {L : Subgroup G // Nat.card L = p}
  let pairs := Σ L : Ls, {x : ↥L.val // x ≠ 1}
  let f : pairs → {x : G // x ≠ 1} := fun a => ⟨a.2.val.val,fun e => a.2.property (Subtype.ext e)⟩
  have eqLine (L : Ls) {x : G} (hx : x ∈ L.val) (ne : x ≠ 1) : zpowers x = L.val :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [Nat.card_zpowers,L.property,orders x ne])
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨L,⟨⟨x,hx⟩,nx⟩⟩ ⟨K,⟨⟨y,hy⟩,ny⟩⟩ h
      have xy : x=y := congrArg Subtype.val h
      subst y
      have ne : x ≠ 1 := fun e => nx (Subtype.ext e)
      have lk : L=K := Subtype.ext ((eqLine L hx ne).symm.trans (eqLine K hy ne))
      subst K
      rfl
    · rintro ⟨x,hx⟩
      let L : Ls := ⟨zpowers x,(Nat.card_zpowers _).trans (orders x hx)⟩
      exact ⟨⟨L,⟨⟨x,mem_zpowers x⟩,fun e => hx (congrArg Subtype.val e)⟩⟩,rfl⟩
  have total := Nat.card_congr (Equiv.ofBijective f bij)
  let : Fintype Ls := Fintype.ofFinite Ls
  change Nat.card (Σ L : Ls, {x : ↥L.val // x ≠ 1}) = Nat.card {x : G // x ≠ 1} at total
  rw [Nat.card_sigma,idpCountExceptOne,gcard] at total
  have line (L : Ls) : Nat.card {x : ↥L.val // x≠1} = p-1 := by rw [idpCountExceptOne,L.property]
  simp_rw [line,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at total
  have ppos := prime.one_lt
  have ident : p^2 - 1 = (p+1)*(p-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p from ppos.le)
    rw [hk,Nat.add_sub_cancel_left]
    rw [show (1+k)^2 = (1+k+1)*k+1 by ring,Nat.add_sub_cancel]
  rw [ident] at total
  exact Nat.eq_of_mul_eq_mul_right (by omega) total

end PrimeSquareCount

end

section

section IteratedInternalProduct
open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem idp15NormalFromFactor (H K A : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)
    (incl : A ≤ H) (norm : (A.subgroupOf H).Normal) : A.Normal := by
  constructor
  intro a ha g
  have mg : g ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
  obtain ⟨h,hh,k,hk,rfl⟩ := mg
  have c := normalFactorsCommuteByCommutator H K meet _ (incl ha) _ hk
  have e : (h*k)*a*(h*k)⁻¹ = h*a*h⁻¹ := by
    calc
      _ = h*(k*a)*k⁻¹*h⁻¹ := by group
      _ = h*(a*k)*k⁻¹*h⁻¹ := by rw [← c.eq]
      _ = h*a*h⁻¹ := by group
  rw [e]
  exact norm.conj_mem ⟨a,incl ha⟩ ha ⟨h,hh⟩

theorem exercise15DirectFactorOfFactor (H K A B : Subgroup G) [H.Normal] [K.Normal]
    (outerMeet : H ⊓ K = ⊥) (outerFull : (H : Set G) * (K : Set G) = Set.univ)
    (ha : A ≤ H) (hb : B ≤ H)
    (na : (A.subgroupOf H).Normal) (nb : (B.subgroupOf H).Normal)
    (innerMeet : A ⊓ B = ⊥) (innerFull : (A : Set G) * (B : Set G) = (H : Set G)) :
    A.Normal ∧ (B ⊔ K : Subgroup G).Normal ∧ A ⊓ (B ⊔ K) = ⊥ ∧
      (A : Set G) * (↑(B ⊔ K) : Set G) = Set.univ := by
  have nA := idp15NormalFromFactor H K A outerMeet outerFull ha na
  let nB : B.Normal := idp15NormalFromFactor H K B outerMeet outerFull hb nb
  refine ⟨nA,inferInstance,?_,?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨b,mb,k,mk,e⟩ := mem_sup_of_normal_right.mp hx.2
    have eq : b⁻¹*x=k := by rw [← e]; group
    have hK : k ∈ H ⊓ K := ⟨eq ▸ H.mul_mem (H.inv_mem (hb mb)) (ha hx.1),mk⟩
    rw [outerMeet] at hK
    have one := mem_bot.mp hK
    rw [one,mul_one] at e
    have hX : x ∈ A ⊓ B := ⟨hx.1,e ▸ mb⟩
    rwa [innerMeet] at hX
  · rw [← idpSetProductEqJoin,← mul_assoc,innerFull,outerFull]

end IteratedInternalProduct

section DihedralFourNonTransitivity
open Subgroup DihedralGroup
open scoped Pointwise
private abbrev IdpExercise15D4 := DihedralGroup 4
private def idp15CarrierV : Finset IdpExercise15D4 := {1,r 2,sr 0,sr 2}
private def idp15CarrierT : Finset IdpExercise15D4 := {1,sr 0}

private def idp15Explicit (s : Finset IdpExercise15D4) (one : 1 ∈ s)
    (mul : ∀ a b : IdpExercise15D4, a ∈ s → b ∈ s → a*b ∈ s)
    (inv : ∀ a : IdpExercise15D4, a ∈ s → a⁻¹ ∈ s) : Subgroup IdpExercise15D4 where
  carrier := s
  one_mem' := one
  mul_mem' := mul _ _
  inv_mem' := inv _

private def idp15V := idp15Explicit idp15CarrierV (by decide) (by decide) (by decide)
private def idp15T := idp15Explicit idp15CarrierT (by decide) (by decide) (by decide)

theorem exercise15DihedralNormalityNotTransitive :
    (idp15T.subgroupOf idp15V).Normal ∧ idp15V.Normal ∧ ¬ idp15T.Normal ∧
      (r 1 : IdpExercise15D4)*sr 0*(r 1)⁻¹ = sr 2 ∧
      ¬ ∃ U : Subgroup IdpExercise15D4, U.Normal ∧ idp15V ⊓ U = ⊥ ∧
        (idp15V : Set IdpExercise15D4) * (U : Set IdpExercise15D4) = Set.univ := by
  have vc : Nat.card idp15V = 4 := by
    change Nat.card ↥(idp15CarrierV : Set IdpExercise15D4) = 4
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    decide
  have dc : Nat.card IdpExercise15D4 = 8 := DihedralGroup.nat_card.trans (by decide)
  have vi : idp15V.index = 2 := by
    have e := idp15V.card_mul_index
    rw [vc,dc] at e
    omega
  let normalV := normal_of_index_eq_two vi
  have conj : (r 1 : IdpExercise15D4)*sr 0*(r 1)⁻¹ = sr 2 := by decide
  refine ⟨?_,normalV,?_,conj,?_⟩
  · constructor
    intro x hx v
    have e := (by decide : ∀ a b : IdpExercise15D4, a ∈ idp15CarrierV → b ∈ idp15CarrierV → a*b=b*a)
      v x v.property x.property
    change (v : IdpExercise15D4)*x*(v : IdpExercise15D4)⁻¹ ∈ idp15CarrierT
    rwa [e,mul_assoc,mul_inv_cancel,mul_one]
  · intro hn
    have m : (r 1 : IdpExercise15D4)*sr 0*(r 1)⁻¹ ∈ idp15T :=
      hn.conj_mem (sr 0) (show sr 0 ∈ idp15CarrierT by decide) (r 1)
    rw [conj] at m
    exact (by decide : sr 2 ∉ idp15CarrierT) m
  · rintro ⟨U,nu,meet,full⟩
    have em := internalIsoByMultiplication idp15V U meet full
    have card := Nat.card_congr em.toEquiv
    rw [Nat.card_prod,vc,dc] at card
    have uc : Nat.card U = 2 := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : IsCyclic U := isCyclic_of_prime_card uc
    have commU := (IsCyclic.isMulCommutative (α := U)).is_comm.comm
    have slides := normalFactorsCommuteByCommutator idp15V U meet
    have inCenter : U ≤ center IdpExercise15D4 := by
      intro u hu
      apply mem_center_iff.mpr
      intro g
      have gm : g ∈ (idp15V : Set IdpExercise15D4) * (U : Set IdpExercise15D4) := full ▸ Set.mem_univ _
      obtain ⟨v,hv,w,hw,rfl⟩ := gm
      have uw := congrArg Subtype.val (commU ⟨w,hw⟩ ⟨u,hu⟩)
      change w*u=u*w at uw
      rw [mul_assoc,uw,← mul_assoc,(slides _ hv _ hu).eq,mul_assoc]
    have cv : center IdpExercise15D4 ≤ idp15V := by
      intro x hx
      exact (by decide : ∀ x : IdpExercise15D4, (∀ y : IdpExercise15D4, y*x=x*y) → x ∈ idp15CarrierV)
        x (mem_center_iff.mp hx)
    have bot : U = ⊥ := by
      have e : idp15V ⊓ U = U := inf_eq_right.mpr (inCenter.trans cv)
      exact e.symm.trans meet
    rw [bot,Subgroup.card_bot] at uc
    omega

end DihedralFourNonTransitivity

end

section

section CommonIntersectionQuotients
open Subgroup
open scoped Pointwise
open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {G : Type*} [Group G]

/-- First isomorphism applied to the two quotient maps and the mixed representative. -/
noncomputable def exercise16ProductQuotient (H K : Subgroup G) [H.Normal] [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) :
    G ⧸ (H ⊓ K : Subgroup G) ≃* (G ⧸ H) × (G ⧸ K) :=
  (QuotientGroup.quotientMulEquivOfEq (twoQuotientMapKernel H K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (twoQuotientMap H K)
      (twoQuotientMapOntoByMixedRepresentatives H K full))

private noncomputable def idp16FactorBySecond (H K : Subgroup G) [H.Normal] [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) :
    H ⧸ (H ⊓ K : Subgroup G).subgroupOf H ≃* G ⧸ K := by
  let f := restrictedProjection H K
  have ker : f.ker = (H ⊓ K : Subgroup G).subgroupOf H := by
    rw [restrictedProjectionKernel]
    ext x
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective K q
    have mem : a ∈ (H : Set G) * (K : Set G) := full ▸ Set.mem_univ _
    obtain ⟨h,hh,k,hk,rfl⟩ := mem
    refine ⟨⟨h,hh⟩,?_⟩
    change QuotientGroup.mk' K h = QuotientGroup.mk' K (h*k)
    have k1 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    rw [map_mul,k1,mul_one]
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

noncomputable def exercise16ProductOfFactorQuotients (H K : Subgroup G) [H.Normal] [K.Normal]
    (full : (H : Set G) * (K : Set G) = Set.univ) :
    (G ⧸ H) × (G ⧸ K) ≃*
      (H ⧸ (H ⊓ K : Subgroup G).subgroupOf H) × (K ⧸ (H ⊓ K : Subgroup G).subgroupOf K) := by
  have swapped := full
  rw [normalProductPermutesByProjection H K] at swapped
  let f := idp16FactorBySecond H K full
  let g := idp16FactorBySecond K H swapped
  have eq : (H ⊓ K : Subgroup G).subgroupOf K = (K ⊓ H : Subgroup G).subgroupOf K :=
    congrArg (fun S : Subgroup G => S.subgroupOf K) (inf_comm H K)
  exact MulEquiv.prodComm.trans (f.symm.prodCongr (g.symm.trans
    (QuotientGroup.quotientMulEquivOfEq eq.symm)))

end CommonIntersectionQuotients

section CyclicTwelveCover
open AddSubgroup
open scoped Pointwise

private abbrev Idp12 := ZMod 12
private abbrev idp16H := zmultiples (2 : Idp12)
private abbrev idp16K := zmultiples (3 : Idp12)
private abbrev idp16L := zmultiples (6 : Idp12)

private theorem idp16InZMultiples (x a : Idp12) :
    x ∈ zmultiples a ↔ ∃ k : Idp12, k*a = x := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,by change (j : Idp12)*a = j • a; rw [zsmul_eq_mul]⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective k
    exact ⟨j,by change j • a = x; rw [zsmul_eq_mul]; exact hk⟩

private theorem idp16Card (a : ℕ) : Nat.card (zmultiples (a : Idp12)) = 12 / (12).gcd a :=
  (Nat.card_zmultiples _).trans (ZMod.addOrderOf_coe a (by decide))

private theorem idp16CyclicQuotient (S : AddSubgroup Idp12) (n : ℕ) (size : Nat.card S = 12/n)
    (quot : 12 / (12/n) = n) : Nonempty ((Idp12 ⧸ S) ≃+ ZMod n) := by
  have card : Nat.card (Idp12 ⧸ S) = n := by
    change S.index = n
    have e := AddSubgroup.card_mul_index S
    have pos : 0 < Nat.card S := Nat.card_pos
    calc
      S.index = Nat.card Idp12 / Nat.card S := by rw [← e,Nat.mul_div_cancel_left _ pos]
      _ = n := by rw [Nat.card_zmod,size,quot]
  have cyclic : IsAddCyclic (Idp12 ⧸ S) := isAddCyclic_of_surjective (QuotientAddGroup.mk' S)
    (QuotientAddGroup.mk'_surjective S)
  subst n
  exact ⟨(zmodAddCyclicAddEquiv cyclic).symm⟩

theorem exercise16CyclicTwelve :
    Nat.card idp16H = 6 ∧ Nat.card idp16K = 4 ∧ Nat.card idp16L = 2 ∧
    (idp16H : Set Idp12) + (idp16K : Set Idp12) = Set.univ ∧ idp16H ⊓ idp16K = idp16L ∧
    Nonempty ((Idp12 ⧸ idp16L) ≃+ ZMod 6) ∧ Nonempty ((Idp12 ⧸ idp16H) ≃+ ZMod 2) ∧
    Nonempty ((Idp12 ⧸ idp16K) ≃+ ZMod 3) := by
  have hc : Nat.card idp16H = 6 := idp16Card 2
  have kc : Nat.card idp16K = 4 := idp16Card 3
  have lc : Nat.card idp16L = 2 := idp16Card 6
  have full : idp16H ⊔ idp16K = ⊤ := by
    rw [eq_top_iff']
    have mem : (1 : Idp12) ∈ (idp16H ⊔ idp16K : AddSubgroup Idp12) := by
      have neg : -(2 : Idp12) ∈ idp16H := idp16H.neg_mem (mem_zmultiples _)
      have three : (3 : Idp12) ∈ idp16K := mem_zmultiples _
      exact show -(2 : Idp12)+3 ∈ (idp16H ⊔ idp16K : AddSubgroup Idp12) from
        add_mem_sup neg three
    intro x
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    simpa [zsmul_eq_mul] using (idp16H ⊔ idp16K : AddSubgroup Idp12).zsmul_mem mem k
  have out : (idp16H : Set Idp12) + (idp16K : Set Idp12) = Set.univ := by
    ext x
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      have hx : x ∈ idp16H ⊔ idp16K := full.symm ▸ mem_top _
      exact mem_sup_of_normal_right.mp hx
  have shared : idp16H ⊓ idp16K = idp16L := by
    ext x
    simp only [AddSubgroup.mem_inf,idp16InZMultiples]
    exact (by decide : ∀ x : Idp12,
      ((∃ k : Idp12, k*2=x) ∧ (∃ k : Idp12, k*3=x)) ↔ ∃ k : Idp12, k*6=x) x
  exact ⟨hc,kc,lc,out,shared,idp16CyclicQuotient _ 6 lc rfl,idp16CyclicQuotient _ 2 hc rfl,
    idp16CyclicQuotient _ 3 kc rfl⟩

end CyclicTwelveCover

end

section

section OddDihedralFactors
open Subgroup DihedralGroup
open scoped Pointwise

private theorem idp17TwiceHalfZero (m : ℕ) : (2 : ZMod (2*m)) * (m : ZMod (2*m)) = 0 := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*m)

private def idp17Double (m : ℕ) : ZMod m →+ ZMod (2*m) :=
  ZMod.lift m ⟨zmultiplesHom (ZMod (2*m)) 2,by
    change (m : ℤ) • (2 : ZMod (2*m)) = 0
    rw [natCast_zsmul,nsmul_eq_mul]
    exact (mul_comm _ _).trans (idp17TwiceHalfZero m)⟩

private theorem idp17DoubleInt (m : ℕ) (i : ℤ) :
    idp17Double m (i : ZMod m) = (2*i : ℤ) := by
  rw [idp17Double,ZMod.lift_coe]
  change i • (2 : ZMod (2*m)) = _
  calc
    _ = (i : ZMod (2*m))*2 := by rw [zsmul_eq_mul]
    _ = _ := by push_cast; ring

private theorem idp17DoubleInj (m : ℕ) : Function.Injective (idp17Double m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro i hi
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
  rw [idp17DoubleInt,ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd j m).mpr
  obtain ⟨t,ht⟩ := hi
  refine ⟨t,?_⟩
  push_cast at ht
  linarith

private def idp17DihedralEmbed (m : ℕ) : DihedralGroup m →* DihedralGroup (2*m) where
  toFun := fun x => match x with
    | r i => r (idp17Double m i)
    | sr i => sr (idp17Double m i)
  map_one' := by change r (idp17Double m 0) = 1; rw [map_zero,r_zero]
  map_mul' := by
    rintro (i|i) (j|j)
    · change r (idp17Double m (i+j)) = r (idp17Double m i) * r (idp17Double m j)
      rw [map_add,r_mul_r]
    · change sr (idp17Double m (j-i)) = r (idp17Double m i) * sr (idp17Double m j)
      rw [map_sub,r_mul_sr]
    · change sr (idp17Double m (i+j)) = sr (idp17Double m i) * r (idp17Double m j)
      rw [map_add,sr_mul_r]
    · change r (idp17Double m (j-i)) = sr (idp17Double m i) * sr (idp17Double m j)
      rw [map_sub,sr_mul_sr]

private theorem idp17EmbeddingInj (m : ℕ) : Function.Injective (idp17DihedralEmbed m) := by
  rintro (i|i) (j|j) e
  · exact congrArg r (idp17DoubleInj m (r.inj e))
  · cases e
  · cases e
  · exact congrArg sr (idp17DoubleInj m (sr.inj e))

private abbrev idp17Rotation (m : ℕ) := (r 1 : DihedralGroup (2*m))
private abbrev idp17Z (m : ℕ) := zpowers ((idp17Rotation m)^m)
private abbrev idp17K (m : ℕ) := (idp17DihedralEmbed m).range
private abbrev idp17RotationHalf (m : ℕ) := zpowers ((idp17Rotation m)^2)

private theorem idp17RotationHalfOrder (m : ℕ) (pos : 0 < m) :
    orderOf ((idp17Rotation m)^2) = m := by
  let : NeZero (2*m) := ⟨by omega⟩
  rw [orderOf_pow,orderOf_r_one,show Nat.gcd (2*m) 2 = 2 from
    Nat.gcd_eq_right (dvd_mul_right 2 m),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem idp17HalfTurnOrder (m : ℕ) (pos : 0 < m) :
    orderOf ((idp17Rotation m)^m) = 2 := by
  let : NeZero (2*m) := ⟨by omega⟩
  rw [orderOf_pow,orderOf_r_one,show Nat.gcd (2*m) m = m from
    Nat.gcd_eq_right (dvd_mul_left m 2),Nat.mul_div_cancel _ pos]

private theorem idp17HalfTurnCentral (m : ℕ) : (idp17Rotation m)^m ∈ center (DihedralGroup (2*m)) := by
  have two := idp17TwiceHalfZero m
  have twice : (m : ZMod (2*m)) + m = 0 := (two_mul _).symm.trans two
  have neg : -(m : ZMod (2*m)) = (m : ZMod (2*m)) := (neg_eq_iff_add_eq_zero).mpr twice
  rw [r_one_pow]
  apply mem_center_iff.mpr
  rintro (i|i)
  · rw [r_mul_r,r_mul_r,add_comm]
  · rw [sr_mul_r,r_mul_sr,sub_eq_add_neg,neg]

private theorem idp17RotateEmbedded (m : ℕ) (i : ZMod m) :
    r (idp17Double m i) ∈ idp17RotationHalf m := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
  rw [idp17DoubleInt]
  refine ⟨j,?_⟩
  change ((idp17Rotation m)^2)^j = _
  rw [← zpow_natCast,← zpow_mul,r_one_zpow]
  rfl

private theorem idp17RangeIdentified (m : ℕ) :
    idp17K m = closure ({(idp17Rotation m)^2,sr 0} : Set (DihedralGroup (2*m))) := by
  let L := closure ({(idp17Rotation m)^2,sr 0} : Set (DihedralGroup (2*m)))
  have twoMem : (idp17Rotation m)^2 ∈ idp17K m := by
    refine ⟨r 1,?_⟩
    change r (idp17Double m 1) = _
    rw [← Int.cast_one,idp17DoubleInt,r_one_pow]
    simp
  have refMem : sr 0 ∈ idp17K m := by
    refine ⟨sr 0,?_⟩
    change sr (idp17Double m 0) = sr 0
    rw [map_zero]
  have rot : idp17RotationHalf m ≤ L := zpowers_le.mpr (subset_closure (by simp))
  apply le_antisymm
  · rintro x ⟨(i|i),rfl⟩
    · exact rot (idp17RotateEmbedded m i)
    · change sr (idp17Double m i) ∈ L
      have e : (sr 0 : DihedralGroup (2*m)) * r (idp17Double m i) = sr (idp17Double m i) := by
        rw [sr_mul_r,zero_add]
      exact e ▸ L.mul_mem (subset_closure (by simp)) (rot (idp17RotateEmbedded m i))
  · apply (Subgroup.closure_le _).mpr
    intro x h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact twoMem
    · exact refMem

private theorem idp17Cards (m : ℕ) (hm : 0 < m) :
    Nat.card (idp17Z m) = 2 ∧ Nat.card (idp17K m) = 2*m ∧ Nat.card (DihedralGroup (2*m)) = 2*(2*m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (2*m) := ⟨by omega⟩
  exact ⟨(Nat.card_zpowers _).trans (idp17HalfTurnOrder m hm),
    (Nat.card_congr (MonoidHom.ofInjective (f := idp17DihedralEmbed m) (idp17EmbeddingInj m)).symm.toEquiv).trans
      DihedralGroup.nat_card,DihedralGroup.nat_card⟩

theorem exercise17OddDihedralInternal (m : ℕ) (hm : 3 ≤ m) (om : Odd m) :
    let Z := idp17Z m
    let K := closure ({(idp17Rotation m)^2,sr 0} : Set (DihedralGroup (2*m)))
    Nat.card Z = 2 ∧ Nat.card K = 2*m ∧ Z.Normal ∧ K.Normal ∧
      Z ⊓ K = ⊥ ∧ (Z : Set (DihedralGroup (2*m))) * (K : Set (DihedralGroup (2*m))) = Set.univ ∧
      Nonempty (DihedralGroup (2*m) ≃* Multiplicative (ZMod 2) × DihedralGroup m) := by
  dsimp only
  rw [← idp17RangeIdentified m]
  have pos : 0 < m := by omega
  let : NeZero m := ⟨pos.ne'⟩
  let : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨zc,kc,gc⟩ := idp17Cards m pos
  have zc' : idp17Z m ≤ center (DihedralGroup (2*m)) := zpowers_le.mpr (idp17HalfTurnCentral m)
  let zn : (idp17Z m).Normal := normal_of_le_center zc'
  have ki : (idp17K m).index = 2 := by
    have e := (idp17K m).card_mul_index
    rw [kc,gc,mul_comm 2 (2*m)] at e
    exact Nat.eq_of_mul_eq_mul_left (by omega) e
  let kn : (idp17K m).Normal := normal_of_index_eq_two ki
  have zr := idp17HalfTurnOrder m pos
  have tr : idp17Z m ⊓ idp17K m = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    rcases (idpMemOrderTwoZpowers zr).mp hx.1 with h|h
    · exact h
    · obtain ⟨(j|j),hj⟩ := hx.2
      · have inRot : x ∈ idp17RotationHalf m := hj ▸ idp17RotateEmbedded m j
        have div : orderOf (⟨x,inRot⟩ : idp17RotationHalf m) ∣ Nat.card (idp17RotationHalf m) :=
          orderOf_dvd_natCard _
        rw [← orderOf_injective (idp17RotationHalf m).subtype Subtype.coe_injective,
          Nat.card_zpowers,idp17RotationHalfOrder m pos] at div
        change orderOf x ∣ m at div
        rw [h,zr] at div
        exfalso
        obtain ⟨k,hk⟩ := om
        omega
      · change sr (idp17Double m j) = x at hj
        rw [h,r_one_pow] at hj
        cases hj
  have full := idpFullFromCard (idp17Z m) (idp17K m) tr (by rw [zc,kc,gc])
  exact ⟨zc,kc,zn,kn,tr,full,⟨(internalIsoByMultiplication (idp17Z m) (idp17K m) tr full).symm.trans
    ((idpPrimeSubgroupIso _ Nat.prime_two zc).prodCongr
      (MonoidHom.ofInjective (f := idp17DihedralEmbed m) (idp17EmbeddingInj m)).symm)⟩⟩

theorem exercise17EvenHalfTurnPresent (m : ℕ) (em : Even m) :
    (idp17Rotation m)^m ∈ idp17RotationHalf m := by
  obtain ⟨k,hk⟩ := em
  have e : m = 2*k := by omega
  exact ⟨(k : ℤ),by
    change ((idp17Rotation m)^2)^(k : ℤ) = _
    rw [zpow_natCast,← pow_mul,← e]⟩

end OddDihedralFactors

end

section

section PrimePowerPrefix
open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

theorem exercise18PrefixSizes (P : ℕ → Subgroup G) (p a : ℕ → ℕ) (r : ℕ)
    (normals : ∀ i, (P i).Normal) (prime : ∀ i < r, (p i).Prime)
    (different : Set.InjOn p (Set.Iio r)) (sizes : ∀ i < r, Nat.card (P i) = p i ^ a i) :
    (∀ k ≤ r, (prefixJoin P k).Normal ∧ Nat.card (prefixJoin P k) = ∏ i ∈ Finset.range k, p i^a i) ∧
      (∀ k < r, prefixJoin P k ⊓ P k = ⊥) := by
  let : ∀ i, (P i).Normal := normals
  have cmp (k : ℕ) (hk : k < r) :
      (∏ i ∈ Finset.range k,p i^a i).Coprime (p k^a k) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    have ik := Finset.mem_range.mp hi
    have ir := ik.trans hk
    have ne : p i ≠ p k := fun e => ik.ne (different ir hk e)
    exact Nat.coprime_pow_primes (a i) (a k) (prime i ir) (prime k hk) ne
  have sep (k : ℕ) (hk : k < r) (size : Nat.card (prefixJoin P k) = ∏ i ∈ Finset.range k, p i^a i) :
      prefixJoin P k ⊓ P k = ⊥ := by
    apply disjoint_iff.mp
    apply disjoint_of_coprime_natCard
    rw [size,sizes k hk]
    exact cmp k hk
  have pref (k : ℕ) (hk : k ≤ r) : (prefixJoin P k).Normal ∧
      Nat.card (prefixJoin P k) = ∏ i ∈ Finset.range k, p i^a i := by
    induction k with
    | zero =>
      have e : prefixJoin P 0 = ⊥ := by simp [prefixJoin]
      rw [e,Subgroup.card_bot,Finset.range_zero,Finset.prod_empty]
      exact ⟨inferInstance,rfl⟩
    | succ k ih =>
      have kl : k < r := hk
      have ih := ih kl.le
      let : (prefixJoin P k).Normal := ih.1
      rw [prefixJoinSucc]
      refine ⟨inferInstance,?_⟩
      rw [idpDisjointJoinCard _ _ (sep k kl ih.2),ih.2,sizes k kl,Finset.prod_range_succ]
  exact ⟨pref,fun k hk => sep k hk (pref k hk.le).2⟩

/-- At the final prefix, equal cardinality gives the whole group. -/
theorem exercise18ProductOfNormalPrimePowerSubgroups [Finite G]
    (P : ℕ → Subgroup G) (p a : ℕ → ℕ) (r : ℕ)
    (normals : ∀ i, (P i).Normal) (prime : ∀ i < r, (p i).Prime)
    (different : Set.InjOn p (Set.Iio r)) (sizes : ∀ i < r, Nat.card (P i) = p i ^ a i)
    (gCard : Nat.card G = ∏ i ∈ Finset.range r, p i^a i) :
    ∃ e : (∀ i : Fin r, P i.val) ≃* G, ∀ x, e x = orderedPrefixProduct P r x := by
  obtain ⟨pref,sep⟩ := exercise18PrefixSizes P p a r normals prime different sizes
  have full : prefixJoin P r = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [(pref r le_rfl).2,Subgroup.card_top,gCard])
  obtain ⟨e,he⟩ := orderedPrefixIsoByInduction P normals r sep
  let into := (MulEquiv.subgroupCongr full).trans Subgroup.topEquiv
  refine ⟨e.trans into,fun x => ?_⟩
  exact he x

end PrimePowerPrefix

end

end Arche.Lessons.Products.InternalDirectProduct
