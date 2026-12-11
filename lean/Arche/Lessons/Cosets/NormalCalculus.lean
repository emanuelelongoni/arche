import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Cosets.DedekindLaw
import Arche.Lessons.Cosets.Index

namespace Arche.Lessons.Cosets.NormalCalculus

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem leftAndRightNormalCosets (N : Subgroup G) [nNormal : N.Normal] (g : G) :
    g • (N : Set G) = op g • (N : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    exact Set.mem_smul_set.mpr ⟨g * n * g⁻¹, nNormal.conj_mem n hn g,
      by change g * n * g⁻¹ * g = g * n; group⟩
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Set.mem_smul_set.mp hx
    have stays : g⁻¹ * n * g ∈ N := by
      simpa only [inv_inv] using nNormal.conj_mem n hn g⁻¹
    exact Set.mem_smul_set.mpr ⟨g⁻¹ * n * g, stays, by change g * (g⁻¹ * n * g) = n * g; group⟩

private theorem productUnionLeftCosets (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = ⋃ h ∈ (H : Set G), h • (K : Set G) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, Set.mem_smul_set.mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨h, hh, mem⟩
    obtain ⟨k, hk, eq⟩ := Set.mem_smul_set.mp mem
    exact ⟨h, hh, k, hk, eq⟩

private theorem productUnionRightCosets (H K : Subgroup G) :
    (K : Set G) * (H : Set G) = ⋃ h ∈ (H : Set G), op h • (K : Set G) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_mul]
  constructor
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨h, hh, Set.mem_smul_set.mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨h, hh, mem⟩
    obtain ⟨k, hk, eq⟩ := Set.mem_smul_set.mp mem
    exact ⟨k, hk, h, hh, eq⟩

-- grp.cosets.permutable-subgroups.proof-union-of-cosets-both-ways
theorem permutingFromEqualIndividualCosets (H K : Subgroup G)
    (eq : ∀ h ∈ H, h • (K : Set G) = op h • (K : Set G)) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  rw [productUnionLeftCosets, productUnionRightCosets]
  exact Set.iUnion_congr fun h => Set.iUnion_congr (eq h)

theorem elementwiseCommutingSubgroupsPermute (H K : Subgroup G)
    (commute : ∀ h ∈ H, ∀ k ∈ K, Commute h k) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  apply permutingFromEqualIndividualCosets H K
  intro h hh
  ext x
  simp only [Set.mem_smul_set]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (commute h hh k hk).eq.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (commute h hh k hk).eq⟩

theorem normalSubgroupPermutesWithEverySubgroup (N : Subgroup G) [nNormal : N.Normal] (H : Subgroup G) :
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) :=
  permutingFromEqualIndividualCosets H N (fun h _ => leftAndRightNormalCosets N h)

theorem permutabilityFromCyclicSubgroups (H : Subgroup G)
    (cyclic : ∀ k : G, (H : Set G) * (zpowers k : Set G) = (zpowers k : Set G) * (H : Set G)) :
    ∀ K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  intro K
  have incl : (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G) := by
    intro x hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    have m : h * k ∈ (H : Set G) * (zpowers k : Set G) :=
      Set.mem_mul.mpr ⟨h, hh, k, mem_zpowers k, rfl⟩
    rw [cyclic k] at m
    obtain ⟨y, hy, z, hz, eq⟩ := Set.mem_mul.mp m
    exact Set.mem_mul.mpr ⟨y, zpowers_le.mpr hk hy, z, hz, eq⟩
  exact ((Arche.Lessons.Cosets.SubgroupProducts.productSubgroupByInversion H K).2.2.1).mp incl

-- grp.cosets.normality-is-relative.proof-restrict-the-conjugators
theorem normalityByRestrictingConjugators (N H : Subgroup G) [nNormal : N.Normal] :
    (N.subgroupOf H).Normal := by
  constructor
  intro x hx g
  exact nNormal.conj_mem x.val hx g.val

theorem nonnormalityExtendsAmbientGroup (N H : Subgroup G)
    (h : ¬ (N.subgroupOf H).Normal) : ¬ N.Normal :=
  fun normal => h (@normalityByRestrictingConjugators _ _ N H normal)

-- grp.cosets.subgroup-times-normal.proof-move-n-across-h
theorem subgroupTimesNormalByMovingFactors (H N : Subgroup G) [nNormal : N.Normal] :
    (∀ h ∈ H, h • (N : Set G) = op h • (N : Set G)) ∧
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) ∧
    (↑(H ⊔ N) : Set G) = (H : Set G) * (N : Set G) ∧
    (N.subgroupOf (H ⊔ N)).Normal ∧ ((H ⊓ N).subgroupOf H).Normal := by
  have perm := normalSubgroupPermutesWithEverySubgroup N H
  refine ⟨fun h _ => leftAndRightNormalCosets N h, perm,
    (Arche.Lessons.Cosets.SubgroupProducts.productSubgroupByInversion H N).2.2.2.2 perm,
    normalityByRestrictingConjugators N (H ⊔ N), ?_⟩
  constructor
  intro x hx h
  exact ⟨H.mul_mem (H.mul_mem h.property hx.1) (H.inv_mem h.property), nNormal.conj_mem x.val hx.2 h.val⟩

-- grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both
theorem commutatorInBothOfMutuallyNormalized (N M : Subgroup G)
    {n m : G} (hn : n ∈ N) (hm : m ∈ M)
    (intoN : m * n⁻¹ * m⁻¹ ∈ N) (intoM : n * m * n⁻¹ ∈ M) :
    n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M := by
  refine ⟨?_, M.mul_mem intoM (M.inv_mem hm)⟩
  change n * m * n⁻¹ * m⁻¹ ∈ N
  have mem := N.mul_mem hn intoN
  simpa only [mul_assoc] using mem

theorem commutatorInBothNormalSubgroups (N M : Subgroup G) [nNormal : N.Normal] [mNormal : M.Normal]
    {n m : G} (hn : n ∈ N) (hm : m ∈ M) :
    n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M :=
  commutatorInBothOfMutuallyNormalized N M hn hm
    (nNormal.conj_mem n⁻¹ (N.inv_mem hn) m) (mNormal.conj_mem m hm n)

theorem disjointNormalSubgroupsCommute (N M : Subgroup G) [nNormal : N.Normal] [mNormal : M.Normal]
    (meet : N ⊓ M = ⊥) {n m : G} (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  have inside := commutatorInBothNormalSubgroups N M hn hm
  rw [meet, mem_bot] at inside
  change n * m = m * n
  exact (by
    calc
      n * m = (n * m * n⁻¹ * m⁻¹) * m * n := by group
      _ = m * n := by rw [inside, one_mul])

theorem coprimeNormalSubgroupsCommute (N M : Subgroup G) [Finite N] [Finite M] [nNormal : N.Normal] [mNormal : M.Normal]
    (co : (Nat.card N).Coprime (Nat.card M)) {n m : G} (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  have nDiv := card_dvd_of_le (inf_le_left : N ⊓ M ≤ N)
  have mDiv := card_dvd_of_le (inf_le_right : N ⊓ M ≤ M)
  have orderOne := Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd nDiv mDiv)
  exact disjointNormalSubgroupsCommute N M (card_eq_one.mp orderOne) hn hm

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem conjugateFixesNormal (N : Subgroup G) [normal : N.Normal] (g : G) :
    Conjugation.conjugateSubgroupByImage g N = N := by
  ext x
  constructor
  · intro hm
    obtain ⟨y, hy, rfl⟩ := hm
    exact normal.conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · change g⁻¹ * x * g ∈ N
      simpa only [inv_inv] using normal.conj_mem x hx g⁻¹
    · unfold Conjugation.conjugateElement
      group

private theorem fixedConjugateIsNormal (N : Subgroup G)
    (fixed : ∀ g, Conjugation.conjugateSubgroupByImage g N = N) : N.Normal := by
  constructor
  intro x hx g
  rw [← fixed g]
  exact ⟨x, hx, rfl⟩

-- grp.cosets.normal-intersection-and-product.proof-conjugate-each-factor
theorem normalIntersectionByElements {ι : Type*} (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) : (⨅ i, H i).Normal := by
  constructor
  intro x hx g
  exact mem_iInf.mpr fun i => (normals i).conj_mem x (mem_iInf.mp hx i) g

theorem normalPairProductByFactors (N M : Subgroup G) [nn : N.Normal] [mn : M.Normal] :
    (↑(N ⊔ M) : Set G) = (N : Set G) * (M : Set G) ∧ (N ⊔ M).Normal := by
  have eq := (subgroupTimesNormalByMovingFactors N M).2.2.1
  refine ⟨eq, ⟨?_⟩⟩
  intro x hx g
  have mem : x ∈ (N : Set G) * (M : Set G) := eq ▸ hx
  obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp mem
  change g * (n * m) * g⁻¹ ∈ (↑(N ⊔ M) : Set G)
  rw [eq]
  exact Set.mem_mul.mpr ⟨_, nn.conj_mem n hn g, _, mn.conj_mem m hm g, by group⟩

theorem normalFamilyFiniteProduct {ι : Type*} (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) (l : List ι) :
    (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = SubgroupProducts.familySetProduct H l := by
  exact SubgroupProducts.finiteFamilyJoinByBuildingPairs H
    (fun i j => @normalSubgroupPermutesWithEverySubgroup _ _ (H j) (normals j) (H i)) l

theorem normalFamilyJoinByFactors {ι : Type*} [Nonempty ι] (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) :
    (↑(⨆ i, H i) : Set G) = {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧ x ∈ SubgroupProducts.familySetProduct H l} ∧
      (⨆ i, H i).Normal := by
  have eq : (↑(⨆ i, H i) : Set G) = {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧
      x ∈ SubgroupProducts.familySetProduct H l} := by
    exact SubgroupProducts.familyJoinByDirectedUnion H
      (fun i j => @normalSubgroupPermutesWithEverySubgroup _ _ (H j) (normals j) (H i))
  refine ⟨eq, ⟨?_⟩⟩
  intro x hx g
  have preserve (l : List ι) (y : G) (hy : y ∈ SubgroupProducts.familySetProduct H l) :
      g * y * g⁻¹ ∈ SubgroupProducts.familySetProduct H l := by
    induction l generalizing y with
    | nil =>
      have : y = 1 := hy
      subst y
      simp [SubgroupProducts.familySetProduct]
    | cons i l ih =>
      change y ∈ (H i : Set G) * SubgroupProducts.familySetProduct H l at hy
      obtain ⟨n, hn, z, hz, rfl⟩ := Set.mem_mul.mp hy
      change g * (n * z) * g⁻¹ ∈ (H i : Set G) * SubgroupProducts.familySetProduct H l
      exact Set.mem_mul.mpr ⟨_, (normals i).conj_mem n hn g, _, ih z hz, by group⟩
  obtain ⟨l, ne, nd, mem⟩ := show x ∈ {y | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧
    y ∈ SubgroupProducts.familySetProduct H l} from eq ▸ hx
  change g * x * g⁻¹ ∈ (↑(⨆ i, H i) : Set G)
  rw [eq]
  exact ⟨l, ne, nd, preserve l x mem⟩

-- grp.cosets.normal-intersection-and-product.proof-conjugate-the-join
theorem normalIntersectionAndJoinByTransport {ι : Type*} (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) : (⨅ i, H i).Normal ∧ (⨆ i, H i).Normal := by
  have fixes (g : G) (i : ι) := @conjugateFixesNormal _ _ (H i) (normals i) g
  constructor
  · apply fixedConjugateIsNormal
    intro g
    rw [Conjugation.conjugationOfIntersectionsByImage, funext (fixes g)]
  · apply fixedConjugateIsNormal
    intro g
    rw [Conjugation.conjugationOfJoinsByMinimality, funext (fixes g)]

theorem normalSubgroupsHaveAllBounds {ι : Type*} (H : ι → Subgroup G)
    (normals : ∀ i, (H i).Normal) :
    (⨅ i, H i).Normal ∧ IsGLB (Set.range H) (⨅ i, H i) ∧
    (⨆ i, H i).Normal ∧ IsLUB (Set.range H) (⨆ i, H i) := by
  have lower := normalIntersectionByElements H normals
  have upper : (⨆ i, H i).Normal := by
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      let := empty
      rw [iSup_of_empty]
      infer_instance
    | inr nonempty =>
      let := nonempty
      exact (normalFamilyJoinByFactors H normals).2
  exact ⟨lower, isGLB_iInf, upper, isLUB_iSup⟩

-- grp.cosets.normal-lattice-modular.proof-apply-dedekind-law
theorem normalModularLawByDedekind (N M L : Subgroup G) [N.Normal] [mn : M.Normal] [ln : L.Normal]
    (inc : N ≤ L) :
    (N : Set G) * (↑(M ⊓ L) : Set G) = ((N : Set G) * (M : Set G)) ∩ L ∧
    N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L := by
  have law := (DedekindLaw.dedekindByChasingAnElement N M L inc).1
  let : (M ⊓ L).Normal := ⟨fun x hx g => ⟨mn.conj_mem x hx.1 g, ln.conj_mem x hx.2 g⟩⟩
  have p := (normalPairProductByFactors N (M ⊓ L)).1
  have q := (normalPairProductByFactors N M).1
  refine ⟨law, SetLike.coe_injective ?_⟩
  rw [p, law, Subgroup.coe_inf, q]

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem conjugateInsideSelf (H : Subgroup G) {g : G} (hg : g ∈ H) :
    Conjugation.conjugateSubset g (H : Set G) = H := by
  ext x
  constructor
  · intro hm
    obtain ⟨y, hy, rfl⟩ := hm
    exact H.mul_mem (H.mul_mem hg hy) (H.inv_mem hg)
  · intro hm
    refine ⟨g⁻¹ * x * g, H.mul_mem (H.mul_mem (H.inv_mem hg) hm) hg, ?_⟩
    unfold Conjugation.conjugateElement
    group

-- grp.cosets.maximal-permutable-normal.proof-product-with-a-conjugate
theorem properSubgroupCannotFillWithConjugate (H : Subgroup G) (proper : H ≠ ⊤) (g : G) :
    (H : Set G) * (Conjugation.conjugateSubgroupByImage g H : Set G) ≠ Set.univ := by
  intro full
  let K := Conjugation.conjugateSubgroupByImage g H
  have fullReverse := (SubgroupProducts.factorisationReversesByInversion H K).mp full
  have mem : g ∈ (K : Set G) * (H : Set G) := by rw [fullReverse]; trivial
  obtain ⟨x, hx, h, hh, eq⟩ := Set.mem_mul.mp mem
  have identify : (K : Set G) = Conjugation.conjugateSubset x (H : Set G) := by
    change Conjugation.conjugateSubset g (H : Set G) = _
    rw [← eq, ← Conjugation.conjugationCompositionOnSets, conjugateInsideSelf H hh]
  have equalSets : (K : Set G) = (H : Set G) := by
    have inverse := congrArg (Conjugation.conjugateSubset x⁻¹) identify
    rw [conjugateInsideSelf K (K.inv_mem hx), Conjugation.conjugationCompositionOnSets, inv_mul_cancel] at inverse
    have idSets : Conjugation.conjugateSubset 1 (H : Set G) = H := by
      unfold Conjugation.conjugateSubset Conjugation.conjugateElement
      simp
    rw [idSets] at inverse
    exact inverse
  change (H : Set G) * (K : Set G) = Set.univ at full
  rw [equalSets, (SubgroupProducts.productSubgroupIdempotentByElements H).1] at full
  exact proper (SetLike.coe_injective full)

theorem maximalPermutingConjugatesIsNormal (M : Subgroup G) (maximal : IsCoatom M)
    (permute : ∀ g, let K := Conjugation.conjugateSubgroupByImage g M
      (M : Set G) * (K : Set G) = (K : Set G) * (M : Set G)) : M.Normal := by
  constructor
  intro x hx g
  let K := Conjugation.conjugateSubgroupByImage g M
  have coeJoin : (↑(M ⊔ K) : Set G) = (M : Set G) * (K : Set G) :=
    (SubgroupProducts.productSubgroupByInversion M K).2.2.2.2 (permute g)
  have joined : M ⊔ K = M := by
    by_contra ne
    have top := maximal.2 (M ⊔ K) (lt_of_le_of_ne le_sup_left (Ne.symm ne))
    rw [top, Subgroup.coe_top] at coeJoin
    exact properSubgroupCannotFillWithConjugate M maximal.1 g coeJoin.symm
  have contain : K ≤ M := joined ▸ le_sup_right
  exact contain ⟨x, hx, rfl⟩

private def restrictConjugation (C : Subgroup G) [normal : C.Normal] (g : G) : C ≃* C where
  toFun x := ⟨g * x.val * g⁻¹, normal.conj_mem x.val x.property g⟩
  invFun x := ⟨g⁻¹ * x.val * g, by
    simpa only [inv_inv] using normal.conj_mem x.val x.property g⁻¹⟩
  left_inv x := Subtype.ext (by
    change g⁻¹ * (g * x.val * g⁻¹) * g = x.val
    group)
  right_inv x := Subtype.ext (by
    change g * (g⁻¹ * x.val * g) * g⁻¹ = x.val
    group)
  map_mul' x y := Subtype.ext (by
    change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
    group)

-- grp.cosets.subgroup-of-normal-cyclic.proof-unique-subgroup-of-its-order
theorem subgroupOfNormalCyclicByUniqueness (C H : Subgroup G) [C.Normal] [IsCyclic C] (inc : H ≤ C) :
    H.Normal := by
  constructor
  intro x hx g
  let f := restrictConjugation C g
  let L := H.subgroupOf C
  have fixed : L.map f.toMonoidHom = L := by
    by_cases finite : Finite C
    · let := finite
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      exact Nat.card_congr (L.equivMapOfInjective f.toMonoidHom f.injective).symm.toEquiv
    · exact IsCyclic.subgroup_eq_iff_index_eq.mpr (L.index_map_equiv f)
  have im : f ⟨x, inc hx⟩ ∈ L.map f.toMonoidHom := ⟨⟨x, inc hx⟩, hx, rfl⟩
  rw [fixed] at im
  exact im

-- grp.cosets.subgroup-of-normal-cyclic.proof-conjugate-the-generator
theorem subgroupOfNormalCyclicByPowerMap (C H : Subgroup G) [normal : C.Normal]
    [IsCyclic C] (inc : H ≤ C) : H.Normal := by
  have hCyclic : IsCyclic H := by
    let L := H.subgroupOf C
    let : IsCyclic L := inferInstance
    exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe inc).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe inc).surjective
  let := hCyclic
  obtain ⟨c, cGen⟩ := IsCyclic.exists_zpow_surjective (G := ↥C)
  obtain ⟨h, hGen⟩ := IsCyclic.exists_zpow_surjective (G := ↥H)
  obtain ⟨d, hPower⟩ := cGen ⟨h.val, inc h.property⟩
  have hVal : c.val ^ d = h.val :=
    congrArg (fun y : C => y.val) hPower
  constructor
  intro x hx g
  let f := MulAut.conj g
  obtain ⟨k, kPower⟩ := cGen ⟨f c.val, normal.conj_mem _ c.property g⟩
  obtain ⟨t, tPower⟩ := hGen ⟨x, hx⟩
  have kVal : c.val ^ k = f c.val :=
    congrArg (fun y : C => y.val) kPower
  have xVal : h.val ^ t = x :=
    congrArg (fun y : H => y.val) tPower
  change f x ∈ H
  have eq : f x = h.val ^ (k * t) := by
    rw [← xVal, ← hVal, ← zpow_mul, map_zpow, ← kVal, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  rw [eq]
  exact H.zpow_mem h.property _

end

section

open Subgroup Finset
open scoped Pointwise

private def ncConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹

private def ncCarrierSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (step : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun x hx y hy => step x hx y hy)

private theorem ncCarrierNormal {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) (S : Finset G) (carrier : (H : Set G) = S)
    (stable : ∀ g : G, S.image (ncConj g) = S) : H.Normal := by
  constructor
  intro x hx g
  have xS : x ∈ S := by
    change x ∈ (H : Set G) at hx
    rwa [carrier] at hx
  change ncConj g x ∈ (H : Set G)
  rw [carrier, ← stable g]
  exact Finset.mem_image.mpr ⟨x, xS, rfl⟩

private theorem ncCarrierAbelian {G : Type*} [Group G] (H : Subgroup G) (S : Finset G)
    (carrier : (H : Set G) = S) (commute : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ K : Subgroup G, (K.subgroupOf H).Normal := by
  intro K
  constructor
  intro x hx g
  have hS (y : H) : y.val ∈ S := by
    have mem : y.val ∈ (H : Set G) := y.property
    rwa [carrier] at mem
  change (g.val * x.val * g.val⁻¹) ∈ K
  rw [commute _ (hS g) _ (hS x), mul_inv_cancel_right]
  exact hx

private abbrev NC4 := DihedralGroup 4
private def ncR : NC4 := .r 1
private def ncS : NC4 := .sr 0
private def ncD4K : Finset NC4 := {1, ncS}
private def ncD4K' : Finset NC4 := {1, ncR ^ 2 * ncS}
private def ncD4Z : Finset NC4 := {1, ncR ^ 2}
private def ncD4R : Finset NC4 := {1, ncR, ncR ^ 2, ncR ^ 3}
private def ncD4V : Finset NC4 := {1, ncR ^ 2, ncS, ncR ^ 2 * ncS}
private def ncD4V' : Finset NC4 := {1, ncR ^ 2, ncR * ncS, ncR ^ 3 * ncS}
private def ncD4Reflection : Subgroup NC4 := ncCarrierSubgroup ncD4K (by decide) (by decide)
private def ncD4Middle : Subgroup NC4 := ncCarrierSubgroup ncD4V (by decide) (by decide)
private def ncD4Rotation : Subgroup NC4 := ncCarrierSubgroup ncD4R (by decide) (by decide)

-- The labels, the two distinct diagonal reflection subgroups, and the conjugating identity.
theorem normalCalculusSquareRelabelling :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    r ^ 2 * s = Equiv.swap 0 2 ∧ s * r⁻¹ = r * s ∧ ncConj r s = r ^ 2 * s ∧
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    s * r = r ^ 3 * s ∧ s * r = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide

private abbrev ncD4Class (x : NC4) := (univ : Finset NC4).image (fun g => ncConj g x)

private theorem ncD4VClasses :
    ncD4Class 1 = {1} ∧ ncD4Class (ncR ^ 2) = {ncR ^ 2} ∧
    ncD4Class ncR = {ncR, ncR ^ 3} ∧ ncD4Class ncS = {ncS, ncR ^ 2 * ncS} ∧
    ncD4Class (ncR * ncS) = {ncR * ncS, ncR ^ 3 * ncS} := by decide

-- Opening case 1 and the named failure of transitivity.
theorem normalCalculusReflectionTower :
    ncD4Reflection ≤ ncD4Middle ∧ (ncD4Reflection.subgroupOf ncD4Middle).Normal ∧
      ncD4Middle.Normal ∧ ¬ ncD4Reflection.Normal ∧ ncR ∉ ncD4Middle ∧
      ncConj ncR ncS = ncR ^ 2 * ncS ∧ ncD4K.image (ncConj ncR) = ncD4K' := by
  have stable : ∀ g : NC4, ncD4V.image (ncConj g) = ncD4V := by
    intro g
    have sub : ncD4V.image (ncConj g) ⊆ ncD4V := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [ncD4V, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · have mem : ncConj g 1 ∈ ncD4Class 1 :=
          Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
        rw [ncD4VClasses.1] at mem
        exact (by decide : ({1} : Finset NC4) ⊆ ncD4V) mem
      · have mem : ncConj g (ncR ^ 2) ∈ ncD4Class (ncR ^ 2) :=
          Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
        rw [ncD4VClasses.2.1] at mem
        exact (by decide : ({ncR ^ 2} : Finset NC4) ⊆ ncD4V) mem
      · have mem : ncConj g ncS ∈ ncD4Class ncS :=
          Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
        rw [ncD4VClasses.2.2.2.1] at mem
        exact (by decide : ({ncS, ncR ^ 2 * ncS} : Finset NC4) ⊆ ncD4V) mem
      · have mem : ncConj (g * ncR) ncS ∈ ncD4Class ncS :=
          Finset.mem_image.mpr ⟨g * ncR, Finset.mem_univ _, rfl⟩
        rw [ncD4VClasses.2.2.2.1] at mem
        have eq : ncConj (g * ncR) ncS = ncConj g (ncR ^ 2 * ncS) := by
          have e : ncConj ncR ncS = ncR ^ 2 * ncS := by decide
          rw [← e]
          simp [ncConj, mul_assoc]
        rw [eq] at mem
        exact (by decide : ({ncS, ncR ^ 2 * ncS} : Finset NC4) ⊆ ncD4V) mem
    have eq : (ncD4V.image (ncConj g)).card = ncD4V.card := by
      exact Finset.card_image_of_injective _ (fun x y e => by
        exact mul_left_cancel (mul_right_cancel e))
    exact Finset.eq_of_subset_of_card_le sub eq.ge
  have m : ncS ∈ ncD4Reflection := (by decide : ncS ∈ ncD4K)
  have moved : ncConj ncR ncS ∉ ncD4Reflection := (by decide : ncConj ncR ncS ∉ ncD4K)
  exact ⟨(by decide : ncD4K ⊆ ncD4V),
    ncCarrierAbelian ncD4Middle ncD4V rfl (by decide) _,
    ncCarrierNormal ncD4Middle ncD4V rfl stable,
    fun normal => moved (normal.conj_mem ncS m ncR), (by decide : ncR ∉ ncD4V), by decide, by decide⟩

private abbrev NCS4 := Equiv.Perm (Fin 4)
private abbrev NCA4 := alternatingGroup (Fin 4)
private def ncDouble12 : NCS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def ncDouble13 : NCS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def ncDouble14 : NCS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def ncKlein : Finset NCS4 := {1, ncDouble12, ncDouble13, ncDouble14}
private def ncKleinS4 : Subgroup NCS4 := ncCarrierSubgroup ncKlein (by decide) (by decide)
private def ncAlternatingDouble (x : NCS4) (even : x.sign = 1) : NCA4 :=
  ⟨x, Equiv.Perm.mem_alternatingGroup.mpr even⟩
private def ncA4A : NCA4 := ncAlternatingDouble ncDouble12 (by decide)
private def ncA4B : NCA4 := ncAlternatingDouble ncDouble13 (by decide)
private def ncA4C : NCA4 := ncAlternatingDouble ncDouble14 (by decide)
private def ncA4P : NCA4 := ncAlternatingDouble (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide)
private def ncA4V : Finset NCA4 := {1, ncA4A, ncA4B, ncA4C}
private def ncA4K : Finset NCA4 := {1, ncA4A}
private def ncA4Middle : Subgroup NCA4 := ncCarrierSubgroup ncA4V (by decide) (by decide)
private def ncA4Small : Subgroup NCA4 := ncCarrierSubgroup ncA4K (by decide) (by decide)

-- Opening case 2.
theorem normalCalculusAlternatingTower :
    ncA4Small ≤ ncA4Middle ∧ (ncA4Small.subgroupOf ncA4Middle).Normal ∧
      ncA4Middle.Normal ∧ ¬ ncA4Small.Normal ∧ ncA4P ∉ ncA4Middle ∧
      ncConj ncA4P ncA4A = ncA4C ∧ ncA4K.image (ncConj ncA4P) = {1, ncA4C} := by
  have wm : ncA4A ∈ ncA4Small := (by decide : ncA4A ∈ ncA4K)
  have moved : ncConj ncA4P ncA4A ∉ ncA4Small := (by decide : ncConj ncA4P ncA4A ∉ ncA4K)
  exact ⟨(by decide : ncA4K ⊆ ncA4V), ncCarrierAbelian ncA4Middle ncA4V rfl (by decide) _,
    ncCarrierNormal ncA4Middle ncA4V rfl (by decide),
    fun normal => moved (normal.conj_mem ncA4A wm ncA4P), (by decide : ncA4P ∉ ncA4V), by decide, by decide⟩

-- The two non-normal reflections multiply to the normal four-group, and are exchanged by r.
theorem normalCalculusTwoNonnormalFactorsInD4 :
    ncD4K * ncD4K' = ncD4V ∧ ncS * (ncR ^ 2 * ncS) = ncR ^ 2 ∧
      ncConj ncR ncS ∉ ncD4K ∧ ncConj ncR (ncR ^ 2 * ncS) = ncS ∧ ncS ∉ ncD4K' := by decide

-- The D₄ example and failed distributivity. The products and meets are the literal carriers.
theorem normalCalculusDihedralLattice :
    ncD4Rotation.Normal ∧ ncD4Middle.Normal ∧
      (∀ a ∈ ncD4R, ∀ b ∈ ncD4R, a * b = b * a) ∧
      (∀ a ∈ ncD4V, ∀ b ∈ ncD4V, a * b = b * a) ∧ ncR * ncS ≠ ncS * ncR ∧
      ncD4R ∩ ncD4V = ncD4Z ∧ ncD4R ∩ ncD4V' = ncD4Z ∧ ncD4V ∩ ncD4V' = ncD4Z ∧
      ncD4R * ncD4V = univ ∧ ncD4R * ncD4V' = univ ∧ ncD4V * ncD4V' = univ ∧
      ncD4R ∩ (ncD4V * ncD4V') = ncD4R ∧ (ncD4R ∩ ncD4V) * (ncD4R ∩ ncD4V') = ncD4Z ∧
      ncD4R ≠ ncD4Z := by
  exact ⟨ncCarrierNormal ncD4Rotation ncD4R rfl (by decide), normalCalculusReflectionTower.2.2.1,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩


private def nc12 : NCS4 := Equiv.swap 0 1
private def nc13 : NCS4 := Equiv.swap 0 2
private def nc14 : NCS4 := Equiv.swap 0 3
private def nc23 : NCS4 := Equiv.swap 1 2
private def nc34 : NCS4 := Equiv.swap 2 3
private def nc1234 : NCS4 := nc12 * nc23 * nc34
private def nc1324 : NCS4 := nc13 * Equiv.swap 2 1 * Equiv.swap 1 3
private def nc1423 : NCS4 := nc1324⁻¹
private def ncPair12 : Finset NCS4 := {1, nc12}
private def ncPair13 : Finset NCS4 := {1, nc13}
private def ncPair14 : Finset NCS4 := {1, nc14}
private def ncOrderEight (H : Finset NCS4) : Finset NCS4 := H * ncKlein
private def ncSquareOrdinary : Finset NCS4 :=
  (range 4).image (nc1234 ^ ·) ∪ (range 4).image (fun n => nc1234 ^ n * nc13)
private def ncFixFour : Finset NCS4 := univ.filter (fun p => p 3 = 3)
private def ncRotationFour : Finset NCS4 := (range 4).image (nc1234 ^ ·)

private theorem ncKleinS4Normal : ncKleinS4.Normal :=
  ncCarrierNormal ncKleinS4 ncKlein rfl (by decide)

-- grp.cosets.eg-hn-in-s4: the three displayed products, the eight elements, and
-- the four rotations and four reflections in corner order 1,3,2,4.
theorem normalCalculusS4KleinProductCalculations :
    ncPair12 ∩ ncKlein = {1} ∧ (ncOrderEight ncPair12).card = 8 ∧
    nc12 * ncDouble12 = nc34 ∧ nc12 * ncDouble13 = nc1324 ∧ nc12 * ncDouble14 = nc1423 ∧
    ncOrderEight ncPair12 = {1, ncDouble12, ncDouble13, ncDouble14, nc12, nc34, nc1324, nc1423} ∧
    nc1324 ^ 2 = ncDouble12 ∧ nc1324 ^ 3 = nc1423 ∧
    orderOf nc1324 = 4 ∧
    ncOrderEight ncPair12 = (range 4).image (nc1324 ^ ·) ∪
      (range 4).image (fun n => nc1324 ^ n * nc12) ∧
    ncConj nc1324 nc12 = nc34 ∧ nc34 ∉ ncPair12 := by
  have fourth : nc1324 ^ 4 = 1 := by decide
  have second : nc1324 ^ 2 ≠ 1 := by decide
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have order : orderOf nc1324 = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) second fourth
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, order, by decide, by decide, by decide⟩

private def ncD12 : Subgroup NCS4 := ncCarrierSubgroup (ncOrderEight ncPair12) (by decide) (by decide)
private def ncD13 : Subgroup NCS4 := ncCarrierSubgroup (ncOrderEight ncPair13) (by decide) (by decide)
private def ncD14 : Subgroup NCS4 := ncCarrierSubgroup (ncOrderEight ncPair14) (by decide) (by decide)
private def ncH12 : Subgroup NCS4 := ncCarrierSubgroup ncPair12 (by decide) (by decide)

private theorem ncD12Conjugates :
    (univ : Finset NCS4).image (fun g => (ncOrderEight ncPair12).image (ncConj g)) =
      {ncOrderEight ncPair12, ncOrderEight ncPair13, ncOrderEight ncPair14} := by decide

theorem normalCalculusS4KleinProductSubgroupStatements :
    (ncKleinS4.subgroupOf ncD12).Normal ∧ ((ncH12 ⊓ ncKleinS4).subgroupOf ncH12).Normal ∧
      ¬ (ncH12.subgroupOf ncD12).Normal ∧ ¬ ncD12.Normal := by
  refine ⟨⟨fun x hx g => ncKleinS4Normal.conj_mem x.val hx g.val⟩, ⟨?_⟩, ?_, ?_⟩
  · intro x hx g
    exact ⟨ncH12.mul_mem (ncH12.mul_mem g.property hx.1) (ncH12.inv_mem g.property),
      ncKleinS4Normal.conj_mem x.val hx.2 g.val⟩
  · intro h
    let x : ncD12 := ⟨nc12, (by decide : nc12 ∈ ncOrderEight ncPair12)⟩
    let g : ncD12 := ⟨nc1324, (by decide : nc1324 ∈ ncOrderEight ncPair12)⟩
    have hm : x ∈ ncH12.subgroupOf ncD12 := (by decide : nc12 ∈ ncPair12)
    exact (by decide : ncConj nc1324 nc12 ∉ ncPair12) (h.conj_mem x hm g)
  · intro h
    have mem : nc12 ∈ ncD12 := (by decide : nc12 ∈ ncOrderEight ncPair12)
    exact (by decide : ncConj nc23 nc12 ∉ ncOrderEight ncPair12) (h.conj_mem nc12 mem nc23)

-- Every subgroup of order eight is Sylow 2, hence a conjugate of the one with
-- the stated carrier. The table evaluates precisely those conjugates.
theorem normalCalculusS4OrderEightSubgroups (U : Subgroup NCS4) :
    Nat.card U = 8 ↔ U = ncD12 ∨ U = ncD13 ∨ U = ncD14 := by
  have c12 : Nat.card ncD12 = 8 := (Nat.card_eq_finsetCard (ncOrderEight ncPair12)).trans (by decide)
  have c13 : Nat.card ncD13 = 8 := (Nat.card_eq_finsetCard (ncOrderEight ncPair13)).trans (by decide)
  have c14 : Nat.card ncD14 = 8 := (Nat.card_eq_finsetCard (ncOrderEight ncPair14)).trans (by decide)
  constructor
  · intro size
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    have gsize : Nat.card NCS4 = 24 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have eight : (2 : ℕ) ^ (Nat.card NCS4).factorization 2 = 8 := by
      have fact : (24 : ℕ).factorization 2 = 3 := by
        rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide,
          Nat.factorization_mul (by decide : (2 : ℕ)^3 ≠ 0) (by decide : (3 : ℕ) ≠ 0)]
        simp [Nat.prime_three.factorization]
        exact Nat.factorization_pow_self (p := 2) (n := 3) (by decide)
      rw [gsize, fact]
      decide
    let P : Sylow 2 NCS4 := Sylow.ofCard ncD12 (c12.trans eight.symm)
    let Q : Sylow 2 NCS4 := Sylow.ofCard U (size.trans eight.symm)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq NCS4 P Q
    have coe : (U : Set NCS4) = (ncOrderEight ncPair12).image (ncConj g) := by
      change (Q : Set NCS4) = _
      rw [← hg, Sylow.coe_smul, Finset.coe_image]
      rfl
    have found : (ncOrderEight ncPair12).image (ncConj g) ∈
        (univ : Finset NCS4).image (fun h => (ncOrderEight ncPair12).image (ncConj h)) :=
      Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
    rw [ncD12Conjugates] at found
    simp only [Finset.mem_insert, Finset.mem_singleton] at found
    rcases found with h | h | h
    · exact Or.inl (SetLike.coe_injective (by rw [coe, h]; rfl))
    · exact Or.inr (Or.inl (SetLike.coe_injective (by rw [coe, h]; rfl)))
    · exact Or.inr (Or.inr (SetLike.coe_injective (by rw [coe, h]; rfl)))
  · rintro (rfl | rfl | rfl)
    exacts [c12, c13, c14]

theorem normalCalculusS4OrderEightCarriersDistinct :
    ncOrderEight ncPair12 ≠ ncOrderEight ncPair13 ∧
      ncOrderEight ncPair12 ≠ ncOrderEight ncPair14 ∧
      ncOrderEight ncPair13 ≠ ncOrderEight ncPair14 := by decide

-- The two unequal individual cosets, despite the full group factorization,
-- and the two witnesses with a normal intersection/product.
set_option maxRecDepth 15000 in
theorem normalCalculusS4CounterexampleCalculations :
    ncSquareOrdinary.card = 8 ∧ ncFixFour.card = 6 ∧
    ncSquareOrdinary * ncFixFour = univ ∧ ncFixFour * ncSquareOrdinary = univ ∧
    ncFixFour.image (nc1234 * ·) = univ.filter (fun p : NCS4 => p 3 = 0) ∧
    ncFixFour.image (· * nc1234) = univ.filter (fun p : NCS4 => p 2 = 3) ∧
    ncFixFour.image (nc1234 * ·) ≠ ncFixFour.image (· * nc1234) ∧
    ncConj nc12 nc13 = nc23 ∧ nc23 ∉ ncSquareOrdinary ∧
    ncSquareOrdinary.image (nc12 * ·) ≠ ncSquareOrdinary.image (· * nc12) ∧
    ncRotationFour ∩ univ.filter (fun p : NCS4 => p.sign = 1) = {1, ncDouble13} ∧
    ncConj nc12 ncDouble13 = ncDouble14 ∧ ncDouble14 ∉ ({1, ncDouble13} : Finset NCS4) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private abbrev NCS3 := Equiv.Perm (Fin 3)
private def ncS3T12 : NCS3 := Equiv.swap 0 1
private def ncS3T13 : NCS3 := Equiv.swap 0 2
private def ncS3T23 : NCS3 := Equiv.swap 1 2
private def ncS3Cycle : NCS3 := ncS3T12 * ncS3T23
private def ncS3Pair (s : NCS3) : Finset NCS3 := {1, s}
private def ncS3A : Finset NCS3 := {1, ncS3Cycle, ncS3Cycle⁻¹}

-- The two products, the two readings of their commutator, and the conjugate
-- exhibiting nonnormality of the order-two subgroup (also the degenerate meet).
theorem normalCalculusS3DisjointNoncommuting :
    ncS3Pair ncS3T12 ∩ ncS3A = {1} ∧
    ncS3T12 * ncS3Cycle = ncS3T23 ∧ ncS3Cycle * ncS3T12 = ncS3T13 ∧
    ncS3T12 * ncS3Cycle ≠ ncS3Cycle * ncS3T12 ∧
    ncConj ncS3T12 ncS3Cycle = ncS3Cycle⁻¹ ∧
    ncConj ncS3T12 ncS3Cycle * ncS3Cycle⁻¹ = ncS3Cycle ∧
    ncS3Cycle * ncS3T12⁻¹ * ncS3Cycle⁻¹ = ncS3T23 ∧
    ncS3Cycle ∈ ncS3A ∧ ncS3Cycle ∉ ncS3Pair ncS3T12 ∧
    ncS3Pair ncS3T12 ∩ univ = ncS3Pair ncS3T12 ∧
    ncConj ncS3T13 ncS3T12 ∉ ncS3Pair ncS3T12 := by decide

private def ncClosedFinsets {G : Type*} [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S

private abbrev ncInvariantCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :=
  ∀ g : G, S.image (ncConj g) = S

-- The non-normal subgroups, and why no pair of them gives a normal product.
theorem normalCalculusS3FailureMinimalityModels :
    ((ncClosedFinsets (G := NCS3)).filter ncInvariantCarrier) = {{1}, ncS3A, univ} ∧
    ((ncClosedFinsets (G := NCS3)).filter (fun h => ¬ ncInvariantCarrier h)) =
      {ncS3Pair ncS3T12, ncS3Pair ncS3T13, ncS3Pair ncS3T23} ∧
    (∀ H ∈ ncClosedFinsets (G := NCS3), ∀ K ∈ ncClosedFinsets (G := NCS3),
      H ⊆ K → ncInvariantCarrier K → (∀ g ∈ K, H.image (ncConj g) = H) → ncInvariantCarrier H) ∧
    (∀ H ∈ ncClosedFinsets (G := NCS3), ∀ K ∈ ncClosedFinsets (G := NCS3),
      ¬ ncInvariantCarrier H → ¬ ncInvariantCarrier K →
        if H = K then H * K = H else
          H ∩ K = {1} ∧ (H * K).card = 4 ∧ ¬ (H * K).card ∣ 6) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end

section

open Subgroup Finset
open scoped Pointwise

private structure NCAff8 where
  shift : ZMod 8
  scaled : Bool
  deriving DecidableEq

private def ncAff8Pair : NCAff8 ≃ (ZMod 8 × Bool) where
  toFun x := (x.shift, x.scaled)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype NCAff8 := Fintype.ofEquiv _ ncAff8Pair.symm

private def ncScale : Bool → ZMod 8
  | false => 1
  | true => 5

private instance : Group NCAff8 where
  one := ⟨0, false⟩
  mul x y := ⟨x.shift + ncScale x.scaled * y.shift, x.scaled.xor y.scaled⟩
  inv x := ⟨-(ncScale x.scaled * x.shift), x.scaled⟩
  one_mul := by
    rintro ⟨x, i⟩
    change NCAff8.mk (0 + 1 * x) (false.xor i) = _
    simp
  mul_one := by
    rintro ⟨x, i⟩
    change NCAff8.mk (x + ncScale i * 0) (i.xor false) = _
    simp
  mul_assoc := by
    rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩
    change NCAff8.mk ((a + ncScale i * b) + ncScale (i.xor j) * c) ((i.xor j).xor k) =
      NCAff8.mk (a + ncScale i * (b + ncScale j * c)) (i.xor (j.xor k))
    have step : ncScale (i.xor j) = ncScale i * ncScale j := by
      cases i <;> cases j <;> decide
    rw [step, Bool.xor_assoc]
    congr 1
    ring
  inv_mul_cancel := by
    rintro ⟨a, i⟩
    change NCAff8.mk (-(ncScale i * a) + ncScale i * a) (i.xor i) = ⟨0, false⟩
    simp

private def ncT (x : NCAff8) (t : ZMod 8) : ZMod 8 := ncScale x.scaled * t + x.shift

private theorem ncTmul (x y : NCAff8) (t : ZMod 8) : ncT (x * y) t = ncT x (ncT y t) := by
  have step : ncScale (x.scaled.xor y.scaled) = ncScale x.scaled * ncScale y.scaled := by
    cases x.scaled <;> cases y.scaled <;> decide
  unfold ncT
  change ncScale (x.scaled.xor y.scaled) * t + (x.shift + ncScale x.scaled * y.shift) =
    ncScale x.scaled * (ncScale y.scaled * t + y.shift) + x.shift
  rw [step]
  ring

private theorem ncTinjective : Function.Injective ncT := by
  intro x y he
  have zero := congrFun he 0
  have one := congrFun he 1
  simp [ncT] at zero one
  rcases x with ⟨u,i⟩
  rcases y with ⟨v,j⟩
  change u = v at zero
  subst v
  have signs : ncScale i = ncScale j := add_right_cancel one
  have bits : i = j := by
    cases i <;> cases j <;> first | rfl | exact False.elim ((by decide : (1 : ZMod 8) ≠ 5) signs) |
      exact False.elim ((by decide : (5 : ZMod 8) ≠ 1) signs)
  subst j
  rfl

private def ncAff8A : NCAff8 := ⟨1, false⟩
private def ncAff8B : NCAff8 := ⟨0, true⟩
private def ncAff8Rot (i : Fin 8) : NCAff8 := ncAff8A ^ i.val
private def ncAff8Ref (i : Fin 8) : NCAff8 := ncAff8Rot i * ncAff8B
private def ncAffConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹
private def ncAff8BF : Finset NCAff8 := {1, ncAff8B}
private def ncAff8BSub : Subgroup NCAff8 where
  carrier := ncAff8BF
  one_mem' := by decide
  mul_mem' := by
    intro x y hx hy
    exact (by decide : ∀ x ∈ ncAff8BF, ∀ y ∈ ncAff8BF, x * y ∈ ncAff8BF) x hx y hy
  inv_mem' := by
    intro x hx
    exact (by decide : ∀ x ∈ ncAff8BF, x⁻¹ ∈ ncAff8BF) x hx

-- The sixteen distinct functions, represented by coordinates in the actual
-- affine group and multiplied with the written right-to-left composition.
theorem normalCalculusModular16AffineDescription :
    Fintype.card NCAff8 = 16 ∧ Function.Injective ncT ∧
    (∀ x y t, ncT (x * y) t = ncT x (ncT y t)) ∧
    (∀ t, ncT ncAff8A t = t + 1 ∧ ncT ncAff8B t = 5 * t) ∧
    orderOf ncAff8A = 8 ∧ orderOf ncAff8B = 2 ∧
    ncAffConj ncAff8B ncAff8A = ncAff8A ^ 5 ∧
    (∀ x : NCAff8, ∃ i : Fin 8, x = ncAff8Rot i ∨ x = ncAff8Ref i) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have oa : orderOf ncAff8A = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  have ob : orderOf ncAff8B = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  exact ⟨by decide, ncTinjective, ncTmul, by decide, oa, ob, by decide, by decide⟩

private theorem ncAff8RotationConjugation (i : Fin 8) :
    ncAffConj ncAff8B (ncAff8Rot i) = (ncAff8Rot i) ^ 5 :=
  (by decide : ∀ i : Fin 8, ncAffConj ncAff8B (ncAff8Rot i) = (ncAff8Rot i) ^ 5) i

private theorem ncAff8ReflectionsTable :
    ∀ i : Fin 8,
      let u := ncAff8Ref i
      ncAffConj ncAff8B u = ncAff8A ^ (5 * i.val) * ncAff8B ∧
      u⁻¹ * ncAffConj ncAff8B u = ncAff8A ^ (4 * i.val) ∧
      u ^ 2 = ncAff8A ^ (6 * i.val) ∧
      (if i.val % 2 = 0 then ncAff8A ^ (4 * i.val) = 1 else
        ncAff8A ^ (4 * i.val) = ncAff8A ^ 4 ∧
        ncAff8A ^ (6 * i.val) ≠ 1 ∧ (ncAff8A ^ (6 * i.val)) ^ 2 = ncAff8A ^ 4) := by decide

private theorem ncAff8NormalizesAnySubgroup (X : Subgroup NCAff8) :
    ∀ x ∈ X, ncAffConj ncAff8B x ∈ X := by
  intro x hx
  obtain ⟨i, rfl | rfl⟩ := normalCalculusModular16AffineDescription.2.2.2.2.2.2.2 x
  · rw [ncAff8RotationConjugation]
    exact X.pow_mem hx 5
  · have step := (ncAff8ReflectionsTable i).2
    have inside : ncAff8A ^ (4 * i.val) ∈ X := by
      by_cases even : i.val % 2 = 0
      · rw [ite_eq_left even] at step
        exact step.2.2.symm ▸ X.one_mem
      · rw [ite_eq_right even] at step
        have sq : ncAff8A ^ (6 * i.val) ∈ X := step.2.1 ▸ X.pow_mem hx 2
        rw [step.2.2.1, ← step.2.2.2.2]
        exact X.pow_mem sq 2
    have overlap : (ncAff8Ref i)⁻¹ * ncAffConj ncAff8B (ncAff8Ref i) ∈ X :=
      step.1.symm ▸ inside
    simpa only [mul_inv_cancel_left] using X.mul_mem hx overlap

private theorem ncAff8ReflectionHasOrderTwo : ncAff8B * ncAff8B = 1 := by decide

-- This is exactly the coset argument from the lesson. Outside the subgroup
-- the two cosets are disjoint from X, so equality of their unions is
-- equivalent to equality of those cosets.
private theorem ncTwoElementProductsIff {G : Type*} [Group G] (h : G) (X : Subgroup G)
    (out : h ∉ X) :
    ({1,h} : Set G) * (X : Set G) = (X : Set G) * {1,h} ↔
      (h • (X : Set G)) = MulOpposite.op h • (X : Set G) := by
  have pair : ({1,h} : Set G) = {1} ∪ {h} := by ext x; simp [or_comm]
  have left : ({1,h} : Set G) * (X : Set G) = (X : Set G) ∪ h • (X : Set G) := by
    rw [pair, Set.union_mul, Set.singleton_one, one_mul, Set.singleton_mul]
    rfl
  have right : (X : Set G) * ({1,h} : Set G) = (X : Set G) ∪ MulOpposite.op h • (X : Set G) := by
    rw [pair, Set.mul_union, Set.singleton_one, mul_one, Set.mul_singleton]
    rfl
  have dl : Disjoint (h • (X : Set G)) (X : Set G) := by
    apply Set.disjoint_left.mpr
    intro x hleft mem
    obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hleft
    apply out
    have m : (h * a) * a⁻¹ ∈ X := X.mul_mem mem (X.inv_mem ha)
    simpa only [mul_inv_cancel_right] using m
  have dr : Disjoint (MulOpposite.op h • (X : Set G)) (X : Set G) := by
    apply Set.disjoint_left.mpr
    intro x hright mem
    obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hright
    apply out
    have m : a⁻¹ * (a * h) ∈ X := X.mul_mem (X.inv_mem ha) mem
    simpa only [inv_mul_cancel_left] using m
  rw [left, right]
  refine ⟨?_, fun eq => congrArg ((X : Set G) ∪ ·) eq⟩
  intro eq
  ext x
  constructor
  · intro hx
    have mem : x ∈ (X : Set G) ∪ MulOpposite.op h • (X : Set G) := eq ▸ Or.inr hx
    exact mem.resolve_left (Set.disjoint_left.mp dl hx)
  · intro hx
    have mem : x ∈ (X : Set G) ∪ h • (X : Set G) := eq.symm ▸ Or.inr hx
    exact mem.resolve_left (Set.disjoint_left.mp dr hx)

-- grp.cosets.false-permutable-is-normal. Use b's square and the translated
-- coset computations to prove permutability, then conjugate by a to refute normality.
theorem normalCalculusPermutableNotNormal :
    (∀ X : Subgroup NCAff8, (ncAff8BSub : Set NCAff8) * (X : Set NCAff8) =
      (X : Set NCAff8) * (ncAff8BSub : Set NCAff8)) ∧ ¬ ncAff8BSub.Normal ∧
      ncAffConj ncAff8A ncAff8B = ncAff8A ^ 4 * ncAff8B ∧
      ncAff8BF.image (ncAff8A * ·) ≠ ncAff8BF.image (· * ncAff8A) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro X
    have exactB : (ncAff8BSub : Set NCAff8) = {1,ncAff8B} := by
      ext x
      change x ∈ ncAff8BF ↔ x ∈ ({1,ncAff8B} : Set NCAff8)
      simp [ncAff8BF]
    by_cases contain : ncAff8B ∈ X
    · have absorbed : (ncAff8BSub : Set NCAff8) ⊆ X := by
        intro x hx
        rw [exactB] at hx
        rcases Set.mem_insert_iff.mp hx with rfl | he
        · exact X.one_mem
        · exact (Set.mem_singleton_iff.mp he).symm ▸ contain
      have right : (ncAff8BSub : Set NCAff8) * (X : Set NCAff8) = X := by
        ext x
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact X.mul_mem (absorbed ha) hb
        · intro hx
          exact ⟨1, ncAff8BSub.one_mem, x, hx, one_mul x⟩
      have left : (X : Set NCAff8) * (ncAff8BSub : Set NCAff8) = X := by
        ext x
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact X.mul_mem ha (absorbed hb)
        · intro hx
          exact ⟨x, hx, 1, ncAff8BSub.one_mem, mul_one x⟩
      rw [left, right]
    · rw [exactB]
      apply (ncTwoElementProductsIff ncAff8B X contain).mpr
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
        refine Set.mem_smul_set.mpr
          ⟨ncAffConj ncAff8B y, ncAff8NormalizesAnySubgroup X y hy, ?_⟩
        show ncAffConj ncAff8B y * ncAff8B = ncAff8B * y
        unfold ncAffConj
        group
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
        refine Set.mem_smul_set.mpr
          ⟨ncAffConj ncAff8B y, ncAff8NormalizesAnySubgroup X y hy, ?_⟩
        show ncAff8B * ncAffConj ncAff8B y = y * ncAff8B
        have inv : ncAff8B⁻¹ = ncAff8B := inv_eq_of_mul_eq_one_right ncAff8ReflectionHasOrderTwo
        rw [ncAffConj, inv, ← mul_assoc, ← mul_assoc, ncAff8ReflectionHasOrderTwo, one_mul]
  · intro h
    have b : ncAff8B ∈ ncAff8BSub := (by decide : ncAff8B ∈ ncAff8BF)
    exact (by decide : ncAffConj ncAff8A ncAff8B ∉ ncAff8BF) (h.conj_mem ncAff8B b ncAff8A)

end

section

open Subgroup Finset
open scoped Pointwise

-- grp.cosets.eg-element-of-order-fifteen, the two brackets give a commutator
-- of order dividing both three and five, then the commuting coprime order formula.
theorem normalCalculusNormalOrdersThreeFive {G : Type*} [Group G]
    (P Q : Subgroup G) (p : P.Normal) (q : Q.Normal)
    (hP : Nat.card P = 3) (hQ : Nat.card Q = 5)
    (a b : G) (ha : a ∈ P) (hb : b ∈ Q) (an : a ≠ 1) (bn : b ≠ 1) :
    orderOf (a * b) = 15 := by
  let c := a * b * a⁻¹ * b⁻¹
  have cq : c ∈ Q := Q.mul_mem (q.conj_mem b hb a) (Q.inv_mem hb)
  have cp : c ∈ P := by
    have e : c = a * (b * a⁻¹ * b⁻¹) := by dsimp [c]; group
    rw [e]
    exact P.mul_mem ha (p.conj_mem a⁻¹ (P.inv_mem ha) b)
  have c3 : orderOf c ∣ 3 := hP ▸ P.orderOf_dvd_natCard cp
  have c5 : orderOf c ∣ 5 := hQ ▸ Q.orderOf_dvd_natCard cq
  have c1 : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd c3 c5))
  have commute : Commute a b := by
    change a * b = b * a
    calc
      a * b = c * b * a := by dsimp [c]; group
      _ = b * a := by rw [c1, one_mul]
  have ord (x : G) (r : ℕ) (prime : r.Prime) (d : orderOf x ∣ r) (ne : x ≠ 1) :
      orderOf x = r := ((Nat.dvd_prime prime).mp d).resolve_left (fun e => ne (orderOf_eq_one_iff.mp e))
  have a3 := ord a 3 (by decide) (hP ▸ P.orderOf_dvd_natCard ha) an
  have b5 := ord b 5 (by decide) (hQ ▸ Q.orderOf_dvd_natCard hb) bn
  rw [commute.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [a3, b5]; decide), a3, b5]

private abbrev NCS8 := Equiv.Perm (Fin 8)
private def ncEightA : NCS8 := Equiv.swap 0 1 * Equiv.swap 1 2
private def ncEightB : NCS8 := Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 7
private def ncEightC : NCS8 := Equiv.swap 3 7 * Equiv.swap 4 6
private def ncEightGenerators : Finset NCS8 := {ncEightA, ncEightB, ncEightC}
private def ncEightP : Finset NCS8 := (range 3).image (ncEightA ^ ·)
private def ncEightQ : Finset NCS8 := (range 5).image (ncEightB ^ ·)
private def ncEightR : Finset NCS8 := (range 2).image (ncEightC ^ ·)

private theorem ncEightZpowersCarrier (x : NCS8) (m : ℕ) (pow : orderOf x = m) (pos : 0 < m) :
    (zpowers x : Set NCS8) = ((range m).image (x ^ ·) : Finset NCS8) := by
  ext y
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (pow.symm ▸ pos)
  have eq := finite.mem_zpowers_iff_mem_range_orderOf (y := y)
  rw [pow] at eq
  exact eq

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem normalCalculusOrderThirtyExample :
    Nat.card (closure (ncEightGenerators : Set NCS8)) = 30 ∧
    Commute ncEightA ncEightC ∧ ncConj ncEightC ncEightB = ncEightB⁻¹ ∧
    ncEightB * ncEightC ≠ ncEightC * ncEightB ∧
    ((zpowers ncEightA).subgroupOf (closure (ncEightGenerators : Set NCS8))).Normal ∧
    ((zpowers ncEightB).subgroupOf (closure (ncEightGenerators : Set NCS8))).Normal ∧
    orderOf (ncEightA * ncEightB) = 15 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have oa : orderOf ncEightA = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have ob : orderOf ncEightB = 5 := orderOf_eq_prime (p := 5) (by decide) (by decide)
  have oc : orderOf ncEightC = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  let P := zpowers ncEightA
  let Q := zpowers ncEightB
  let R := zpowers ncEightC
  let G := closure (ncEightGenerators : Set NCS8)
  have pc : (P : Set NCS8) = ncEightP := ncEightZpowersCarrier _ _ oa (by decide)
  have qc : (Q : Set NCS8) = ncEightQ := ncEightZpowersCarrier _ _ ob (by decide)
  have rc : (R : Set NCS8) = ncEightR := ncEightZpowersCarrier _ _ oc (by decide)
  have mp : ncEightA ∈ G := subset_closure (by decide : ncEightA ∈ ncEightGenerators)
  have mq : ncEightB ∈ G := subset_closure (by decide : ncEightB ∈ ncEightGenerators)
  have mr : ncEightC ∈ G := subset_closure (by decide : ncEightC ∈ ncEightGenerators)
  have Psub : P ≤ G := zpowers_le.mpr mp
  have Qsub : Q ≤ G := zpowers_le.mpr mq
  have Rsub : R ≤ G := zpowers_le.mpr mr
  have span : G = (P ⊔ Q) ⊔ R := by
    refine le_antisymm ?_ (sup_le (sup_le Psub Qsub) Rsub)
    change closure (ncEightGenerators : Set NCS8) ≤ (P ⊔ Q) ⊔ R
    rw [Subgroup.closure_le]
    intro x hx
    change x ∈ ncEightGenerators at hx
    simp only [ncEightGenerators, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (show P ≤ (P ⊔ Q) ⊔ R from le_sup_left.trans le_sup_left) (mem_zpowers _)
    · exact (show Q ≤ (P ⊔ Q) ⊔ R from le_sup_right.trans le_sup_left) (mem_zpowers _)
    · exact (show R ≤ (P ⊔ Q) ⊔ R from le_sup_right) (mem_zpowers _)
  have tests (S : Finset NCS8) (H : Subgroup NCS8) (carrier : (H : Set NCS8) = S)
      (a : S.image (ncConj ncEightA) = S) (b : S.image (ncConj ncEightB) = S)
      (c : S.image (ncConj ncEightC) = S) : G ≤ normalizer H := by
    change closure (ncEightGenerators : Set NCS8) ≤ normalizer H
    rw [Subgroup.closure_le]
    intro g hg
    apply mem_normalizer_iff_conj_image_eq.mpr
    rw [carrier, ← Finset.coe_image]
    change g ∈ ncEightGenerators at hg
    simp only [ncEightGenerators, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact congrArg (fun T : Finset NCS8 => (T : Set NCS8)) a
    · exact congrArg (fun T : Finset NCS8 => (T : Set NCS8)) b
    · exact congrArg (fun T : Finset NCS8 => (T : Set NCS8)) c
  have pn : G ≤ normalizer P := tests ncEightP P pc (by decide) (by decide) (by decide)
  have qn : G ≤ normalizer Q := tests ncEightQ Q qc (by decide) (by decide) (by decide)
  have rnorm : R ≤ normalizer (↑(P ⊔ Q : Subgroup NCS8) : Set NCS8) := by
    intro g hg
    apply mem_normalizer_iff_map_conj_eq.mpr
    have ep := mem_normalizer_iff_map_conj_eq.mp (pn (Rsub hg))
    have eq := mem_normalizer_iff_map_conj_eq.mp (qn (Rsub hg))
    rw [Subgroup.map_sup, ep, eq]
  have product : (G : Set NCS8) = (ncEightP * ncEightQ * ncEightR : Finset NCS8) := by
    rw [span, coe_mul_of_right_le_normalizer_left _ _ rnorm,
      coe_mul_of_right_le_normalizer_left _ _ (Qsub.trans pn), pc, qc, rc]
    simp only [Finset.coe_mul]
  have modelCard : Nat.card G = 30 := by
    change Nat.card ↥(G : Set NCS8) = 30
    rw [product]
    exact (Nat.card_eq_finsetCard (ncEightP * ncEightQ * ncEightR)).trans
      (by decide : (ncEightP * ncEightQ * ncEightR).card = 30)
  have co : Commute ncEightA ncEightB := (by decide : ncEightA * ncEightB = ncEightB * ncEightA)
  exact ⟨modelCard, (by decide : ncEightA * ncEightC = ncEightC * ncEightA), by decide, by decide,
    (normal_subgroupOf_iff_le_normalizer Psub).mpr pn, (normal_subgroupOf_iff_le_normalizer Qsub).mpr qn,
    by rw [co.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; decide), oa, ob]⟩

end

section

open scoped Pointwise

open Subgroup
open Arche.Lessons.Cosets.SubgroupProducts

private def exerciseNCSubgroup {M : Type*} [Group M] (S : Finset M) (one : 1 ∈ S)
    (divmem : ∀ a b, a ∈ S → b ∈ S → a * b⁻¹ ∈ S) : Subgroup M :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun a ha b hb => divmem a b ha hb)

private theorem exerciseNCCard {M : Type*} [Group M] (S : Finset M) (one divmem) :
    Nat.card (exerciseNCSubgroup S one divmem) = S.card := by
  change Nat.card S = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem exerciseNCNormal {M : Type*} [Group M] (S : Finset M) (one divmem)
    (closed : ∀ a g, a ∈ S → g * a * g⁻¹ ∈ S) : (exerciseNCSubgroup S one divmem).Normal :=
  ⟨fun a ha g => closed a g ha⟩

private theorem exerciseNCCardInter {M : Type*} [Group M] [DecidableEq M] (S T : Finset M)
    (s1 sdiv t1 tdiv) :
    Nat.card (exerciseNCSubgroup S s1 sdiv ⊓ exerciseNCSubgroup T t1 tdiv : Subgroup M) =
      (S ∩ T).card := by
  change Nat.card {x : M // x ∈ S ∧ x ∈ T} = _
  let f : {x : M // x ∈ S ∧ x ∈ T} ≃ ↥(S ∩ T : Finset M) :=
    { toFun := fun x => ⟨x.val, Finset.mem_inter.mpr x.property⟩
      invFun := fun x => ⟨x.val, Finset.mem_inter.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem exercise01CountAndIdentify {M : Type*} [Group M] [Finite M]
    (H N target : Subgroup M) [N.Normal]
    (contain : H ⊔ N ≤ target)
    (count : Nat.card H * Nat.card N / Nat.card (H ⊓ N : Subgroup M) = Nat.card target) :
    ((H : Set M) * (N : Set M)).ncard = Nat.card target ∧
      (H : Set M) * (N : Set M) = (target : Set M) := by
  have c := (productCountByMultiplicationFibres H N).2.trans count
  have left : (↑(H ⊔ N) : Set M) = (H : Set M) * (N : Set M) := Subgroup.mul_normal H N
  refine ⟨c, ?_⟩
  rw [← left]
  have equal : Nat.card (H ⊔ N : Subgroup M) = Nat.card target := by
    change (↑(H ⊔ N) : Set M).ncard = _
    rw [left]
    exact c
  rw [Subgroup.eq_of_le_of_card_ge contain equal.ge]

private abbrev ExerciseNCS4 := Equiv.Perm (Fin 4)
private abbrev exerciseNCa : ExerciseNCS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev exerciseNCb : ExerciseNCS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private abbrev exerciseNCc : ExerciseNCS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private abbrev exerciseNCtriple : ExerciseNCS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev exerciseNCcycle : ExerciseNCS4 := exerciseNCtriple * Equiv.swap 2 3
private def exerciseNCKleinCarrier : Finset ExerciseNCS4 := {1, exerciseNCa, exerciseNCb, exerciseNCc}
private def exerciseNCCyclicThree : Finset ExerciseNCS4 := {1, exerciseNCtriple, exerciseNCtriple⁻¹}
private def exerciseNCCyclicFour : Finset ExerciseNCS4 := {1, exerciseNCcycle, exerciseNCb, exerciseNCcycle⁻¹}
private def exerciseNCA4Carrier : Finset ExerciseNCS4 := Finset.univ.filter (fun σ => σ.sign = 1)
private def exerciseNCPointCarrier : Finset ExerciseNCS4 := Finset.univ.filter (fun σ => σ 3 = 3)
private def exerciseNCKlein : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCKleinCarrier (by decide) (by decide)
private def exerciseNCA4 : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCA4Carrier (by decide) (by decide)
private def exerciseNCS4C3 : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCCyclicThree (by decide) (by decide)
private def exerciseNCS4C4 : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCCyclicFour (by decide) (by decide)
private def exerciseNCPoint : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCPointCarrier (by decide) (by decide)

private abbrev ExerciseNCD6 := DihedralGroup 6
private def exerciseNCD6Even : Finset ExerciseNCD6 := {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.r 4}
private def exerciseNCD6Half : Finset ExerciseNCD6 := {DihedralGroup.r 0, DihedralGroup.r 3}
private def exerciseNCD6Klein : Finset ExerciseNCD6 :=
  {DihedralGroup.r 0, DihedralGroup.r 3, DihedralGroup.sr 0, DihedralGroup.sr 3}
private def exerciseNCD6H : Subgroup ExerciseNCD6 := exerciseNCSubgroup exerciseNCD6Klein (by decide) (by decide)
private def exerciseNCD6N : Subgroup ExerciseNCD6 := exerciseNCSubgroup exerciseNCD6Even (by decide) (by decide)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise01AllFourNormalProducts :
    Nat.card (exerciseNCS4C3 ⊓ exerciseNCKlein : Subgroup ExerciseNCS4) = 1 ∧
    ((exerciseNCS4C3 : Set ExerciseNCS4) * (exerciseNCKlein : Set ExerciseNCS4)).ncard = 12 ∧
    (exerciseNCS4C3 : Set ExerciseNCS4) * (exerciseNCKlein : Set ExerciseNCS4) = exerciseNCA4 ∧
    Nat.card (exerciseNCD6H ⊓ exerciseNCD6N : Subgroup ExerciseNCD6) = 1 ∧
    ((exerciseNCD6H : Set ExerciseNCD6) * (exerciseNCD6N : Set ExerciseNCD6)).ncard = 12 ∧
    (exerciseNCD6H : Set ExerciseNCD6) * (exerciseNCD6N : Set ExerciseNCD6) = Set.univ ∧
    Nat.card (exerciseNCS4C4 ⊓ exerciseNCA4 : Subgroup ExerciseNCS4) = 2 ∧
    ((exerciseNCS4C4 : Set ExerciseNCS4) * (exerciseNCA4 : Set ExerciseNCS4)).ncard = 24 ∧
    (exerciseNCS4C4 : Set ExerciseNCS4) * (exerciseNCA4 : Set ExerciseNCS4) = Set.univ ∧
    Nat.card (exerciseNCPoint ⊓ exerciseNCKlein : Subgroup ExerciseNCS4) = 1 ∧
    ((exerciseNCPoint : Set ExerciseNCS4) * (exerciseNCKlein : Set ExerciseNCS4)).ncard = 24 ∧
    (exerciseNCPoint : Set ExerciseNCS4) * (exerciseNCKlein : Set ExerciseNCS4) = Set.univ := by
  have k : Nat.card exerciseNCKlein = 4 := (exerciseNCCard _ _ _).trans (by decide)
  have a : Nat.card exerciseNCA4 = 12 := (exerciseNCCard _ _ _).trans (by decide)
  have c3 : Nat.card exerciseNCS4C3 = 3 := (exerciseNCCard _ _ _).trans (by decide)
  have c4 : Nat.card exerciseNCS4C4 = 4 := (exerciseNCCard _ _ _).trans (by decide)
  have st : Nat.card exerciseNCPoint = 6 := (exerciseNCCard _ _ _).trans (by decide)
  have dH : Nat.card exerciseNCD6H = 4 := (exerciseNCCard _ _ _).trans (by decide)
  have dN : Nat.card exerciseNCD6N = 3 := (exerciseNCCard _ _ _).trans (by decide)
  have i1 : Nat.card (exerciseNCS4C3 ⊓ exerciseNCKlein : Subgroup ExerciseNCS4) = 1 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have i2 : Nat.card (exerciseNCD6H ⊓ exerciseNCD6N : Subgroup ExerciseNCD6) = 1 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have i3 : Nat.card (exerciseNCS4C4 ⊓ exerciseNCA4 : Subgroup ExerciseNCS4) = 2 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have i4 : Nat.card (exerciseNCPoint ⊓ exerciseNCKlein : Subgroup ExerciseNCS4) = 1 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have s4 : Nat.card (⊤ : Subgroup ExerciseNCS4) = 24 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  have d6 : Nat.card (⊤ : Subgroup ExerciseNCD6) = 12 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  let : exerciseNCKlein.Normal := exerciseNCNormal _ _ _ (by decide)
  let : exerciseNCA4.Normal := exerciseNCNormal _ _ _ (by decide)
  let : exerciseNCD6N.Normal := exerciseNCNormal _ _ _ (by decide)
  have ca := exercise01CountAndIdentify exerciseNCS4C3 exerciseNCKlein exerciseNCA4
    (sup_le (by exact (by decide : exerciseNCCyclicThree ⊆ exerciseNCA4Carrier))
      (by exact (by decide : exerciseNCKleinCarrier ⊆ exerciseNCA4Carrier)))
    (by rw [c3, k, i1, a])
  have cb := exercise01CountAndIdentify exerciseNCD6H exerciseNCD6N ⊤ le_top (by rw [dH, dN, i2, d6])
  have cc := exercise01CountAndIdentify exerciseNCS4C4 exerciseNCA4 ⊤ le_top (by rw [c4, a, i3, s4])
  have cd := exercise01CountAndIdentify exerciseNCPoint exerciseNCKlein ⊤ le_top (by rw [st, k, i4, s4])
  exact ⟨i1, ca.1.trans a, ca.2, i2, cb.1.trans d6, cb.2, i3, cc.1.trans s4, cc.2,
    i4, cd.1.trans s4, cd.2⟩

private def exercise03Rot : Finset ExerciseNCD6 := Finset.univ.image DihedralGroup.r
private def exercise03P : Finset ExerciseNCD6 :=
  exerciseNCD6Even ∪ {DihedralGroup.sr 0, DihedralGroup.sr 2, DihedralGroup.sr 4}
private def exercise03P' : Finset ExerciseNCD6 :=
  exerciseNCD6Even ∪ {DihedralGroup.sr 1, DihedralGroup.sr 3, DihedralGroup.sr 5}
private def exercise03Lattice : Fin 7 → Finset ExerciseNCD6 :=
  ![{1}, exerciseNCD6Half, exerciseNCD6Even, exercise03Rot, exercise03P, exercise03P', Finset.univ]

theorem exercise03DihedralSixExactInclusions :
    List.ofFn (fun i => (exercise03Lattice i).card) = [1, 2, 3, 6, 6, 6, 12] ∧
      (∀ i j : Fin 7, exercise03Lattice i ⊆ exercise03Lattice j ↔ i = j ∨ i = 0 ∨ j = 6 ∨
        (i = 1 ∧ j = 3) ∨ (i = 2 ∧ (j = 3 ∨ j = 4 ∨ j = 5))) := by
  exact ⟨by decide, by decide⟩

theorem exercise03DihedralSixMeetsAndProducts :
    exerciseNCD6Half ∩ exercise03P = {1} ∧
    exerciseNCD6Even * exerciseNCD6Half = exercise03Rot ∧
    exercise03Rot ∩ exercise03P = exerciseNCD6Even ∧
    exercise03Rot ∩ exercise03P' = exerciseNCD6Even ∧
    exercise03P ∩ exercise03P' = exerciseNCD6Even ∧
    exercise03P * exercise03P' = Finset.univ ∧
    exerciseNCD6Even * (exerciseNCD6Half ∩ exercise03P) = exerciseNCD6Even ∧
    (exerciseNCD6Even * exerciseNCD6Half) ∩ exercise03P = exerciseNCD6Even ∧
    exercise03Rot ∩ (exercise03P * exercise03P') ≠
      (exercise03Rot ∩ exercise03P) * (exercise03Rot ∩ exercise03P') := by
  decide

private abbrev ExerciseNCD4 := DihedralGroup 4
private abbrev exerciseNCD4r : ExerciseNCD4 := DihedralGroup.r 1
private abbrev exerciseNCD4s : ExerciseNCD4 := DihedralGroup.sr 0
private abbrev exerciseNCD4s' : ExerciseNCD4 := DihedralGroup.sr 2
private def exerciseNCD4NCarrier : Finset ExerciseNCD4 := {1, DihedralGroup.r 2, exerciseNCD4s, exerciseNCD4s'}
private def exerciseNCD4KCarrier : Finset ExerciseNCD4 := {1, exerciseNCD4s}
private def exerciseNCD4K'Carrier : Finset ExerciseNCD4 := {1, exerciseNCD4s'}
private def exerciseNCD4N : Subgroup ExerciseNCD4 := exerciseNCSubgroup exerciseNCD4NCarrier (by decide) (by decide)
private def exerciseNCD4K : Subgroup ExerciseNCD4 := exerciseNCSubgroup exerciseNCD4KCarrier (by decide) (by decide)
private def exerciseNCD4K' : Subgroup ExerciseNCD4 := exerciseNCSubgroup exerciseNCD4K'Carrier (by decide) (by decide)

-- The ambient class can meet N in more than one class of N.
theorem exercise05DifferentAmbientConjugacyClasses :
    (Finset.univ : Finset ExerciseNCD4).image (fun g => g * exerciseNCD4s * g⁻¹) =
      {exerciseNCD4s, exerciseNCD4s'} ∧
    exerciseNCD4NCarrier.image (fun g => g * exerciseNCD4s * g⁻¹) = {exerciseNCD4s} ∧
    exerciseNCD4r * exerciseNCD4s * exerciseNCD4r⁻¹ = exerciseNCD4s' ∧
    exerciseNCD4s' ∈ exerciseNCD4NCarrier ∧ exerciseNCD4s' ∉ exerciseNCD4KCarrier := by
  decide

theorem exercise02NonnormalFactorsInDihedralFour :
    exerciseNCD4N.Normal ∧ (exerciseNCD4K.subgroupOf exerciseNCD4N).Normal ∧
      ¬ exerciseNCD4K.Normal ∧ ¬ exerciseNCD4K'.Normal ∧
      (exerciseNCD4K : Set ExerciseNCD4) * (exerciseNCD4K' : Set ExerciseNCD4) = exerciseNCD4N := by
  have nNormal : exerciseNCD4N.Normal := exerciseNCNormal _ _ _ (by decide)
  refine ⟨nNormal, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro a ha g
    exact (by decide : ∀ a g : ExerciseNCD4, a ∈ exerciseNCD4KCarrier →
      g ∈ exerciseNCD4NCarrier → g * a * g⁻¹ ∈ exerciseNCD4KCarrier) a.val g.val ha g.property
  · intro normal
    exact (by decide : exerciseNCD4r * exerciseNCD4s * exerciseNCD4r⁻¹ ∉ exerciseNCD4KCarrier)
      (normal.conj_mem exerciseNCD4s (by change exerciseNCD4s ∈ exerciseNCD4KCarrier; decide) exerciseNCD4r)
  · intro normal
    exact (by decide : exerciseNCD4r * exerciseNCD4s' * exerciseNCD4r⁻¹ ∉ exerciseNCD4K'Carrier)
      (normal.conj_mem exerciseNCD4s' (by change exerciseNCD4s' ∈ exerciseNCD4K'Carrier; decide) exerciseNCD4r)
  · change (exerciseNCD4KCarrier : Set ExerciseNCD4) * (exerciseNCD4K'Carrier : Set ExerciseNCD4) =
      exerciseNCD4NCarrier
    rw [← Finset.coe_mul, show exerciseNCD4KCarrier * exerciseNCD4K'Carrier = exerciseNCD4NCarrier by decide]

-- x.grp.cosets.normal-calculus.02(b,d), conjugate inside the two subgroups.
theorem exercise02RestrictConjugators {G : Type*} [Group G] (H N : Subgroup G) (normal : N.Normal) :
    (N.subgroupOf H).Normal ∧ ((H ⊓ N).subgroupOf H).Normal := by
  refine ⟨⟨fun x hx h => normal.conj_mem x.val hx h.val⟩, ⟨fun x hx h => ?_⟩⟩
  exact ⟨(h * x * h⁻¹).property, normal.conj_mem x.val hx.2 h.val⟩

private abbrev ExerciseNCS3 := Equiv.Perm (Fin 3)
private abbrev exerciseNCS3t : ExerciseNCS3 := Equiv.swap 0 1
private def exerciseNCS3HCarrier : Finset ExerciseNCS3 := {1, exerciseNCS3t}
private def exerciseNCS3H : Subgroup ExerciseNCS3 :=
  exerciseNCSubgroup exerciseNCS3HCarrier (by decide) (by decide)

theorem exercise02IntersectionWithWholeGroup :
    exerciseNCS3H ⊓ ⊤ = exerciseNCS3H ∧ ¬ (exerciseNCS3H ⊓ ⊤).Normal := by
  refine ⟨inf_top_eq _, ?_⟩
  rw [inf_top_eq]
  intro normal
  exact (by decide : Equiv.swap (0 : Fin 3) 2 * exerciseNCS3t * (Equiv.swap 0 2)⁻¹ ∉ exerciseNCS3HCarrier)
    (normal.conj_mem exerciseNCS3t (by change exerciseNCS3t ∈ exerciseNCS3HCarrier; decide) (Equiv.swap 0 2))

private def exerciseNCS4TCarrier : Finset ExerciseNCS4 := {1, Equiv.swap 0 1}
private def exerciseNCS4T : Subgroup ExerciseNCS4 := exerciseNCSubgroup exerciseNCS4TCarrier (by decide) (by decide)
private abbrev exerciseNCS4rho : ExerciseNCS4 := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

theorem exercise02ReflectionNonnormalInsideProduct :
    exerciseNCS4rho ∈ exerciseNCS4T ⊔ exerciseNCKlein ∧
    exerciseNCS4rho * Equiv.swap 0 1 * exerciseNCS4rho⁻¹ = Equiv.swap 2 3 ∧
    ¬ (exerciseNCS4T.subgroupOf (exerciseNCS4T ⊔ exerciseNCKlein)).Normal := by
  let : exerciseNCKlein.Normal := exerciseNCNormal _ _ _ (by decide)
  have mem : exerciseNCS4rho ∈ exerciseNCS4T ⊔ exerciseNCKlein := by
    rw [← SetLike.mem_coe, Subgroup.mul_normal]
    change exerciseNCS4rho ∈ (exerciseNCS4TCarrier : Set ExerciseNCS4) * (exerciseNCKleinCarrier : Set ExerciseNCS4)
    rw [← Finset.coe_mul]
    exact (by decide : exerciseNCS4rho ∈ exerciseNCS4TCarrier * exerciseNCKleinCarrier)
  have conjugate : exerciseNCS4rho * Equiv.swap 0 1 * exerciseNCS4rho⁻¹ = Equiv.swap 2 3 := by decide
  refine ⟨mem, conjugate, ?_⟩
  intro normal
  have t : Equiv.swap (0 : Fin 4) 1 ∈ exerciseNCS4T := by
    change Equiv.swap (0 : Fin 4) 1 ∈ exerciseNCS4TCarrier
    decide
  let a : ↥(exerciseNCS4T ⊔ exerciseNCKlein : Subgroup ExerciseNCS4) := ⟨Equiv.swap 0 1, (show exerciseNCS4T ≤ exerciseNCS4T ⊔ exerciseNCKlein from le_sup_left) t⟩
  have ha : a ∈ exerciseNCS4T.subgroupOf (exerciseNCS4T ⊔ exerciseNCKlein) := t
  have bad := normal.conj_mem a ha ⟨exerciseNCS4rho, mem⟩
  change exerciseNCS4rho * Equiv.swap 0 1 * exerciseNCS4rho⁻¹ ∈ exerciseNCS4TCarrier at bad
  rw [conjugate] at bad
  exact (by decide : Equiv.swap (2 : Fin 4) 3 ∉ exerciseNCS4TCarrier) bad

-- x.grp.cosets.normal-calculus.06(b), the eight enumerated products occupy six distinct permutations.
theorem exercise06NonpermutingProductsCounterexample :
    let T₁ : Finset ExerciseNCS3 := {1, Equiv.swap 0 1}
    let T₂ : Finset ExerciseNCS3 := {1, Equiv.swap 0 2}
    let T₃ : Finset ExerciseNCS3 := {1, Equiv.swap 1 2}
    (T₁ * T₂).card = 4 ∧ T₁ * T₂ * T₃ = Finset.univ ∧
      ¬ (T₁ * T₂ * T₃).card ∣ T₁.card * T₂.card * T₃.card := by
  decide


private def exercise04Generator (i : Fin 3) : ExerciseNCS4 := ![exerciseNCa, exerciseNCb, exerciseNCc] i
private def exercise04LineCarrier (i : Fin 3) : Finset ExerciseNCS4 := {1, exercise04Generator i}
private def exercise04Line (i : Fin 3) : Subgroup ExerciseNCS4 :=
  exerciseNCSubgroup (exercise04LineCarrier i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private theorem exercise04KleinCarrierCandidates :
    ∀ T : ↥exerciseNCKleinCarrier.powerset, (1 : ExerciseNCS4) ∈ T.val → T.val * T.val ⊆ T.val →
      T.val = {1} ∨ T.val = exerciseNCKleinCarrier ∨ ∃ i : Fin 3, T.val = exercise04LineCarrier i := by
  decide

private theorem exercise04AllKleinSubgroups (K : Subgroup ExerciseNCS4) (inside : K ≤ exerciseNCKlein) :
    K = ⊥ ∨ K = exerciseNCKlein ∨ ∃ i : Fin 3, K = exercise04Line i := by
  classical
  let S := (Set.toFinite (K : Set ExerciseNCS4)).toFinset
  have rep : (K : Set ExerciseNCS4) = S := by simp [S]
  have sub : S ∈ exerciseNCKleinCarrier.powerset := by
    apply Finset.mem_powerset.mpr
    intro x hx
    apply inside
    change x ∈ (K : Set ExerciseNCS4)
    rw [rep]
    exact hx
  have one : 1 ∈ S := Finset.mem_coe.mp (rep ▸ K.one_mem)
  have closed : S * S ⊆ S := by
    intro x hx
    rw [← Finset.mem_coe, Finset.coe_mul, ← rep] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Finset.mem_coe.mp (rep ▸ K.mul_mem ha hb)
  rcases exercise04KleinCarrierCandidates ⟨S, sub⟩ one closed with e | e | ⟨i, e⟩
  · left
    change S = {1} at e
    apply SetLike.coe_injective
    rw [rep, e]
    simp
  · right; left
    exact SetLike.coe_injective (rep.trans (congrArg (fun T : Finset ExerciseNCS4 => (T : Set ExerciseNCS4)) e))
  · right; right
    exact ⟨i, SetLike.coe_injective (rep.trans (congrArg (fun T : Finset ExerciseNCS4 => (T : Set ExerciseNCS4)) e))⟩

private theorem exercise04LineInKlein (i : Fin 3) : exercise04Line i ≤ exerciseNCKlein := by
  change exercise04LineCarrier i ⊆ exerciseNCKleinCarrier
  fin_cases i <;> decide

private theorem exercise04LineNormalInKlein (i : Fin 3) :
    ((exercise04Line i).subgroupOf exerciseNCKlein).Normal := by
  constructor
  intro x hx g
  have commute : ∀ a b : ExerciseNCS4, a ∈ exerciseNCKleinCarrier → b ∈ exerciseNCKleinCarrier →
      a * b = b * a := by decide
  have xK : x.val ∈ exerciseNCKleinCarrier := x.property
  have gK : g.val ∈ exerciseNCKleinCarrier := g.property
  change g.val * x.val * g.val⁻¹ ∈ exercise04LineCarrier i
  rw [commute _ _ gK xK, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

private theorem exercise04LineNotNormalInS4 (i : Fin 3) : ¬ (exercise04Line i).Normal := by
  intro normal
  have witness : ∀ j : Fin 3, ∃ g : ExerciseNCS4,
      g * exercise04Generator j * g⁻¹ ∉ exercise04LineCarrier j := by decide
  obtain ⟨g, fails⟩ := witness i
  apply fails
  have mem : exercise04Generator i ∈ exercise04Line i := by
    change exercise04Generator i ∈ exercise04LineCarrier i
    simp [exercise04LineCarrier]
  exact normal.conj_mem _ mem g

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise04KleinLinesOnly (K : Subgroup ExerciseNCS4) :
    (∃ N : Subgroup ExerciseNCS4, N.Normal ∧ K ≤ N ∧ (K.subgroupOf N).Normal ∧ ¬ K.Normal) ↔
      ∃ i : Fin 3, K = exercise04Line i := by
  have vNormal : exerciseNCKlein.Normal := exerciseNCNormal _ _ _ (by decide)
  constructor
  · rintro ⟨N, normal, incl, relative, fails⟩
    have choices := (Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes N).mp normal
    change N = ⊥ ∨ N = exerciseNCKlein ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ at choices
    rcases choices with rfl | rfl | rfl | rfl
    · have eq : K = ⊥ := le_bot_iff.mp incl
      exact (fails (eq.symm ▸ inferInstance)).elim
    · rcases exercise04AllKleinSubgroups K incl with e | e | good
      · exact (fails (e.symm ▸ inferInstance)).elim
      · exact (fails (e.symm ▸ vNormal)).elim
      · exact good
    · let A := alternatingGroup (Fin 4)
      let V := exerciseNCKlein
      have va : V ≤ A := by
        intro x hx
        rw [Equiv.Perm.mem_alternatingGroup]
        exact (by decide : ∀ p : ExerciseNCS4, p ∈ exerciseNCKleinCarrier → p.sign = 1) x hx
      have choices' := (Arche.Lessons.Cosets.NormalSubgroups.exercise07AlternatingFourNormals
        (K.subgroupOf A)).mp relative
      change K.subgroupOf A = ⊥ ∨ K.subgroupOf A = V.subgroupOf A ∨ K.subgroupOf A = ⊤ at choices'
      rcases choices' with e | e | e
      · have mapped := congrArg (fun X : Subgroup A => X.map A.subtype) e
        rw [map_subgroupOf_eq_of_le incl, Subgroup.map_bot] at mapped
        exact (fails (mapped.symm ▸ inferInstance)).elim
      · have mapped := congrArg (fun X : Subgroup A => X.map A.subtype) e
        rw [map_subgroupOf_eq_of_le incl, map_subgroupOf_eq_of_le va] at mapped
        exact (fails (mapped.symm ▸ vNormal)).elim
      · have cover : A ≤ K := fun g hg => by
          have inTop : (⟨g,hg⟩ : A) ∈ (⊤ : Subgroup A) := Subgroup.mem_top _
          have inSub : (⟨g, hg⟩ : A) ∈ K.subgroupOf A := e.symm ▸ inTop
          exact inSub
        have eq : K = A := le_antisymm incl cover
        have aNormal : A.Normal := inferInstance
        exact (fails (eq.symm ▸ aNormal)).elim
    · apply (fails ?_).elim
      constructor
      intro x hx g
      exact relative.conj_mem ⟨x, Subgroup.mem_top x⟩ hx ⟨g, Subgroup.mem_top g⟩
  · rintro ⟨i, rfl⟩
    exact ⟨exerciseNCKlein, vNormal, exercise04LineInKlein i,
      exercise04LineNormalInKlein i, exercise04LineNotNormalInS4 i⟩

theorem exercise04FirstLineWitness :
    ((exercise04Line 0).subgroupOf exerciseNCKlein).Normal ∧
    Equiv.swap (0 : Fin 4) 2 * exerciseNCa * (Equiv.swap 0 2)⁻¹ = exerciseNCc ∧
    ¬ (exercise04Line 0).Normal := by
  exact ⟨exercise04LineNormalInKlein 0, by decide, exercise04LineNotNormalInS4 0⟩

-- The two elements generate V₄ but their generated subgroup is not cyclic.
theorem exercise10KleinCounterexampleToCyclic :
    exercise04Line 0 ⊓ exercise04Line 1 = ⊥ ∧
    closure ({exerciseNCa, exerciseNCb} : Set ExerciseNCS4) = exerciseNCKlein ∧
      ¬ IsCyclic exerciseNCKlein := by
  have inter : exercise04Line 0 ⊓ exercise04Line 1 = ⊥ := by
    ext x
    change x ∈ exercise04LineCarrier 0 ∧ x ∈ exercise04LineCarrier 1 ↔ x = (1 : ExerciseNCS4)
    exact (by decide : ∀ p : ExerciseNCS4,
      p ∈ exercise04LineCarrier 0 ∧ p ∈ exercise04LineCarrier 1 ↔ p = 1) x
  let T : Subgroup ExerciseNCS4 := closure ({exerciseNCa, exerciseNCb} : Set ExerciseNCS4)
  have a : exerciseNCa ∈ T := subset_closure (by simp)
  have b : exerciseNCb ∈ T := subset_closure (by simp)
  have eq : exerciseNCa * exerciseNCb = exerciseNCc := by decide
  have c : exerciseNCc ∈ T := eq ▸ T.mul_mem a b
  refine ⟨inter, ?_, ?_⟩
  · apply le_antisymm ((closure_le _).mpr ?_) ?_
    · intro p hp
      rcases hp with rfl | (rfl : p = exerciseNCb)
      · change exerciseNCa ∈ exerciseNCKleinCarrier
        decide
      · change exerciseNCb ∈ exerciseNCKleinCarrier
        decide
    · intro p hp
      change p ∈ exerciseNCKleinCarrier at hp
      simp only [exerciseNCKleinCarrier, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact T.one_mem
      · exact a
      · exact b
      · exact c
  · intro cyclic
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    have whole : Nat.card exerciseNCKlein = 4 := (exerciseNCCard _ _ _).trans (by decide)
    have order : orderOf x = 4 := by
      rw [← Nat.card_zpowers, hx, Nat.card_congr Subgroup.topEquiv.toEquiv, whole]
    have square : x ^ 2 = 1 := by
      apply Subtype.ext
      exact (by decide : ∀ p : ExerciseNCS4, p ∈ exerciseNCKleinCarrier → p ^ 2 = 1) x.val x.property
    have dvd := orderOf_dvd_of_pow_eq_one square
    rw [order] at dvd
    exact (by decide : ¬ (4 : ℕ) ∣ 2) dvd

theorem exercise10PermutingProductsWithoutCommutingElements :
    let a : ExerciseNCS3 := Equiv.swap 0 1
    let b : ExerciseNCS3 := Equiv.swap 0 1 * Equiv.swap 1 2
    let H : Finset ExerciseNCS3 := {1, a}
    let K : Finset ExerciseNCS3 := {1, b, b⁻¹}
    H * K = K * H ∧ a * b ≠ b * a := by
  decide

end

section

open scoped Pointwise Cardinal

open Subgroup
open Arche.Lessons.Cosets.SubgroupProducts

variable {G : Type*} [Group G]

private def exercise06ListProduct (H : List (Subgroup G)) : Set G :=
  match H with
  | [] => 1
  | A :: more => (A : Set G) * exercise06ListProduct more

private theorem exercise06ListProductAppend (L K : List (Subgroup G)) :
    exercise06ListProduct (L ++ K) = exercise06ListProduct L * exercise06ListProduct K := by
  induction L with
  | nil => simp [exercise06ListProduct]
  | cons A L ih => simp only [List.cons_append, exercise06ListProduct, ih, mul_assoc]

private theorem exercise06ListProductFinite (L : List (Subgroup G))
    (hf : ∀ A ∈ L, Finite A) : (exercise06ListProduct L).Finite := by
  induction L with
  | nil => simp [exercise06ListProduct]
  | cons A L ih =>
    let : Finite A := hf A (by simp)
    exact (Set.toFinite (A : Set G)).mul (ih fun B hB => hf B (by simp [hB]))

private theorem exercise06CommuteThroughList (A : Subgroup G) (L : List (Subgroup G))
    (h : ∀ B ∈ L, (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    (A : Set G) * exercise06ListProduct L = exercise06ListProduct L * (A : Set G) := by
  induction L with
  | nil => simp [exercise06ListProduct]
  | cons B L ih =>
    rw [exercise06ListProduct, ← mul_assoc, h B (by simp), mul_assoc,
      ih (fun K hk => h K (by simp [hk])), mul_assoc]

private theorem exercise06PermutingListIsSubgroup (L : List (Subgroup G))
    (h : ∀ A ∈ L, ∀ B ∈ L, (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    ∃ P : Subgroup G, (P : Set G) = exercise06ListProduct L := by
  induction L with
  | nil => exact ⟨⊥, rfl⟩
  | cons A L ih =>
    obtain ⟨P, carrier⟩ := ih (fun B hb C hc => h B (by simp [hb]) C (by simp [hc]))
    have c := exercise06CommuteThroughList A L (fun B hb => h A (by simp) B (by simp [hb]))
    rw [← carrier] at c
    exact ⟨A ⊔ P, ((productSubgroupByInversion A P).2.2.2.2 c).trans (by rw [carrier]; rfl)⟩

-- x.grp.cosets.normal-calculus.06(a,c), induct by adjoining the last factor.
theorem exercise06FinitePermutingListProductDivides (L : List (Subgroup G))
    (hf : ∀ A ∈ L, Finite A)
    (commute : ∀ A ∈ L, ∀ B ∈ L, (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    (exercise06ListProduct L).ncard ∣ (L.map (fun H : Subgroup G => Nat.card H)).prod := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [exercise06ListProduct, show (1 : Set G) = {1} from rfl, Set.ncard_singleton]
    simp
  | append_singleton L B ih =>
    have pre (A : Subgroup G) (hA : A ∈ L) : A ∈ L ++ [B] := List.mem_append_left _ hA
    obtain ⟨P, product⟩ := exercise06PermutingListIsSubgroup L
      (fun A hA K hK => commute A (pre A hA) K (pre K hK))
    have pfinite := exercise06ListProductFinite L (fun A hA => hf A (pre A hA))
    rw [← product] at pfinite
    let : Finite P := Set.finite_coe_iff.mpr pfinite
    let : Finite B := hf B (by simp)
    have ih' := ih (fun A hA => hf A (pre A hA))
      (fun A hA K hK => commute A (pre A hA) K (pre K hK))
    rw [← product] at ih'
    change Nat.card P ∣ (L.map (fun H : Subgroup G => Nat.card H)).prod at ih'
    rw [exercise06ListProductAppend, ← product, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    have count := (productCountByMultiplicationFibres P B).1
    have d : ((P : Set G) * (B : Set G)).ncard ∣ Nat.card P * Nat.card B :=
      ⟨Nat.card (P ⊓ B : Subgroup G), count⟩
    simpa [exercise06ListProduct] using dvd_trans d (Nat.mul_dvd_mul_right ih' (Nat.card B))

theorem exercise06FiniteNormalListProductDivides (L : List (Subgroup G))
    (hf : ∀ A ∈ L, Finite A) (hn : ∀ A ∈ L, A.Normal) :
    (exercise06ListProduct L).ncard ∣ (L.map (fun H : Subgroup G => Nat.card H)).prod := by
  apply exercise06FinitePermutingListProductDivides L hf
  intro A hA B hB
  let : B.Normal := hn B hB
  calc
    (A : Set G) * (B : Set G) = (↑(A ⊔ B) : Set G) := (Subgroup.mul_normal A B).symm
    _ = (B : Set G) * (A : Set G) := by
      let : A.Normal := hn A hA
      rw [sup_comm, Subgroup.mul_normal]

private theorem exercise07CoprimeIntersection (N M : Subgroup G)
    (coprime : (Nat.card N).Coprime (Nat.card M)) : N ⊓ M = ⊥ := by
  have a : Nat.card (N ⊓ M : Subgroup G) ∣ Nat.card N := card_dvd_of_le inf_le_left
  have b : Nat.card (N ⊓ M : Subgroup G) ∣ Nat.card M := card_dvd_of_le inf_le_right
  have cd := Nat.dvd_gcd a b
  rw [coprime.gcd_eq_one] at cd
  exact card_eq_one.mp (Nat.dvd_one.mp cd)

-- x.grp.cosets.normal-calculus.10, the two independent membership steps before cancellation.
theorem exercise10CommuteByDoubleMembership (N M : Subgroup G)
    (nNormal : N.Normal) (mNormal : M.Normal) (disj : N ⊓ M = ⊥)
    {n m : G} (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  let c := n * m * n⁻¹ * m⁻¹
  have cM : c ∈ M := M.mul_mem (mNormal.conj_mem m hm n) (M.inv_mem hm)
  have cN : c ∈ N := by
    have move := N.mul_mem hn (nNormal.conj_mem n⁻¹ (N.inv_mem hn) m)
    simpa only [c, mul_assoc] using move
  have both : c ∈ N ⊓ M := ⟨cN, cM⟩
  have ce : c = 1 := mem_bot.mp (disj ▸ both)
  change n * m = m * n
  calc
    n * m = c * m * n := by simp [c, mul_assoc]
    _ = m * n := by rw [ce, one_mul]

-- x.grp.cosets.normal-calculus.07(a), Lagrange for the intersection, then the commutator and count.
theorem exercise07CoprimeNormalProduct (N M : Subgroup G) [Finite N] [Finite M]
    (nNormal : N.Normal) (mNormal : M.Normal) (coprime : (Nat.card N).Coprime (Nat.card M)) :
    (∀ n ∈ N, ∀ m ∈ M, Commute n m) ∧
      ((N : Set G) * (M : Set G)).ncard = Nat.card N * Nat.card M := by
  have disj := exercise07CoprimeIntersection N M coprime
  refine ⟨fun _ hn _ hm => exercise10CommuteByDoubleMembership N M nNormal mNormal disj hn hm, ?_⟩
  rw [(productCountByMultiplicationFibres N M).2, disj, card_bot, Nat.div_one]

private theorem exercise07ExistsNonidentityOfPrimeOrder (P : Subgroup G) (p : ℕ)
    (prime : p.Prime) (size : Nat.card P = p) :
    ∃ a ∈ P, a ≠ (1 : G) ∧ orderOf a = p := by
  have one_lt : 1 < Nat.card P := size.symm ▸ prime.one_lt
  let : Finite P := Nat.finite_of_card_ne_zero (by omega)
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp one_lt
  obtain ⟨a, ha⟩ := exists_ne (1 : P)
  refine ⟨a.val, a.property, fun e => ha (Subtype.ext e), ?_⟩
  have dvd := orderOf_dvd_natCard a
  rw [size, Nat.dvd_prime prime] at dvd
  rcases dvd with h | h
  · exact (ha (orderOf_eq_one_iff.mp h)).elim
  · exact (Subgroup.orderOf_coe a).trans h

theorem exercise07OrderFifteenCyclic (P Q : Subgroup G) [Finite G]
    (pNormal : P.Normal) (qNormal : Q.Normal)
    (size : Nat.card G = 15) (p : Nat.card P = 3) (q : Nat.card Q = 5) : IsCyclic G := by
  have coprime : (Nat.card P).Coprime (Nat.card Q) := by rw [p, q]; decide
  obtain ⟨a, aP, _, aOrder⟩ := exercise07ExistsNonidentityOfPrimeOrder P 3 (by decide) p
  obtain ⟨b, bQ, _, bOrder⟩ := exercise07ExistsNonidentityOfPrimeOrder Q 5 (by decide) q
  have ab := (exercise07CoprimeNormalProduct P Q pNormal qNormal coprime).1 a aP b bQ
  have abOrder := ab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [aOrder, bOrder]; decide)
  rw [aOrder, bOrder] at abOrder
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  use a * b
  apply Subgroup.index_eq_one.mp
  rw [Subgroup.index_eq_card_div, Nat.card_zpowers, size, abOrder]

-- x.grp.cosets.normal-calculus.08, the multiplication fibres have only the identity overlap.
noncomputable def exercise08ExactProduct (N M : Subgroup G) (nNormal : N.Normal) (mNormal : M.Normal)
    (disj : N ⊓ M = ⊥) (all : (N : Set G) * (M : Set G) = Set.univ) : N × M ≃* G := by
  let f : N × M → G := fun p => p.1.val * p.2.val
  have f_bij : Function.Bijective f := by
    constructor
    · rintro ⟨n,m⟩ ⟨n',m'⟩ equation
      obtain ⟨x, eN, eM⟩ := (productEqualityThroughOverlap n n' m m').mp equation
      have ex : (x : G) = 1 := mem_bot.mp (disj ▸ x.property)
      simp [ex] at eN eM
      exact Prod.ext eN.symm eM.symm
    · intro g
      have gm : g ∈ (N : Set G) * (M : Set G) := all.symm ▸ Set.mem_univ _
      obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp gm
      exact ⟨(⟨n, hn⟩, ⟨m, hm⟩), rfl⟩
  refine { Equiv.ofBijective f f_bij with map_mul' := ?_ }
  rintro ⟨n,m⟩ ⟨n',m'⟩
  change (n.val * n'.val) * (m.val * m'.val) = (n.val * m.val) * (n'.val * m'.val)
  have exchange := exercise10CommuteByDoubleMembership N M nNormal mNormal disj n'.property m.property
  calc
    (n.val * n'.val) * (m.val * m'.val) = n.val * (n'.val * m.val) * m'.val := by group
    _ = (n.val * m.val) * (n'.val * m'.val) := by rw [exchange.eq]; group

-- The map sends the coset represented by h in H to that represented by h in HN.
private noncomputable def exercise09CosetBijection (H N : Subgroup G) [N.Normal] :
    (H ⧸ (N.subgroupOf H)) ≃ ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) := by
  let P := H ⊔ N
  let includeH : H → P := Subgroup.inclusion le_sup_left
  let f : H ⧸ N.subgroupOf H → P ⧸ N.subgroupOf P :=
    Quotient.lift (fun x : H => (includeH x : P ⧸ N.subgroupOf P)) (by
      intro a b eq
      apply QuotientGroup.eq.mpr
      change a.val⁻¹ * b.val ∈ N
      exact (QuotientGroup.leftRel_apply (s := N.subgroupOf H)).mp eq)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b eq
    apply QuotientGroup.eq.mpr
    change a.val⁻¹ * b.val ∈ N
    exact (QuotientGroup.eq (s := N.subgroupOf P)).mp eq
  · intro y
    refine Quotient.inductionOn y ?_
    intro y
    have mem : y.val ∈ (H : Set G) * (N : Set G) := Subgroup.mul_normal H N ▸ y.property
    obtain ⟨h, hh, n, hn, e⟩ := Set.mem_mul.mp mem
    refine ⟨QuotientGroup.mk (⟨h, hh⟩ : H), QuotientGroup.eq.mpr ?_⟩
    change h⁻¹ * y.val ∈ N
    rw [← e, inv_mul_cancel_left]
    exact hn

-- x.grp.cosets.normal-calculus.09(a), the underlying relative indices are cardinalities of coset types.
theorem exercise09RelativeCardinalIndex (H N : Subgroup G) [N.Normal] :
    #(H ⧸ (N.subgroupOf H)) = #((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) :=
  Cardinal.mk_congr (exercise09CosetBijection H N)

theorem exercise09ContainedOfCoprime (H N : Subgroup G) [Finite H] [N.Normal]
    (coprime : (Nat.card H).Coprime N.index) : H ≤ N := by
  have ndvd := relIndex_dvd_index_of_le (le_sup_right : N ≤ H ⊔ N)
  have interIndex : N.relIndex H = N.relIndex (H ⊔ N) :=
    Nat.card_congr (exercise09CosetBijection H N)
  have hdvd := N.relIndex_dvd_card (K := H)
  rw [interIndex] at hdvd
  have gcd := Nat.dvd_gcd hdvd ndvd
  rw [coprime.gcd_eq_one] at gcd
  exact le_sup_left.trans (relIndex_eq_one.mp (Nat.dvd_one.mp gcd))

theorem exercise09UniqueSubgroupOfCoprimeIndexOrder (H N : Subgroup G) [Finite H] [Finite N] [N.Normal]
    (card : Nat.card H = Nat.card N) (coprime : (Nat.card N).Coprime N.index) : H = N := by
  have incl : H ≤ N := exercise09ContainedOfCoprime H N (card.symm ▸ coprime)
  exact Subgroup.eq_of_le_of_card_ge incl card.ge

end

section

open Subgroup

private abbrev ExerciseQuaternion := QuaternionGroup 2

private theorem quaternionConjugateOrCube :
    ∀ p q : ExerciseQuaternion, p * q * p⁻¹ = q ∨
      (p * q * p⁻¹ = q ^ 3 ∧ q ^ 4 = 1) := by
  decide

private theorem crtForQuaternionAndOddPart (d : ℕ) (noFour : ¬ 4 ∣ d) :
    ∃ k : ℕ, k ≡ 3 [MOD 4] ∧ k ≡ 1 [MOD d] := by
  have choose (m : ℕ) (odd : Odd m) :
      ∃ k : ℕ, k ≡ 3 [MOD 4] ∧ k ≡ 1 [MOD m] ∧ k ≡ 1 [MOD 2] := by
    have co : (4 : ℕ).Coprime m := by
      change (2 ^ 2 : ℕ).Coprime m
      exact (Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)) 2 m).mpr odd.coprime_two_left
    obtain ⟨k, h4, hm⟩ := Nat.chineseRemainder co 3 1
    have h2 : k ≡ 1 [MOD 2] := by
      have q := h4.of_dvd (show 2 ∣ 4 by decide)
      exact q.trans (by decide)
    exact ⟨k, h4, hm, h2⟩
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | odd
  · have eq : d = 2 * m := by omega
    have odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨a, ha⟩ | h
      · exact (noFour ⟨a, by omega⟩).elim
      · exact h
    obtain ⟨k, h4, hm, h2⟩ := choose m odd
    exact ⟨k, h4, eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_left).mp ⟨h2, hm⟩⟩
  · obtain ⟨k, h4, hd, _⟩ := choose d odd
    exact ⟨k, h4, hd⟩

private theorem quaternionProductGeneratorConjugateIsPower {A : Type*} [CommGroup A]
    (noFour : ∀ a : A, ¬ 4 ∣ orderOf a) (x g : ExerciseQuaternion × A) :
    ∃ k : ℕ, x ^ k = g * x * g⁻¹ := by
  obtain ⟨q, y⟩ := x
  obtain ⟨p, z⟩ := g
  have comm : z * y * z⁻¹ = y := by
    rw [mul_comm z y, mul_inv_cancel_right]
  rcases quaternionConjugateOrCube p q with unchanged | ⟨cube, q4⟩
  · refine ⟨1, ?_⟩
    rw [pow_one]
    exact Prod.ext unchanged.symm comm.symm
  · obtain ⟨k, four, dy⟩ := crtForQuaternionAndOddPart (orderOf y) (noFour y)
    refine ⟨k, ?_⟩
    apply Prod.ext
    · exact (pow_eq_pow_of_modEq four q4).trans cube.symm
    · exact (pow_eq_pow_of_modEq dy (pow_orderOf_eq_one y)).trans ((pow_one y).trans comm.symm)

-- Exercise 16. Solve the two congruences for the power of the generator, then use
-- conjugation on all powers and the inclusion of each cyclic subgroup in its parent.
theorem quaternionProductSubgroupsAreNormal {A : Type*} [CommGroup A]
    (noFour : ∀ a : A, ¬ 4 ∣ orderOf a) (H : Subgroup (ExerciseQuaternion × A)) : H.Normal := by
  have cyclic (x : ExerciseQuaternion × A) : (zpowers x).Normal := by
    constructor
    intro w hw g
    obtain ⟨t, rfl⟩ := mem_zpowers_iff.mp hw
    obtain ⟨k, eq⟩ := quaternionProductGeneratorConjugateIsPower noFour x g
    change (MulAut.conj g) (x ^ t) ∈ zpowers x
    rw [map_zpow, show (MulAut.conj g) x = x ^ k from eq.symm]
    exact (zpowers x).zpow_mem ((zpowers x).pow_mem (mem_zpowers x) k) t
  constructor
  intro x hx g
  exact (zpowers_le.mpr hx) ((cyclic x).conj_mem x (mem_zpowers x) g)

theorem quaternionProductNoncommutative {A : Type*} [Group A] :
    ∃ x y : ExerciseQuaternion × A, x * y ≠ y * x := by
  refine ⟨(.a 1, 1), (.xa 0, 1), ?_⟩
  intro eq
  exact (by decide : (QuaternionGroup.a 1 : ExerciseQuaternion) * QuaternionGroup.xa 0 ≠
    QuaternionGroup.xa 0 * QuaternionGroup.a 1) (congrArg Prod.fst eq)

theorem quaternionProductElementaryAndOddSubgroupsNormal {E B : Type*} [CommGroup E] [CommGroup B]
    (squares : ∀ e : E, e ^ 2 = 1) (odd : ∀ b : B, Odd (orderOf b))
    (H : Subgroup (ExerciseQuaternion × (E × B))) : H.Normal := by
  apply quaternionProductSubgroupsAreNormal _ H
  rintro ⟨e, b⟩ four
  rw [Prod.orderOf_mk] at four
  have de : orderOf e ∣ 2 := orderOf_dvd_of_pow_eq_one (squares e)
  have f : (orderOf e).lcm (orderOf b) ∣ 2 * orderOf b := by
    exact Nat.lcm_dvd (de.trans (dvd_mul_right _ _)) (dvd_mul_left _ _)
  have bad := four.trans f
  obtain ⟨k, hk⟩ := odd b
  obtain ⟨j, hj⟩ := bad
  omega

end

section

open Subgroup DihedralGroup
open Arche.Lessons.Cosets.NormalSubgroups

section Dihedral

private def ncDoubleInput (m : ℕ) :
    {f : ℤ →+ ZMod (2*m) // f (m : ℤ) = 0} where
  val := ((2 : ZMod (2*m)) • (Int.castAddHom (ZMod (2*m))))
  property := by
    change (2 : ZMod (2*m)) * ((m : ℤ) : ZMod (2*m)) = 0
    rw [Int.cast_natCast, ← Nat.cast_ofNat (R := ZMod (2*m)), ← Nat.cast_mul, ZMod.natCast_self]

private def ncDouble (m : ℕ) : ZMod m →+ ZMod (2*m) := ZMod.lift m (ncDoubleInput m)

private theorem ncDoubleApply (m : ℕ) (i : ℤ) :
    ncDouble m (i : ZMod m) = 2 * (i : ZMod (2*m)) := ZMod.lift_coe _ _ _

private theorem ncDoubleInjective (m : ℕ) : Function.Injective (ncDouble m) := by
  exact (ZMod.lift_injective (f := ncDoubleInput m)).mpr (by
    intro i hi
    change (2 : ZMod (2*m)) * (i : ZMod (2*m)) = 0 at hi
    have two : (2 : ZMod (2*m)) = ((2 : ℤ) : ZMod (2*m)) := by norm_num
    rw [two, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at hi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hi)

private theorem ncDoubleImage {m : ℕ} [NeZero (2*m)] (x : ZMod (2*m)) :
    (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) x = 0 ↔
      ∃ j : ZMod m, ncDouble m j = x := by
  constructor
  · intro hx
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨(j : ZMod m), ?_⟩
    rw [← Int.cast_natCast, ncDoubleApply, Int.cast_natCast, ← ZMod.natCast_zmod_val x, hj,
      Nat.cast_mul, Nat.cast_ofNat]
  · rintro ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
    rw [ncDoubleApply, map_mul, map_ofNat]
    have two : (2 : ZMod 2) = 0 := by decide
    rw [two, zero_mul]

private def ncParityEmbed (m : ℕ) (offset : ZMod (2*m)) :
    DihedralGroup m →* DihedralGroup (2*m) where
  toFun x := match x with
    | r i => r (ncDouble m i)
    | sr i => sr (ncDouble m i + offset)
  map_one' := by change r (ncDouble m 0) = _; simp
  map_mul' x y := by
    rcases x with (i | i) <;> rcases y with (j | j)
    · change r (ncDouble m (i+j)) = r (ncDouble m i + ncDouble m j)
      rw [map_add]
    · change sr (ncDouble m (j-i) + offset) = sr (ncDouble m j + offset - ncDouble m i)
      rw [map_sub]
      congr 1
      abel
    · change sr (ncDouble m (i+j) + offset) = sr (ncDouble m i + offset + ncDouble m j)
      rw [map_add]
      congr 1
      abel
    · change r (ncDouble m (j-i)) = r (ncDouble m j + offset - (ncDouble m i + offset))
      rw [map_sub]
      congr 1
      abel

private theorem ncParityEmbedInjective (m : ℕ) (offset : ZMod (2*m)) :
    Function.Injective (ncParityEmbed m offset) := by
  intro a b eq
  rcases a with (i | i) <;> rcases b with (j | j)
  · change r (ncDouble m i) = r (ncDouble m j) at eq
    exact congrArg r (ncDoubleInjective m (r.inj eq))
  · change r (ncDouble m i) = sr (ncDouble m j + offset) at eq
    cases eq
  · change sr (ncDouble m i + offset) = r (ncDouble m j) at eq
    cases eq
  · change sr (ncDouble m i + offset) = sr (ncDouble m j + offset) at eq
    exact congrArg sr (ncDoubleInjective m (add_right_cancel (sr.inj eq)))

private abbrev ncParity (m : ℕ) := ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)

private theorem ncDihedralParityMembershipR {m : ℕ} (p : ZMod 2) (i : ZMod (2*m)) :
    r i ∈ dihedralParitySubgroup (dvd_mul_right 2 m) p ↔ ncParity m i = 0 := Iff.rfl

private theorem ncDihedralParityMembershipSR {m : ℕ} (p : ZMod 2) (i : ZMod (2*m)) :
    sr i ∈ dihedralParitySubgroup (dvd_mul_right 2 m) p ↔ ncParity m i = p := by
  change ncParity m i - p = 0 ↔ _
  exact sub_eq_zero

-- The parity group is the smaller dihedral group, with r ↦ r² and s
-- going to the reflection whose exponent has the specified parity.
private theorem ncParityEmbedRange {m : ℕ} [NeZero (2*m)] (offset : ZMod (2*m)) :
    (ncParityEmbed m offset).range = dihedralParitySubgroup (dvd_mul_right 2 m)
      (ncParity m offset) := by
  ext x
  rcases x with (i | i)
  · rw [ncDihedralParityMembershipR, ncDoubleImage]
    constructor
    · rintro ⟨y, eq⟩
      rcases y with (j | j)
      · exact ⟨j, r.inj eq⟩
      · change sr (ncDouble m j + offset) = r i at eq
        cases eq
    · rintro ⟨j, hj⟩
      exact ⟨r j, congrArg r hj⟩
  · rw [ncDihedralParityMembershipSR]
    constructor
    · rintro ⟨y, eq⟩
      rcases y with (j | j)
      · change r (ncDouble m j) = sr i at eq
        cases eq
      · have ji : ncDouble m j + offset = i := sr.inj eq
        have j0 : ncParity m (ncDouble m j) = 0 := (ncDoubleImage _).mpr ⟨j, rfl⟩
        rw [← ji, map_add, j0, zero_add]
    · intro hi
      have zero : ncParity m (i-offset) = 0 := by rw [map_sub, hi, sub_self]
      obtain ⟨j, hj⟩ := (ncDoubleImage _).mp zero
      refine ⟨sr j, congrArg sr ?_⟩
      rw [hj, sub_add_cancel]

def NormalityIsTransitive (G : Type*) [Group G] : Prop :=
  ∀ (K N : Subgroup G), K ≤ N → N.Normal → (K.subgroupOf N).Normal → K.Normal

private theorem ncNormalWithinParityOdd {m : ℕ} [NeZero m] [NeZero (2*m)] (odd : Odd m)
    (offset : ZMod (2*m)) (K : Subgroup (DihedralGroup (2*m)))
    (incl : K ≤ dihedralParitySubgroup (dvd_mul_right 2 m) (ncParity m offset))
    (normal : (K.subgroupOf (dihedralParitySubgroup (dvd_mul_right 2 m) (ncParity m offset))).Normal) :
    K.Normal := by
  let P := dihedralParitySubgroup (dvd_mul_right 2 m) (ncParity m offset)
  let f := ncParityEmbed m offset
  have range : f.range = P := ncParityEmbedRange offset
  let frestrict : DihedralGroup m →* P := f.codRestrict P (fun x => range ▸ (show f x ∈ f.range from ⟨x, rfl⟩))
  let e : DihedralGroup m ≃* P := MulEquiv.ofBijective frestrict
    ⟨fun _ _ h => ncParityEmbedInjective m offset (congrArg Subtype.val h),
     fun y => by
       have mem : y.val ∈ f.range := range.symm ▸ y.property
       obtain ⟨x, e⟩ := mem
       exact ⟨x, Subtype.ext e⟩⟩
  have e_eq (x : DihedralGroup m) : (e x : DihedralGroup (2*m)) = f x := rfl
  let J := (K.subgroupOf P).comap e.toMonoidHom
  have Jn : J.Normal := normal.comap _
  rcases (dihedralNormalSubgroupsOddCases odd J).mp Jn with rot | same
  · apply dihedralRotationSubgroupsNormalByGeneratorTest
    intro x hx
    obtain ⟨y, hxy⟩ := e.surjective ⟨x, incl hx⟩
    have mem : y ∈ J := by
      change (e y : DihedralGroup (2*m)) ∈ K
      rw [hxy]
      exact hx
    have hr := rot mem
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hr
    rw [r_one_zpow] at hk
    have value : f y = x := (e_eq y).symm.trans (congrArg Subtype.val hxy)
    rw [← hk] at value
    rw [← value]
    change r (ncDouble m (k : ZMod m)) ∈ dihedralRotationSubgroup (2*m)
    rw [← ZMod.natCast_zmod_val (ncDouble m (k : ZMod m)), ← r_one_pow]
    exact (dihedralRotationSubgroup (2*m)).pow_mem (mem_zpowers _) _
  · have KP : K = P := by
      apply le_antisymm incl
      intro x hx
      obtain ⟨y, hxy⟩ := e.surjective ⟨x, hx⟩
      have mem : y ∈ J := same ▸ Subgroup.mem_top y
      change (e y : DihedralGroup (2*m)) ∈ K at mem
      rwa [hxy] at mem
    rw [KP]
    exact dihedralParitySubgroupNormalByClasses _ _

-- Exercise 20, the sufficiency direction. The only proper normal subgroups
-- outside the rotations are the parity groups. Pull back to the odd D_m.
theorem dihedralNormalityTransitiveOfNoFour {n : ℕ} [NeZero n] (noFour : ¬ 4 ∣ n) :
    NormalityIsTransitive (DihedralGroup n) := by
  intro K N incl normalK normal
  by_cases even : 2 ∣ n
  · obtain ⟨m, hm⟩ := even
    subst n
    let : NeZero m := ⟨fun h => NeZero.ne (2*m) (by simp [h])⟩
    have odd : Odd m := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨d, rfl⟩
      exact noFour ⟨d, by omega⟩
    rcases (dihedralNormalSubgroupsEvenCases (dvd_mul_right 2 m) N).mp normalK with
      rotations | rfl | ⟨p, rfl⟩
    · exact dihedralRotationSubgroupsNormalByGeneratorTest K (incl.trans rotations)
    · let f := (Subgroup.topEquiv : (⊤ : Subgroup (DihedralGroup (2*m))) ≃* _)
      have equality : (K.subgroupOf ⊤).map f.toMonoidHom = K := map_subgroupOf_eq_of_le le_top
      exact equality ▸ normal.map _ f.surjective
    · obtain ⟨offset, eq⟩ := ZMod.castHom_surjective (dvd_mul_right 2 m) p
      rw [← eq] at incl normal
      exact ncNormalWithinParityOdd odd offset K incl normal
  · have odd : Odd n := by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
    rcases (dihedralNormalSubgroupsOddCases odd N).mp normalK with rotations | rfl
    · exact dihedralRotationSubgroupsNormalByGeneratorTest K (incl.trans rotations)
    · let f := (Subgroup.topEquiv : (⊤ : Subgroup (DihedralGroup n)) ≃* _)
      have equality : (K.subgroupOf ⊤).map f.toMonoidHom = K := map_subgroupOf_eq_of_le le_top
      exact equality ▸ normal.map _ f.surjective

end Dihedral

end

section

open Subgroup DihedralGroup
open Arche.Lessons.Cosets.NormalSubgroups

section Dihedral

private def ncDihedralMod {n d : ℕ} (dv : d ∣ n) :
    DihedralGroup n →* DihedralGroup d where
  toFun x := match x with
    | r i => r (ZMod.castHom dv (ZMod d) i)
    | sr i => sr (ZMod.castHom dv (ZMod d) i)
  map_one' := by change r (ZMod.castHom dv (ZMod d) 0) = _; simp
  map_mul' x y := by
    rcases x with (i | i) <;> rcases y with (j | j)
    · exact congrArg r (map_add _ i j)
    · exact congrArg sr (map_sub _ j i)
    · exact congrArg sr (map_add _ i j)
    · exact congrArg r (map_sub _ j i)

private theorem ncZPowersReflectionFour :
    ∀ x : DihedralGroup 4, x ∈ ({1, sr 0} : Finset (DihedralGroup 4)) ↔ x = 1 ∨ x = sr 0 := by
  decide

private theorem ncMemReflectionSubgroupFour (x : DihedralGroup 4) :
    x ∈ zpowers (sr (0 : ZMod 4)) ↔ x = 1 ∨ x = sr 0 := by
  constructor
  · intro hm
    have ofFinite := (isOfFinOrder_of_finite (sr (0 : ZMod 4)))
    have hr := ofFinite.mem_zpowers_iff_mem_range_orderOf.mp hm
    rw [orderOf_sr] at hr
    have computed : (Finset.range 2).image ((sr (0 : ZMod 4)) ^ ·) = {1, sr 0} := by decide
    rw [computed] at hr
    exact (ncZPowersReflectionFour x).mp hr
  · rintro (rfl | rfl)
    · exact (zpowers (sr 0)).one_mem
    · exact mem_zpowers _

private theorem ncMultipleFour {n : ℕ} [NeZero n] (dv : 4 ∣ n) (i : ZMod n) :
    ZMod.castHom dv (ZMod 4) i = 0 ↔ ∃ j : ℕ, i = 4 * (j : ZMod n) := by
  constructor
  · intro h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨j, hj⟩ := h
    refine ⟨j, ?_⟩
    rw [← ZMod.natCast_zmod_val i, hj, Nat.cast_mul, Nat.cast_ofNat]
  · rintro ⟨j, rfl⟩
    rw [map_mul, map_ofNat]
    have four : (4 : ZMod 4) = 0 := by decide
    rw [four, zero_mul]

private theorem ncFourReflectionGenerators {n : ℕ} [NeZero n] (dv : 4 ∣ n) :
    closure ({r 4, sr 0} : Set (DihedralGroup n)) =
      (zpowers (sr (0 : ZMod 4))).comap (ncDihedralMod dv) := by
  let H := closure ({r 4, sr 0} : Set (DihedralGroup n))
  let p := ZMod.castHom dv (ZMod 4)
  have genR : r (4 : ZMod n) ∈ H := subset_closure (by simp)
  have genS : sr (0 : ZMod n) ∈ H := subset_closure (by simp)
  have memR (i : ZMod n) :
      r i ∈ (zpowers (sr (0 : ZMod 4))).comap (ncDihedralMod dv) ↔ p i = 0 := by
    change r (p i) ∈ zpowers (sr (0 : ZMod 4)) ↔ _
    rw [ncMemReflectionSubgroupFour, ← r_zero, r.injEq]
    exact or_iff_left (by intro h; cases h)
  have memSR (i : ZMod n) :
      sr i ∈ (zpowers (sr (0 : ZMod 4))).comap (ncDihedralMod dv) ↔ p i = 0 := by
    change sr (p i) ∈ zpowers (sr (0 : ZMod 4)) ↔ _
    rw [ncMemReflectionSubgroupFour, ← r_zero, sr.injEq]
    exact or_iff_right (by intro h; cases h)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hs
    · apply (memR _).mpr
      exact (ncMultipleFour dv _).mpr ⟨1, by simp⟩
    · rw [Set.mem_singleton_iff.mp hs]
      exact (memSR _).mpr (map_zero p)
  · rintro (i | i) hx
    · obtain ⟨j, rfl⟩ := (ncMultipleFour dv _).mp ((memR _).mp hx)
      have mem := H.pow_mem genR j
      rw [r_pow] at mem
      exact mem
    · obtain ⟨j, rfl⟩ := (ncMultipleFour dv _).mp ((memSR _).mp hx)
      have mem := H.pow_mem genR j
      rw [r_pow] at mem
      have prod := H.mul_mem genS mem
      rw [sr_mul_r, zero_add] at prod
      exact prod

private theorem ncMapPairWithin {G : Type*} [Group G] (N : Subgroup G) (x y : N) :
    N.subtype '' ({x,y} : Set N) = {(x : G), (y : G)} := by
  rw [Set.image_insert_eq, Set.image_singleton]
  rfl

-- Exercise 20, the counterexample: N is the even parity group and K is
-- generated by r⁴ and s. Check the four conjugations by generators inside N.
theorem dihedralNormalityNotTransitiveOfFour {n : ℕ} [NeZero n] (dv : 4 ∣ n) :
    ¬ NormalityIsTransitive (DihedralGroup n) := by
  let even : 2 ∣ n := (by decide : 2 ∣ 4).trans dv
  let N := dihedralParitySubgroup even 0
  let K := closure ({r 4, sr 0} : Set (DihedralGroup n))
  have eqN : closure ({r 2, sr 0} : Set (DihedralGroup n)) = N := by
    have gen := dihedralParitySubgroupGenerated even (0 : ZMod n)
    rw [map_zero] at gen
    exact gen
  have twoN : r (2 : ZMod n) ∈ N := eqN ▸ subset_closure (by simp)
  have sN : sr (0 : ZMod n) ∈ N := eqN ▸ subset_closure (by simp)
  have fourN : r (4 : ZMod n) ∈ N := by
    have mem := N.mul_mem twoN twoN
    rw [r_mul_r, show (2 : ZMod n) + 2 = 4 by ring] at mem
    exact mem
  have fourK : r (4 : ZMod n) ∈ K := subset_closure (by simp)
  have sK : sr (0 : ZMod n) ∈ K := subset_closure (by simp)
  have incl : K ≤ N := (Subgroup.closure_le N).mpr (by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact fourN
    · rwa [Set.mem_singleton_iff.mp h])
  let a : N := ⟨r 2, twoN⟩
  let b : N := ⟨sr 0, sN⟩
  let c : N := ⟨r 4, fourN⟩
  let L := K.subgroupOf N
  have genN : closure ({a,b} : Set N) = ⊤ := by
    apply Subgroup.map_injective N.subtype_injective
    rw [MonoidHom.map_closure, ncMapPairWithin, Subgroup.map_top, Subgroup.range_subtype]
    exact eqN
  have genK : closure ({c,b} : Set N) = L := by
    apply Subgroup.map_injective N.subtype_injective
    rw [MonoidHom.map_closure, ncMapPairWithin, Subgroup.map_subgroupOf_eq_of_le incl]
  have Kn : L.Normal := by
    apply exerciseOneSidedGeneratorsFiniteOrder L {c,b} {a,b} genK genN
    · intro t ht u hu
      rcases Set.mem_insert_iff.mp ht with rfl | ht <;>
        rcases Set.mem_insert_iff.mp hu with rfl | hu
      · change r (2 : ZMod n) * r 4 * (r 2)⁻¹ ∈ K
        simp only [inv_r, r_mul_r, show (2 : ZMod n) + 4 + -2 = 4 by ring]
        exact fourK
      · rw [Set.mem_singleton_iff.mp hu]
        change r (2 : ZMod n) * sr 0 * (r 2)⁻¹ ∈ K
        simp only [inv_r, r_mul_sr, sr_mul_r]
        rw [show (0 : ZMod n) - 2 + -2 = -4 by ring]
        simpa only [inv_r, sr_mul_r, zero_add] using
          K.mul_mem sK (K.inv_mem fourK)
      · rw [Set.mem_singleton_iff.mp ht]
        change sr (0 : ZMod n) * r 4 * (sr 0)⁻¹ ∈ K
        simpa using K.inv_mem fourK
      · rw [Set.mem_singleton_iff.mp ht, Set.mem_singleton_iff.mp hu]
        change sr (0 : ZMod n) * sr 0 * (sr 0)⁻¹ ∈ K
        simpa using sK
    · intro t _
      exact isOfFinOrder_of_finite t
  intro transitive
  have h := (transitive K N incl (dihedralParitySubgroupNormalByClasses _ _) Kn).conj_mem _ sK (r 1)
  have eq : r (1 : ZMod n) * sr 0 * (r 1)⁻¹ = sr (-2) := by
    simp only [r_mul_sr, inv_r, sr_mul_r]
    congr 1
    ring
  rw [eq] at h
  change sr (-2 : ZMod n) ∈ closure ({r 4, sr 0} : Set (DihedralGroup n)) at h
  rw [ncFourReflectionGenerators dv] at h
  change sr (ZMod.castHom dv (ZMod 4) (-2)) ∈ zpowers (sr (0 : ZMod 4)) at h
  rw [map_neg, map_ofNat] at h
  exact (by decide : sr (-2 : ZMod 4) ≠ 1 ∧ sr (-2 : ZMod 4) ≠ sr 0)
    |>.elim (fun noOne noS => (ncMemReflectionSubgroupFour _).mp h |>.elim noOne noS)

theorem exerciseDihedralNormalityTransitiveExactly {n : ℕ} [NeZero n] :
    NormalityIsTransitive (DihedralGroup n) ↔ ¬ 4 ∣ n :=
  ⟨fun h dv => dihedralNormalityNotTransitiveOfFour dv h,
   dihedralNormalityTransitiveOfNoFour⟩

end Dihedral

end

section

open Subgroup Finset
open scoped Pointwise

private abbrev NCQ8 := QuaternionGroup 2
private def ncQ8z : NCQ8 := QuaternionGroup.a 2
private def ncQ8i : NCQ8 := QuaternionGroup.a 1
private def ncQ8j : NCQ8 := QuaternionGroup.xa 0
private def ncQ8k : NCQ8 := ncQ8i * ncQ8j
private def ncQ8Z : Finset NCQ8 := {1, ncQ8z}
private def ncQ8Mid (v : NCQ8) : Finset NCQ8 := {1, ncQ8z, v, ncQ8z * v}
private def ncQ8Layers : Finset (Finset NCQ8) :=
  {ncQ8Mid ncQ8i, ncQ8Mid ncQ8j, ncQ8Mid ncQ8k}
private def ncD4Layers : Finset (Finset NC4) := {ncD4R, ncD4V, ncD4V'}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
theorem normalCalculusDihedralNormalLatticeCarriers :
    (∀ H : Subgroup NC4, ∃ S : Finset NC4, (H : Set NC4) = S ∧
      (H.Normal ↔ S ∈ ({{1}, ncD4Z, ncD4R, ncD4V, ncD4V', univ} : Finset (Finset NC4)))) ∧
    (∀ S ∈ ncD4Layers, ({1} : Finset NC4) ⊂ ncD4Z ∧ ncD4Z ⊂ S ∧ S ⊂ univ) ∧
    (∀ S ∈ ncD4Layers, ∀ T ∈ ncD4Layers, S ≠ T → ¬ S ⊆ T ∧ ¬ T ⊆ S ∧
      S ∩ T = ncD4Z ∧ S * T = univ) := by
  exact ⟨Arche.Lessons.Cosets.NormalSubgroups.exercise02DihedralFourNormal, by decide, by decide⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
theorem normalCalculusQuaternionNormalLatticeCarriers :
    ncClosedFinsets (G := NCQ8) =
      {{1}, ncQ8Z, ncQ8Mid ncQ8i, ncQ8Mid ncQ8j, ncQ8Mid ncQ8k, univ} ∧
    (∀ H : Subgroup NCQ8, H.Normal) ∧
    (∀ S ∈ ncQ8Layers, ({1} : Finset NCQ8) ⊂ ncQ8Z ∧ ncQ8Z ⊂ S ∧ S ⊂ univ) ∧
    (∀ S ∈ ncQ8Layers, ∀ T ∈ ncQ8Layers, S ≠ T → ¬ S ⊆ T ∧ ¬ T ⊆ S ∧
      S ∩ T = ncQ8Z ∧ S * T = univ) ∧
    ncQ8i * ncQ8j = ncQ8k ∧ ncQ8j * ncQ8i = ncQ8z * ncQ8k ∧
    ncQ8i * ncQ8j ≠ ncQ8j * ncQ8i := by
  exact ⟨Arche.Lessons.Cosets.NormalSubgroups.quaternionNormalSubgroupCarriersAndConjugacyClasses.1,
    Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal,
    by decide, by decide, rfl, by decide, by decide⟩

-- The two identical carrier lattices do not determine the group: the square
-- has six elements squaring to the identity, the quaternion group only two.
theorem normalCalculusSameNormalLatticeDoesNotDetermineGroup : ¬ Nonempty (NC4 ≃* NCQ8) := by
  rintro ⟨e⟩
  let f {G : Type} [Group G] := {x : G | x * x = 1}
  have bridge : e '' f (G := NC4) = f (G := NCQ8) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e y * e y = 1
      rw [← map_mul, show y * y = 1 from hy, map_one]
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e.symm x * e.symm x = 1
      rw [← map_mul, show x * x = 1 from hx, map_one]
  let equiv := e.toEquiv.image (f (G := NC4))
  have card : (f (G := NC4)).ncard = (f (G := NCQ8)).ncard := by
    change Nat.card (f (G := NC4)) = Nat.card (f (G := NCQ8))
    rw [← bridge]
    exact Nat.card_congr equiv
  have sqd : f (G := NC4) = (univ.filter (fun x : NC4 => x*x = 1) : Finset NC4) := by
    ext x; simp [f]
  have sqq : f (G := NCQ8) = (univ.filter (fun x : NCQ8 => x*x = 1) : Finset NCQ8) := by
    ext x; simp [f]
  rw [sqd, sqq, Set.ncard_coe_finset, Set.ncard_coe_finset] at card
  exact (by decide : (univ.filter (fun x : NC4 => x*x = 1)).card ≠
    (univ.filter (fun x : NCQ8 => x*x = 1)).card) card

end

section

open Subgroup Finset
open scoped Pointwise

-- The earlier class-count classification and the explicit inclusions give
-- the chain of normal subgroups of S₄ used in the example.
theorem normalCalculusS4NormalLatticeChain (H : Subgroup NCS4) :
    (H.Normal ↔ H = ⊥ ∨ H = ncKleinS4 ∨ H = alternatingGroup (Fin 4) ∨ H = ⊤) ∧
    (⊥ : Subgroup NCS4) < ncKleinS4 ∧
      ncKleinS4 < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < ⊤ := by
  refine ⟨Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes H, ?_, ?_, ?_⟩
  · apply lt_of_le_of_ne bot_le
    intro e
    have mem : ncDouble12 ∈ ncKleinS4 := (by decide : ncDouble12 ∈ ncKlein)
    exact (by decide : ncDouble12 ≠ 1) (Subgroup.mem_bot.mp (e.symm ▸ mem))
  · have inc : ncKleinS4 ≤ alternatingGroup (Fin 4) := by
      intro x hx
      exact Equiv.Perm.mem_alternatingGroup.mpr
        ((by decide : ∀ x ∈ ncKlein, Equiv.Perm.sign x = 1) x hx)
    apply lt_of_le_of_ne inc
    intro e
    let x := nc12 * nc23
    have he : x ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr
      (by decide : (nc12 * nc23).sign = 1)
    have hk : x ∈ ncKleinS4 := e.symm ▸ he
    exact (by decide : nc12 * nc23 ∉ ncKlein) hk
  · apply lt_of_le_of_ne le_top
    intro e
    have mem : nc12 ∈ alternatingGroup (Fin 4) := e.symm ▸ Subgroup.mem_top nc12
    exact (by decide : nc12.sign ≠ 1) (Equiv.Perm.mem_alternatingGroup.mp mem)

theorem normalCalculusBelowSixNoDisjointNoncommuting {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 6) : ∀ x y : G, Commute x y := by
  let : IsMulCommutative G :=
    Arche.Lessons.Cosets.NormalSubgroups.groupsOfOrderLessThanSixCommutative small
  exact fun x y => IsMulCommutative.is_comm.comm x y

-- In a failed tower each of its three successive indices is at least two.
theorem normalCalculusNonnormalTowerOrderAtLeastEight {G : Type*} [Group G] [Finite G]
    (K N : Subgroup G) (inc : K ≤ N) (localNormal : (K.subgroupOf N).Normal) (normal : N.Normal) (fail : ¬ K.Normal) : 8 ≤ Nat.card G := by
  have Kbot : K ≠ ⊥ := fun h => fail (h.symm ▸ inferInstance)
  have KN : K ≠ N := fun h => fail (h.symm ▸ normal)
  have Ntop : N ≠ ⊤ := by
    intro e
    apply fail
    constructor
    intro x hx g
    have mem (a : G) : a ∈ N := e.symm ▸ Subgroup.mem_top a
    exact localNormal.conj_mem (⟨x, mem x⟩ : N) hx ⟨g, mem g⟩
  have cardK : 2 ≤ Nat.card K := by
    have nonzero : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have one : Nat.card K ≠ 1 := fun e => Kbot (Subgroup.card_eq_one.mp e)
    omega
  have twoN : 2 ≤ N.index := N.one_lt_index_of_ne_top Ntop
  have twoK : 2 ≤ K.relIndex N := by
    have nonzero : K.relIndex N ≠ 0 := Nat.card_pos.ne'
    have one : K.relIndex N ≠ 1 := fun eq => KN (le_antisymm inc (relIndex_eq_one.mp eq))
    omega
  have tower := relIndex_mul_index inc
  have c := K.card_mul_index
  rw [← tower] at c
  simpa only [c] using
    (Nat.mul_le_mul cardK (Nat.mul_le_mul twoK twoN) : 2 * (2 * 2) ≤ _)

end

section

open Subgroup Finset
open scoped Pointwise

private def exercise03AGroup : Subgroup ExerciseNCD6 :=
  exerciseNCSubgroup exerciseNCD6Half (by decide) (by decide)
private def exercise03RGroup : Subgroup ExerciseNCD6 :=
  exerciseNCSubgroup exercise03Rot (by decide) (by decide)
private def exercise03PGroup : Subgroup ExerciseNCD6 :=
  exerciseNCSubgroup exercise03P (by decide) (by decide)
private def exercise03P'Group : Subgroup ExerciseNCD6 :=
  exerciseNCSubgroup exercise03P' (by decide) (by decide)

-- The products in the modular and nondistributive cases are identified by their sizes.
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise03DihedralSixProductsByCounting :
    (exerciseNCD6N : Set ExerciseNCD6) * (exercise03AGroup : Set ExerciseNCD6) = exercise03RGroup ∧
    (exercise03PGroup : Set ExerciseNCD6) * (exercise03P'Group : Set ExerciseNCD6) = Set.univ := by
  let : exercise03AGroup.Normal := exerciseNCNormal _ _ _ (by decide)
  let : exercise03P'Group.Normal := exerciseNCNormal _ _ _ (by decide)
  have a : Nat.card exercise03AGroup = 2 := (exerciseNCCard _ _ _).trans (by decide)
  have b : Nat.card exerciseNCD6N = 3 := (exerciseNCCard _ _ _).trans (by decide)
  have r : Nat.card exercise03RGroup = 6 := (exerciseNCCard _ _ _).trans (by decide)
  have p : Nat.card exercise03PGroup = 6 := (exerciseNCCard _ _ _).trans (by decide)
  have p' : Nat.card exercise03P'Group = 6 := (exerciseNCCard _ _ _).trans (by decide)
  have i1 : Nat.card (exerciseNCD6N ⊓ exercise03AGroup : Subgroup ExerciseNCD6) = 1 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have i2 : Nat.card (exercise03PGroup ⊓ exercise03P'Group : Subgroup ExerciseNCD6) = 3 :=
    (exerciseNCCardInter _ _ _ _ _ _).trans (by decide)
  have d6 : Nat.card (⊤ : Subgroup ExerciseNCD6) = 12 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    decide
  have within : exerciseNCD6N ⊔ exercise03AGroup ≤ exercise03RGroup :=
    sup_le (by exact (by decide : exerciseNCD6Even ⊆ exercise03Rot))
      (by exact (by decide : exerciseNCD6Half ⊆ exercise03Rot))
  have da := exercise01CountAndIdentify exerciseNCD6N exercise03AGroup exercise03RGroup within
    (by rw [a, b, i1, r])
  have db := exercise01CountAndIdentify exercise03PGroup exercise03P'Group ⊤ le_top
    (by rw [p, p', i2, d6])
  exact ⟨da.2, db.2⟩

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 11(a), each conjugate lies in N and is the same size as K.
theorem exerciseFiniteUniqueInNormalParent (K N : Subgroup G) [Finite K] [normal : N.Normal]
    (incl : K ≤ N) (unique : ∀ L : Subgroup G, L ≤ N → Nat.card L = Nat.card K → L = K) :
    K.Normal := by
  constructor
  intro x hx g
  let L := K.map (MulAut.conj g).toMonoidHom
  have within : L ≤ N := by
    rintro y ⟨z, hz, rfl⟩
    exact normal.conj_mem z (incl hz) g
  have size := Nat.card_congr ((MulAut.conj g).subgroupMap K).symm.toEquiv
  have eq := unique L within size
  exact eq ▸ (show g*x*g⁻¹ ∈ L from ⟨x, hx, rfl⟩)

private theorem ncKleinCard : Nat.card ncKleinS4 = 4 := by
  have card : Nat.card ncKleinS4 = ncKlein.card := Nat.card_eq_finsetCard ncKlein
  exact card.trans (by decide)

-- Exercise 11(b), an even permutation outside the four-group has order three.
theorem exerciseA4UniqueKleinAndNormalInS4 :
    (∀ K : Subgroup NCS4, K ≤ alternatingGroup (Fin 4) → Nat.card K = 4 → K = ncKleinS4)
      ∧ ncKleinS4.Normal := by
  have unique (K : Subgroup NCS4) (even : K ≤ alternatingGroup (Fin 4)) (size : Nat.card K = 4) :
      K = ncKleinS4 := by
    have inside : K ≤ ncKleinS4 := by
      intro x hx
      have general : ∀ y : NCS4, y.sign = 1 → y ∈ ncKlein ∨ y^3 = 1 ∧ y ≠ 1 := by decide
      rcases general x (Equiv.Perm.mem_alternatingGroup.mp (even hx)) with mem | ⟨cube, notone⟩
      · exact mem
      · let k : K := ⟨x, hx⟩
        have order : orderOf x = 3 := orderOf_eq_prime (p := 3) cube notone
        have d := _root_.orderOf_dvd_natCard k
        have eq : orderOf k = orderOf x :=
          (orderOf_injective K.subtype K.subtype_injective k).symm
        rw [eq, order, size] at d
        exact False.elim ((by decide : ¬ (3 : ℕ) ∣ 4) d)
    exact eq_of_le_of_card_ge inside (by rw [ncKleinCard, size])
  refine ⟨unique, ?_⟩
  apply exerciseFiniteUniqueInNormalParent ncKleinS4 (alternatingGroup (Fin 4))
  · intro x hx
    exact Equiv.Perm.mem_alternatingGroup.mpr
      ((by decide : ∀ y : NCS4, y ∈ ncKlein → y.sign = 1) x hx)
  · intro K within size
    exact unique K within (size.trans ncKleinCard)

theorem exerciseNormalSubgroupsArePermutable (N : Subgroup G) [N.Normal] :
    ∀ K : Subgroup G, (N : Set G) * (K : Set G) = (K : Set G) * (N : Set G) :=
  fun K => (normalSubgroupPermutesWithEverySubgroup N K).symm

private def ncOtherD4Reflection : Subgroup NC4 :=
  ncCarrierSubgroup ({1, ncR*ncS} : Finset NC4) (by decide) (by decide)

-- Exercise 12(b), the two ordered products contain different quarter-turns.
theorem exerciseD4ReflectionNotPermutable :
    (ncD4Reflection : Set NC4) * (ncOtherD4Reflection : Set NC4) ≠
      (ncOtherD4Reflection : Set NC4) * (ncD4Reflection : Set NC4) := by
  have diff : ncD4K * ({1, ncR*ncS} : Finset NC4) ≠ ({1, ncR*ncS} : Finset NC4) * ncD4K := by decide
  intro eq
  apply diff
  apply Finset.coe_injective
  simp only [Finset.coe_mul]
  exact eq

theorem exerciseQuaternionAllSubgroupsPermutable (H K : Subgroup (QuaternionGroup 2)) :
    (H : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2)) =
      (K : Set (QuaternionGroup 2)) * (H : Set (QuaternionGroup 2)) := by
  let : H.Normal := Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal H
  exact exerciseNormalSubgroupsArePermutable H K

theorem exercisePermutablePrimeIndexIsNormal (H : Subgroup G) (prime : Nat.Prime H.index)
    (permute : ∀ K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    H.Normal := by
  have maximal := Arche.Lessons.Cosets.Index.primeIndexMaximalByTower prime rfl
  apply maximalPermutingConjugatesIsNormal H
  · exact ⟨maximal.1, fun K h => (maximal.2 K h.le).resolve_left (Ne.symm h.ne)⟩
  · intro g
    exact permute _

-- Exercise 13(b), combine internal commutation in each factor with commutation
-- across disjoint normal factors.
theorem exerciseDisjointAbelianNormalFactorsGiveAbelian
    (N M : Subgroup G) [N.Normal] [M.Normal] (nComm : IsMulCommutative N) (mComm : IsMulCommutative M)
    (disjoint : N ⊓ M = ⊥) (full : (N : Set G) * (M : Set G) = Set.univ) :
    IsMulCommutative G := by
  have all (x : G) : x ∈ (N : Set G) * (M : Set G) := full.symm ▸ Set.mem_univ x
  constructor
  constructor
  intro x y
  obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp (all x)
  obtain ⟨n', hn', m', hm', rfl⟩ := Set.mem_mul.mp (all y)
  let : IsMulCommutative N := nComm
  let : IsMulCommutative M := mComm
  have nn : n*n' = n'*n :=
    congrArg Subtype.val (mul_comm' (⟨n, hn⟩ : N) (⟨n', hn'⟩ : N))
  have mm : m*m' = m'*m :=
    congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) (⟨m', hm'⟩ : M))
  have nm := (disjointNormalSubgroupsCommute N M disjoint hn hm').eq
  have mn := (disjointNormalSubgroupsCommute N M disjoint hn' hm).eq.symm
  calc
    (n*m)*(n'*m') = (n*n')*(m*m') := by rw [mul_assoc, ← mul_assoc m, mn]; simp [mul_assoc]
    _ = (n'*n)*(m'*m) := by rw [nn, mm]
    _ = (n'*m')*(n*m) := by
      simp only [mul_assoc]
      rw [← mul_assoc n m' m, nm, mul_assoc m' n]

-- The minimal order can also be bounded without a classification: otherwise
-- the intersection is trivial, one factor contains the other, or the two
-- factors and their intersection are each at least twice as large as needed.
theorem exerciseNonabelianProductOfAbelianNormalsOrderAtLeastEight [Finite G]
    (N M : Subgroup G) [N.Normal] [M.Normal] (nComm : IsMulCommutative N) (mComm : IsMulCommutative M)
    (notAbelian : ¬ IsMulCommutative G) (full : (N : Set G) * (M : Set G) = Set.univ) :
    8 ≤ Nat.card G := by
  have ne : N ⊓ M ≠ ⊥ := fun h =>
    notAbelian (exerciseDisjointAbelianNormalFactorsGiveAbelian N M nComm mComm h full)
  have noN : N ≠ ⊤ := by
    intro nt
    subst N
    exact notAbelian (MulEquiv.isMulCommutative Subgroup.topEquiv |>.mp nComm)
  have noM : M ≠ ⊤ := by
    intro mt
    subst M
    exact notAbelian (MulEquiv.isMulCommutative Subgroup.topEquiv |>.mp mComm)
  have properN : 2 ≤ N.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨N.index_ne_zero_of_finite, fun k => noN (index_eq_one.mp k)⟩
  have properM : 2 ≤ M.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨M.index_ne_zero_of_finite, fun k => noM (index_eq_one.mp k)⟩
  have int : 2 ≤ Nat.card (N ⊓ M : Subgroup G) := by
    have pos : 0 < Nat.card (N ⊓ M : Subgroup G) := Nat.card_pos
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨pos.ne', fun o => ne (card_eq_one.mp o)⟩
  have rel : N.relIndex M = N.index := by
    have J : N ⊔ M = ⊤ := SetLike.coe_injective
      (((subgroupTimesNormalByMovingFactors N M).2.2.1).trans full)
    rw [← Subgroup.relIndex_sup_left M N, J, relIndex_top_right]
  have L := Subgroup.relIndex_mul_card (H := N) (K := M)
  rw [rel] at L
  have factor : N.index * Nat.card (N ⊓ M : Subgroup G) * M.index = Nat.card G := by
    rw [L, M.card_mul_index]
  have oom := Nat.mul_le_mul (Nat.mul_le_mul properN int) properM
  rwa [factor] at oom

-- Exercise 15(b), conjugation by (14) exchanges the two point stabilizers;
-- their common elements fix 1 and 4, so the product has 6·6/2 elements.
private abbrev nc15Stab (i : Fin 4) : Subgroup NCS4 := MulAction.stabilizer NCS4 i

theorem exerciseTwoPointStabilizersConjugateProductEighteen :
    let H := nc15Stab 3
    let K := Conjugation.conjugateSubgroupByImage (Equiv.swap (0 : Fin 4) 3) H
    K = nc15Stab 0 ∧ K ≠ H ∧ ((H : Set NCS4) * (K : Set NCS4)).ncard = 18 := by
  dsimp only
  have eq : Conjugation.conjugateSubgroupByImage (Equiv.swap (0 : Fin 4) 3) (nc15Stab 3) = nc15Stab 0 := by
    ext x
    change x ∈ Conjugation.conjugateSubset (Equiv.swap (0 : Fin 4) 3) (nc15Stab 3 : Set NCS4) ↔ x 0 = 0
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y 3 = 3 at hy
      simp only [Conjugation.conjugateElement, Equiv.Perm.mul_apply,
        Equiv.swap_inv, Equiv.swap_apply_left, hy, Equiv.swap_apply_right]
    · intro hx
      let g : NCS4 := Equiv.swap 0 3
      refine ⟨g⁻¹*x*g, ?_, ?_⟩
      · change (g⁻¹*x*g) 3 = 3
        simp [g, Equiv.Perm.mul_apply, hx]
      · change g * (g⁻¹ * x * g) * g⁻¹ = x
        group
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    intro same
    have mem : Equiv.swap (0 : Fin 4) 1 ∈ nc15Stab 3 := by decide
    exact (by decide : Equiv.swap (0 : Fin 4) 1 ∉ nc15Stab 0) (same.symm ▸ mem)
  · rw [eq]
    have count (i : Fin 4) (hi : i = 0 ∨ i = 3) : Nat.card (nc15Stab i) = 6 := by
      have carrier : ((nc15Stab i : Subgroup NCS4) : Set NCS4) =
          ↑(Finset.univ.filter (fun x : NCS4 => x i = i)) := by
        ext x
        simp [nc15Stab, MulAction.mem_stabilizer_iff]
      apply (show Nat.card (nc15Stab i) = _ from
        congrArg Set.ncard carrier).trans
      rcases hi with rfl | rfl <;> rw [Set.ncard_coe_finset] <;> decide
    have meet : Nat.card (nc15Stab 3 ⊓ nc15Stab 0 : Subgroup NCS4) = 2 := by
      have set : ((nc15Stab 3 ⊓ nc15Stab 0 : Subgroup NCS4) : Set NCS4) =
          ↑({1, Equiv.swap 1 2} : Finset NCS4) := by
        ext x
        exact (by decide : ∀ x : NCS4, (x 3 = 3 ∧ x 0 = 0) ↔
          x ∈ ({1, Equiv.swap 1 2} : Finset NCS4)) x
      exact (congrArg Set.ncard set).trans (by rw [Set.ncard_coe_finset]; decide)
    have c := (SubgroupProducts.productCountByMultiplicationFibres (nc15Stab 3) (nc15Stab 0)).2
    rw [count 0 (Or.inl rfl), count 3 (Or.inr rfl), meet] at c
    exact c

end

section

open Subgroup

private def nc14MinimalIndex {k : ℕ} {U : Type*} [DecidableEq U]
    (F : Fin k → Finset U) (bottom i : Fin k) : Prop :=
  i ≠ bottom ∧ ∀ j, F j ⊆ F i → j = bottom ∨ j = i

private def nc14MaximalIndex {k : ℕ} {U : Type*} [DecidableEq U]
    (F : Fin k → Finset U) (top i : Fin k) : Prop :=
  i ≠ top ∧ ∀ j, F i ⊆ F j → j = i ∨ j = top

-- Read the extrema from the exact list of normal carriers in the preceding
-- square and quaternion lattices. Index 0 is trivial and index 5 is ambient.
private def nc14D4 := ![{1}, ncD4Z, ncD4R, ncD4V, ncD4V', Finset.univ]
private def nc14Q8 := ![{1}, ncQ8Z, ncQ8Mid ncQ8i, ncQ8Mid ncQ8j, ncQ8Mid ncQ8k, Finset.univ]

theorem exerciseD4AndQ8NormalExtrema :
    (∀ i : Fin 6, nc14MinimalIndex nc14D4 0 i ↔ i = 1) ∧
    (∀ i : Fin 6, nc14MaximalIndex nc14D4 5 i ↔ i = 2 ∨ i = 3 ∨ i = 4) ∧
    (∀ i : Fin 6, nc14MinimalIndex nc14Q8 0 i ↔ i = 1) ∧
    (∀ i : Fin 6, nc14MaximalIndex nc14Q8 5 i ↔ i = 2 ∨ i = 3 ∨ i = 4) := by
  unfold nc14MinimalIndex nc14MaximalIndex
  exact ⟨by decide, by decide, by decide, by decide⟩

private def nc14Min {U : Type*} [Group U] (H : Subgroup U) : Prop :=
  H.Normal ∧ H ≠ ⊥ ∧ ∀ K : Subgroup U, K.Normal → K ≤ H → K = ⊥ ∨ K = H

private def nc14Max {U : Type*} [Group U] (H : Subgroup U) : Prop :=
  H.Normal ∧ H ≠ ⊤ ∧ ∀ K : Subgroup U, K.Normal → H ≤ K → K = H ∨ K = ⊤

private def nc14A4Klein : Subgroup (alternatingGroup (Fin 4)) :=
  ncKleinS4.subgroupOf (alternatingGroup (Fin 4))

theorem exerciseA4NormalExtrema (H : Subgroup (alternatingGroup (Fin 4))) :
    (nc14Min H ↔ H = nc14A4Klein) ∧ (nc14Max H ↔ H = nc14A4Klein) := by
  have classify (K : Subgroup (alternatingGroup (Fin 4))) :
      K.Normal ↔ K = ⊥ ∨ K = nc14A4Klein ∨ K = ⊤ :=
    Arche.Lessons.Cosets.NormalSubgroups.exercise07AlternatingFourNormals K
  have kleinNorm : nc14A4Klein.Normal := (classify _).mpr (Or.inr (Or.inl rfl))
  have small : (⊥ : Subgroup (alternatingGroup (Fin 4))) < nc14A4Klein := by
    apply lt_of_le_of_ne bot_le
    intro eq
    have mem : ncA4A ∈ nc14A4Klein := by
      change ncDouble12 ∈ ncKlein
      decide
    exact (by decide : ncA4A ≠ 1) (Subgroup.mem_bot.mp (eq.symm ▸ mem))
  have large : nc14A4Klein < (⊤ : Subgroup (alternatingGroup (Fin 4))) := by
    apply lt_of_le_of_ne le_top
    intro eq
    let x := nc12 * nc23
    let a : alternatingGroup (Fin 4) := ⟨x, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have mem : a ∈ nc14A4Klein := eq.symm ▸ Subgroup.mem_top a
    exact (by decide : x ∉ ncKlein) mem
  constructor
  · constructor
    · rintro ⟨normal, nbot, lower⟩
      rcases (classify H).mp normal with rfl | rfl | rfl
      · exact (nbot rfl).elim
      · rfl
      · rcases lower _ kleinNorm le_top with bad | bad
        · exact (small.ne bad.symm).elim
        · exact (large.ne bad).elim
    · rintro rfl
      refine ⟨kleinNorm, small.ne.symm, ?_⟩
      intro K k normle
      rcases (classify K).mp k with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (large.not_ge normle).elim
  · constructor
    · rintro ⟨normal, ntop, upper⟩
      rcases (classify H).mp normal with rfl | rfl | rfl
      · rcases upper _ kleinNorm bot_le with bad | bad
        · exact (small.ne bad.symm).elim
        · exact (large.ne bad).elim
      · rfl
      · exact (ntop rfl).elim
    · rintro rfl
      refine ⟨kleinNorm, large.ne, ?_⟩
      intro K k normle
      rcases (classify K).mp k with rfl | rfl | rfl
      · exact (small.not_ge normle).elim
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem exerciseS4NormalExtrema (H : Subgroup NCS4) :
    (nc14Min H ↔ H = ncKleinS4) ∧ (nc14Max H ↔ H = alternatingGroup (Fin 4)) := by
  let A := alternatingGroup (Fin 4)
  have small := (normalCalculusS4NormalLatticeChain H).2.1
  have middle := (normalCalculusS4NormalLatticeChain H).2.2.1
  have large := (normalCalculusS4NormalLatticeChain H).2.2.2
  have classify (K : Subgroup NCS4) : K.Normal ↔ K = ⊥ ∨ K = ncKleinS4 ∨ K = A ∨ K = ⊤ :=
    (normalCalculusS4NormalLatticeChain K).1
  have normalV : ncKleinS4.Normal := (classify _).mpr (Or.inr (Or.inl rfl))
  have normalA : A.Normal := (classify _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  constructor
  · constructor
    · rintro ⟨normal, nbot, lower⟩
      rcases (classify H).mp normal with rfl | rfl | rfl | rfl
      · exact (nbot rfl).elim
      · rfl
      · rcases lower _ normalV middle.le with bad | bad
        · exact (small.ne bad.symm).elim
        · exact (middle.ne bad).elim
      · rcases lower _ normalV le_top with bad | bad
        · exact (small.ne bad.symm).elim
        · exact ((middle.trans large).ne bad).elim
    · rintro rfl
      refine ⟨normalV, small.ne.symm, ?_⟩
      intro K k normle
      rcases (classify K).mp k with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (middle.not_ge normle).elim
      · exact ((middle.trans large).not_ge normle).elim
  · constructor
    · rintro ⟨normal, ntop, upper⟩
      rcases (classify H).mp normal with rfl | rfl | rfl | rfl
      · rcases upper _ normalA bot_le with bad | bad
        · exact ((small.trans middle).ne bad.symm).elim
        · exact (large.ne bad).elim
      · rcases upper _ normalA middle.le with bad | bad
        · exact (middle.ne bad.symm).elim
        · exact (large.ne bad).elim
      · rfl
      · exact (ntop rfl).elim
    · rintro rfl
      refine ⟨normalA, large.ne, ?_⟩
      intro K k normle
      rcases (classify K).mp k with rfl | rfl | rfl | rfl
      · exact ((small.trans middle).not_ge normle).elim
      · exact (middle.not_ge normle).elim
      · exact Or.inl rfl
      · exact Or.inr rfl

-- The two prime-order carriers and the three order-six carriers are the
-- extreme non-endpoint entries of the exact inclusion table for Exercise 3.
theorem exerciseD6NormalExtrema :
    (∀ i : Fin 7, nc14MinimalIndex exercise03Lattice 0 i ↔ i = 1 ∨ i = 2) ∧
    (∀ i : Fin 7, nc14MaximalIndex exercise03Lattice 6 i ↔ i = 3 ∨ i = 4 ∨ i = 5) := by
  unfold nc14MinimalIndex nc14MaximalIndex
  simp only [exercise03DihedralSixExactInclusions.2]
  exact ⟨by decide, by decide⟩

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private def nc17i : QuaternionGroup 2 := QuaternionGroup.a 1
private def nc17j : QuaternionGroup 2 := QuaternionGroup.xa 0

private theorem nc17iOrder : orderOf nc17i = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  exact ⟨by decide, fun m hm hmp =>
    (by decide : ∀ t : Fin 4, 0 < t.val → nc17i^t.val ≠ 1) ⟨m, hm⟩ hmp⟩

private theorem nc17CongruenceConflict {A : Type*} [Group A] (c : A) (order : orderOf c = 4) :
    (nc17i⁻¹, c) ∉ zpowers (nc17i, c) := by
  intro hi
  obtain ⟨t, ht⟩ := mem_zpowers_iff.mp hi
  have ht1 : nc17i ^ t = nc17i⁻¹ := congrArg Prod.fst ht
  have ht2 : c ^ t = c ^ (1 : ℤ) := by
    simpa only [zpow_one] using (show c ^ t = c from congrArg Prod.snd ht)
  rw [← zpow_neg_one nc17i, zpow_eq_zpow_iff_modEq, nc17iOrder] at ht1
  rw [zpow_eq_zpow_iff_modEq, order] at ht2
  exact (by decide : ¬ (-(1 : ℤ)) ≡ 1 [ZMOD 4]) (ht1.symm.trans ht2)

-- Exercise 17(a),(b). First the stated conjugation is a failure inside
-- Q₈ × ⟨c⟩ itself, then restrict conjugators to deduce failure in Q₈ × A.
theorem quaternionWithOrderFourHasNonnormalCyclicSubgroup {A : Type*} [Group A]
    (c : A) (order : orderOf c = 4) :
    let H := zpowers (nc17i, c)
    let L := (⊤ : Subgroup (QuaternionGroup 2)).prod (zpowers c)
    H ≤ L ∧ ¬ (H.subgroupOf L).Normal ∧ ¬ H.Normal := by
  let x := (nc17i, c)
  let H := zpowers x
  let L := (⊤ : Subgroup (QuaternionGroup 2)).prod (zpowers c)
  have incl : H ≤ L := zpowers_le.mpr ⟨Subgroup.mem_top _, mem_zpowers c⟩
  have notNormal : ¬ (H.subgroupOf L).Normal := by
    intro normal
    let xL : L := ⟨x, incl (mem_zpowers _)⟩
    let g : L := ⟨(nc17j, 1), ⟨Subgroup.mem_top _, (zpowers c).one_mem⟩⟩
    have mem : xL ∈ H.subgroupOf L := mem_zpowers _
    have h := normal.conj_mem xL mem g
    change (nc17j * nc17i * nc17j⁻¹, 1*c*1⁻¹) ∈ H at h
    rw [show nc17j * nc17i * nc17j⁻¹ = nc17i⁻¹ by decide, inv_one, mul_one, one_mul] at h
    exact nc17CongruenceConflict c order h
  exact ⟨incl, notNormal, nonnormalityExtendsAmbientGroup H L notNormal⟩

theorem exerciseQuaternionCyclicFourConcrete :
    let c := Multiplicative.ofAdd (1 : ZMod 4)
    Nat.card (zpowers (nc17i, c)) = 4 ∧ ¬ (zpowers (nc17i, c)).Normal := by
  let c := Multiplicative.ofAdd (1 : ZMod 4)
  have order : orderOf c = 4 := ZMod.addOrderOf_one _
  refine ⟨?_, (quaternionWithOrderFourHasNonnormalCyclicSubgroup c order).2.2⟩
  rw [Nat.card_zpowers, Prod.orderOf_mk, nc17iOrder, order]
  decide

theorem exerciseQuaternionTimesCyclicHamiltonianExactly {n : ℕ} [NeZero n] :
    ((∀ H : Subgroup (QuaternionGroup 2 × Multiplicative (ZMod n)), H.Normal) ∧
      ¬ IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod n))) ↔ ¬ 4 ∣ n := by
  constructor
  · intro h dv
    obtain ⟨m, rfl⟩ := dv
    have mp : m ≠ 0 := by
      intro z
      exact NeZero.ne (4 * m) (by simp [z])
    let c := Multiplicative.ofAdd (m : ZMod (4*m))
    have order : orderOf c = 4 := by
      change addOrderOf (m : ZMod (4*m)) = 4
      rw [ZMod.addOrderOf_coe m (NeZero.ne _), Nat.gcd_eq_right (dvd_mul_left m 4),
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero mp)]
    exact (quaternionWithOrderFourHasNonnormalCyclicSubgroup c order).2.2 (h.1 _)
  · intro no
    refine ⟨quaternionProductSubgroupsAreNormal (fun x hx => no (hx.trans ?_)), ?_⟩
    · exact (show orderOf x ∣ Nat.card (Multiplicative (ZMod n)) from _root_.orderOf_dvd_natCard x)
        |> fun h => by simpa [Nat.card_eq_fintype_card, ZMod.card] using h
    · intro ab
      let : IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod n)) := ab
      obtain ⟨a, b, neq⟩ := quaternionProductNoncommutative (A := Multiplicative (ZMod n))
      exact neq (mul_comm' _ _)

-- Exercise 19, the meet with a normal subgroup stays normal; minimality then
-- gives containment or the trivial intersection, leading to commutation.
def IsMinimalNormalSubgroup (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

theorem exerciseMinimalNormalMeetDichotomy (N M : Subgroup G)
    (minimal : IsMinimalNormalSubgroup N) [M.Normal] : N ≤ M ∨ N ⊓ M = ⊥ := by
  let : N.Normal := minimal.1
  have norm : (N ⊓ M).Normal := by
    constructor
    intro x hx g
    exact ⟨Normal.conj_mem x hx.1 g, Normal.conj_mem x hx.2 g⟩
  rcases minimal.2.2 (N ⊓ M) norm inf_le_left with trivial | eq
  · exact Or.inr trivial
  · exact Or.inl (eq ▸ (inf_le_right : N ⊓ M ≤ M))

theorem exerciseDifferentMinimalNormalsCommute (N M : Subgroup G)
    (nMinimal : IsMinimalNormalSubgroup N) (mMinimal : IsMinimalNormalSubgroup M)
    (different : N ≠ M) (n m : G) (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  let : N.Normal := nMinimal.1
  let : M.Normal := mMinimal.1
  rcases exerciseMinimalNormalMeetDichotomy N M nMinimal with includes | disjoint
  · exact ((mMinimal.2.2 N nMinimal.1 includes).elim nMinimal.2.1 different).elim
  · exact disjointNormalSubgroupsCommute N M disjoint hn hm

theorem exerciseNormalityTransitiveCounterexampleA4 :
    ¬ NormalityIsTransitive (alternatingGroup (Fin 4)) := by
  intro transitive
  obtain ⟨h, nk, n, failure, _⟩ := normalCalculusAlternatingTower
  exact failure (transitive _ _ h n nk)

theorem exerciseSubgroupBelowCyclicNormalIsNormal (N K : Subgroup G)
    [N.Normal] [IsCyclic N] (below : K ≤ N) : K.Normal :=
  subgroupOfNormalCyclicByUniqueness N K below

theorem exerciseSubgroupOfSubgroupBelowCyclicNormalIsNormal (N K H : Subgroup G)
    [N.Normal] [IsCyclic N] (Kbelow : K ≤ N) (Hbelow : H ≤ K) : H.Normal :=
  exerciseSubgroupBelowCyclicNormalIsNormal N H (Hbelow.trans Kbelow)

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 18(b), the ambient normal subgroup is either the whole group or cyclic.
theorem normalityTransitiveOfProperNormalsCyclic
    (cyclic : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → IsCyclic N) :
    NormalityIsTransitive G := by
  intro K N incl normalN normalK
  by_cases eq : N = ⊤
  · subst N
    let f : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
    have equality : (K.subgroupOf ⊤).map f.toMonoidHom = K := map_subgroupOf_eq_of_le le_top
    exact equality ▸ normalK.map _ f.surjective
  · let : N.Normal := normalN
    let : IsCyclic N := cyclic N normalN eq
    exact subgroupOfNormalCyclicByUniqueness N K incl

theorem normalityTransitiveOfDedekind (normal : ∀ H : Subgroup G, H.Normal) :
    NormalityIsTransitive G :=
  fun K _ _ _ _ => normal K

theorem abelianNormalityIsTransitive {A : Type*} [CommGroup A] :
    NormalityIsTransitive A :=
  normalityTransitiveOfDedekind (fun _ => inferInstance)

theorem cyclicProperNormalSubgroups [IsCyclic G] (N : Subgroup G) :
    IsCyclic N := inferInstance

theorem properSubgroupOfPrimeSquaredOrderCyclic {p : ℕ} [Finite G] (prime : Nat.Prime p)
    (card : Nat.card G = p^2) (H : Subgroup G) (proper : H ≠ ⊤) : IsCyclic H := by
  have dvd : Nat.card H ∣ p^2 := card ▸ H.card_subgroup_dvd_card
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow prime).mp dvd
  have ne : Nat.card H ≠ p^2 := by
    intro h
    exact proper (eq_top_of_card_eq H (h.trans card.symm))
  interval_cases k
  · let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    infer_instance
  · let : Fact p.Prime := ⟨prime⟩
    exact isCyclic_of_prime_card (p := p) (by simpa using hcard)
  · exact (ne hcard).elim

private def ncFiniteSubgroupCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S * S = S ∧ S⁻¹ = S

private def ncFiniteNormalCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  (ncFiniteSubgroupCarriers G).filter fun S => ∀ g : G, S.image (MulAut.conj g) = S

private theorem ncActualSubgroupCarrier [Fintype G] [DecidableEq G] (H : Subgroup G) :
    ∃ S : Finset G, (S : Set G) = H ∧ S ∈ ncFiniteSubgroupCarriers G := by
  let S := (Set.toFinite (H : Set G)).toFinset
  have carrier : (S : Set G) = H := (Set.toFinite (H : Set G)).coe_toFinset
  refine ⟨S, carrier, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
  have one : (1 : G) ∈ S := by
    change (1 : G) ∈ (S : Set G)
    rw [carrier]
    exact H.one_mem
  refine ⟨one, ?_, ?_⟩
  · apply Finset.coe_injective
    rw [Finset.coe_mul, carrier]
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact H.mul_mem ha hb
    · intro hx
      exact ⟨1, H.one_mem, x, hx, one_mul x⟩
  · apply Finset.coe_injective
    rw [Finset.coe_inv, carrier]
    ext x
    exact H.inv_mem_iff

private theorem ncActualNormalCarrier [Fintype G] [DecidableEq G] (H : Subgroup G) (norm : H.Normal) :
    ∃ S : Finset G, (S : Set G) = H ∧ S ∈ ncFiniteNormalCarriers G := by
  obtain ⟨S, carrier, actual⟩ := ncActualSubgroupCarrier H
  refine ⟨S, carrier, Finset.mem_filter.mpr ⟨actual, ?_⟩⟩
  intro g
  apply Finset.coe_injective
  rw [Finset.coe_image, carrier]
  exact congrArg (fun K : Subgroup G => (K : Set G)) ((normal_iff_map_conj_eq.mp norm) g)

private def ncSmallPowers {U : Type*} [Group U] [DecidableEq U] (g : U) (n : ℕ) : Finset U :=
  (Finset.range n).image (g ^ ·)

private theorem ncSmallPowersAreZPowers {U : Type*} [Group U] [DecidableEq U] (g : U) (n : ℕ)
    (size : orderOf g = n) (pos : 0 < n) :
    (ncSmallPowers g n : Set U) = zpowers g := by
  ext x
  have finite : IsOfFinOrder g := orderOf_pos_iff.mp (size.symm ▸ pos)
  have how := finite.mem_zpowers_iff_mem_range_orderOf (y := x)
  rw [size] at how
  exact how.symm

private theorem ncCyclicOfSmallPowers [DecidableEq G] (H : Subgroup G) (g : G) (n : ℕ)
    (carrier : (ncSmallPowers g n : Set G) = H)
    (size : orderOf g = n) (pos : 0 < n) : IsCyclic H := by
  have eq := (ncSmallPowersAreZPowers g n size pos).symm.trans carrier
  have h := SetLike.coe_injective eq
  rw [← h]
  infer_instance

private abbrev NC18S3 := Equiv.Perm (Fin 3)
private def nc18s3rot : NC18S3 := List.formPerm [0,1,2]

private theorem nc18S3NormalList :
    ncFiniteNormalCarriers NC18S3 = {{1}, ncSmallPowers nc18s3rot 3, Finset.univ} := by
  decide +kernel

-- The indicated x and y generate the dicyclic presentation and all the subgroups
-- in the lesson are returned by the subgroup and conjugation tests.
private abbrev NC18Dic := QuaternionGroup 3
private def nc18x : NC18Dic := QuaternionGroup.a 2
private def nc18y : NC18Dic := QuaternionGroup.xa 0
private def nc18dicZ := ncSmallPowers (nc18y^2) 2
private def nc18dicC3 := ncSmallPowers nc18x 3
private def nc18dicC6 := ncSmallPowers (nc18x * nc18y^2) 6
private def nc18dic4 (i : ℕ) := ncSmallPowers (nc18x^i * nc18y) 4

private def nc18DicyclicList : Finset (Finset NC18Dic) :=
  {{1}, nc18dicZ, nc18dicC3, nc18dicC6, nc18dic4 0, nc18dic4 1, nc18dic4 2, Finset.univ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem nc18DicyclicListExact : ncFiniteSubgroupCarriers NC18Dic = nc18DicyclicList := by
  ext S
  constructor
  · intro hs
    obtain ⟨_, one, mul, _⟩ := Finset.mem_filter.mp hs
    have facts : ∀ T : nc18DicyclicList, ∀ x : NC18Dic, x ∉ T.val →
        (T.val * ncSmallPowers x 6)^2 ∈ nc18DicyclicList ∧
          T.val ⊂ (T.val * ncSmallPowers x 6)^2 := by decide
    let candidates := nc18DicyclicList.filter (· ⊆ S)
    have nonempty : candidates.Nonempty := by
      exact ⟨{1}, Finset.mem_filter.mpr ⟨by decide, Finset.singleton_subset_iff.mpr one⟩⟩
    obtain ⟨T, ht, max⟩ := candidates.exists_max_image Finset.card nonempty
    obtain ⟨listed, inc⟩ := Finset.mem_filter.mp ht
    have e : S = T := by
      apply Finset.Subset.antisymm ?_ inc
      intro x hx
      by_contra absent
      let U := (T * ncSmallPowers x 6)^2
      have ⟨lu, proper⟩ : U ∈ nc18DicyclicList ∧ T ⊂ U := facts ⟨T, listed⟩ x absent
      have allPowers (i : ℕ) : x^i ∈ S := by
        induction i with
        | zero => simpa only [pow_zero] using one
        | succ i ih =>
          have hm : x^i * x ∈ S * S := Finset.mem_mul.mpr ⟨_, ih, _, hx, rfl⟩
          simpa only [mul, pow_succ] using hm
      have cp : ncSmallPowers x 6 ⊆ S := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact allPowers i
      have inc' : T * ncSmallPowers x 6 ⊆ S :=
        (Finset.mul_subset_mul inc cp).trans (le_of_eq mul)
      have inside : U ⊆ S := by
        dsimp only [U]
        rw [pow_two]
        exact (Finset.mul_subset_mul inc' inc').trans (le_of_eq mul)
      have bound := max U (Finset.mem_filter.mpr ⟨lu, inside⟩)
      exact (not_lt_of_ge bound) (Finset.card_lt_card proper)
    exact e.symm ▸ listed
  · intro h
    obtain ⟨one, mul, inv⟩ := (by decide :
      ∀ T : nc18DicyclicList, 1 ∈ T.val ∧ T.val * T.val = T.val ∧ T.val⁻¹ = T.val) ⟨S, h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), one, mul, inv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exerciseDicyclicThreeExactFiniteSubgroups :
    Nat.card NC18Dic = 12 ∧ nc18x^3 = 1 ∧ nc18y^4 = 1 ∧
    nc18y * nc18x * nc18y⁻¹ = nc18x⁻¹ ∧
    (∀ g : NC18Dic, g * nc18y^2 = nc18y^2 * g) ∧
    ncFiniteSubgroupCarriers NC18Dic =
      {{1}, nc18dicZ, nc18dicC3, nc18dicC6, nc18dic4 0, nc18dic4 1, nc18dic4 2, Finset.univ} ∧
    ncFiniteNormalCarriers NC18Dic = {{1}, nc18dicZ, nc18dicC3, nc18dicC6, Finset.univ} ∧
    (nc18dic4 0).image (MulAut.conj nc18x) = nc18dic4 2 ∧
    (nc18dic4 2).image (MulAut.conj nc18x) = nc18dic4 1 ∧
    (nc18dic4 1).image (MulAut.conj nc18x) = nc18dic4 0 := by
  have normalList : ncFiniteNormalCarriers NC18Dic =
      {{1}, nc18dicZ, nc18dicC3, nc18dicC6, Finset.univ} := by
    unfold ncFiniteNormalCarriers
    rw [nc18DicyclicListExact]
    decide
  rw [Nat.card_eq_fintype_card]
  exact ⟨by decide, by decide, by decide, by decide, by decide, nc18DicyclicListExact,
    normalList, by decide, by decide, by decide⟩

private theorem nc18ProperNormalS3 (H : Subgroup NC18S3)
    (normal : H.Normal) (proper : H ≠ ⊤) : IsCyclic H := by
  obtain ⟨S, h, hnorm⟩ := ncActualNormalCarrier H normal
  rw [nc18S3NormalList] at hnorm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnorm
  rcases hnorm with rfl | rfl | rfl
  · have eq : H = ⊥ := SetLike.coe_injective (h.symm.trans (by simp))
    rw [eq]
    infer_instance
  · apply ncCyclicOfSmallPowers H nc18s3rot 3 h
    · exact orderOf_eq_prime (p := 3) (by decide) (by decide)
    · decide
  · exact (proper (SetLike.coe_injective (h.symm.trans Finset.coe_univ))).elim

private theorem nc18ProperNormalDic (H : Subgroup NC18Dic)
    (normal : H.Normal) (proper : H ≠ ⊤) : IsCyclic H := by
  obtain ⟨S, h, hnorm⟩ := ncActualNormalCarrier H normal
  rw [exerciseDicyclicThreeExactFiniteSubgroups.2.2.2.2.2.2.1] at hnorm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnorm
  rcases hnorm with rfl | rfl | rfl | rfl | rfl
  · have eq : H = ⊥ := SetLike.coe_injective (h.symm.trans (by simp))
    rw [eq]
    infer_instance
  · apply ncCyclicOfSmallPowers H (nc18y^2) 2 h
    · exact orderOf_eq_prime (p := 2) (by decide) (by decide)
    · decide
  · apply ncCyclicOfSmallPowers H nc18x 3 h
    · exact orderOf_eq_prime (p := 3) (by decide) (by decide)
    · decide
  · apply ncCyclicOfSmallPowers H (nc18x * nc18y^2) 6 h
    · apply (orderOf_eq_iff (by decide : 0 < 6)).mpr
      exact ⟨by decide, fun i hi hi0 =>
        (by decide : ∀ j : Fin 6, 0 < j.val → (nc18x * nc18y^2)^j.val ≠ 1) ⟨i, hi⟩ hi0⟩
    · decide
  · exact (proper (SetLike.coe_injective (h.symm.trans Finset.coe_univ))).elim

-- Exercise 18(a), the named transitive models. The two D₆ parity groups are
-- odd D₃ groups by the explicit even subgroup equivalence used in Exercise 20.
theorem exerciseNormalityTransitiveSmallNonabelianPositive :
    NormalityIsTransitive NC18S3 ∧ NormalityIsTransitive (DihedralGroup 5) ∧
    NormalityIsTransitive (QuaternionGroup 2) ∧ NormalityIsTransitive (DihedralGroup 6) ∧
    NormalityIsTransitive NC18Dic := by
  refine ⟨normalityTransitiveOfProperNormalsCyclic nc18ProperNormalS3,
    dihedralNormalityTransitiveOfNoFour (by decide), ?_,
    dihedralNormalityTransitiveOfNoFour (by decide),
    normalityTransitiveOfProperNormalsCyclic nc18ProperNormalDic⟩
  apply normalityTransitiveOfDedekind
  intro H
  let f : QuaternionGroup 2 ≃* QuaternionGroup 2 × Multiplicative (ZMod 1) :=
    (MulEquiv.prodUnique (M := QuaternionGroup 2) (N := Multiplicative (ZMod 1))).symm
  have all := quaternionProductSubgroupsAreNormal (A := Multiplicative (ZMod 1)) (fun a h => by
    have e : a = 1 := Subsingleton.elim _ _
    rw [e, orderOf_one] at h
    exact (by decide : ¬ (4 : ℕ) ∣ 1) h) (H.map f.toMonoidHom)
  exact f.normal_map_iff.mp all

theorem exerciseD4NormalityNotTransitive : ¬ NormalityIsTransitive (DihedralGroup 4) :=
  dihedralNormalityNotTransitiveOfFour (by decide)

end

section

open Subgroup

-- Exercise 18's failure when the cyclic factor has an element of order three.
theorem symmetricThreeProductNormalityFailsWithThirdRoot (A : Type*) [CommGroup A]
    (c : A) (order : orderOf c = 3) : ¬ NormalityIsTransitive (Equiv.Perm (Fin 3) × A) := by
  intro transitive
  let a := ncS3Cycle
  let s := ncS3T12
  let N := (alternatingGroup (Fin 3)).prod (⊤ : Subgroup A)
  let K := zpowers (a, c)
  have incl : K ≤ N :=
    zpowers_le.mpr ⟨Equiv.Perm.mem_alternatingGroup.mpr (by decide : ncS3Cycle.sign = 1), mem_top c⟩
  have nNormal : N.Normal := inferInstance
  have comm : ∀ x y : alternatingGroup (Fin 3), x * y = y * x := by decide
  have localNormal : (K.subgroupOf N).Normal := by
    constructor
    intro x hx g
    have eq : (g : Equiv.Perm (Fin 3) × A) * x = (x : Equiv.Perm (Fin 3) × A) * g := by
      exact Prod.ext (congrArg Subtype.val
        (comm ⟨g.val.1, g.property.1⟩ ⟨x.val.1, x.property.1⟩)) (mul_comm _ _)
    change (g : Equiv.Perm (Fin 3) × A) * x * (g : Equiv.Perm (Fin 3) × A)⁻¹ ∈ K
    rw [eq, mul_inv_cancel_right]
    exact hx
  have globalNormal := transitive K N incl nNormal localNormal
  have conjugate := globalNormal.conj_mem (a, c) (mem_zpowers _) (s, (1 : A))
  change (s * a * s⁻¹, 1 * c * 1⁻¹) ∈ K at conjugate
  rw [show s * a * s⁻¹ = a⁻¹ by decide, inv_one, mul_one, one_mul] at conjugate
  obtain ⟨t, ht⟩ := mem_zpowers_iff.mp conjugate
  have ht1 : a ^ t = a⁻¹ := congrArg Prod.fst ht
  have ht2 : c ^ t = c := congrArg Prod.snd ht
  have aOrder : orderOf a = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  rw [← zpow_neg_one a, zpow_eq_zpow_iff_modEq, aOrder] at ht1
  have ht2' : c ^ t = c ^ (1 : ℤ) := by simpa using ht2
  rw [zpow_eq_zpow_iff_modEq, order] at ht2'
  exact (by decide : ¬ (-(1 : ℤ)) ≡ 1 [ZMOD 3]) (ht1.symm.trans ht2')

theorem symmetricThreeCyclicProductNormalityFailsOfThreeDvd (n : ℕ) [NeZero n]
    (dvd : 3 ∣ n) :
    ¬ NormalityIsTransitive (Equiv.Perm (Fin 3) × Multiplicative (ZMod n)) := by
  obtain ⟨m, rfl⟩ := dvd
  have mp : m ≠ 0 := by
    intro z
    exact NeZero.ne (3 * m) (by simp [z])
  let c := Multiplicative.ofAdd (m : ZMod (3 * m))
  apply symmetricThreeProductNormalityFailsWithThirdRoot _ c
  change addOrderOf (m : ZMod (3 * m)) = 3
  rw [ZMod.addOrderOf_coe m (NeZero.ne _), Nat.gcd_eq_right (dvd_mul_left m 3),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero mp)]

end

section

open Subgroup MulOpposite
open scoped Pointwise

-- In the dihedral entries of the small-group check, use the same test with
-- two-element subgroups as in the order-16 counterexample.
theorem dihedralPermutableSubgroupsNormal (n : ℕ) (H : Subgroup (DihedralGroup n))
    (permutes : ∀ X : Subgroup (DihedralGroup n), (X : Set (DihedralGroup n)) * (H : Set _) =
      (H : Set _) * (X : Set _)) : H.Normal := by
  have reflect (i : ZMod n) (x : DihedralGroup n) (hx : x ∈ H) :
      DihedralGroup.sr i * x * (DihedralGroup.sr i)⁻¹ ∈ H := by
    let s : DihedralGroup n := DihedralGroup.sr i
    change s * x * s⁻¹ ∈ H
    by_cases inside : s ∈ H
    · exact H.mul_mem (H.mul_mem inside hx) (H.inv_mem inside)
    · let X := zpowers s
      have square : s * s = 1 := by simp [s]
      have carriers : (X : Set (DihedralGroup n)) = {1, s} := by
        ext u
        refine ⟨?_, ?_⟩
        · rintro ⟨k, rfl⟩
          change s ^ k ∈ ({1,s} : Set (DihedralGroup n))
          have h : s ^ (2 : ℤ) = 1 := by simpa [pow_two] using square
          have mod : s ^ k = s ^ (k % 2) := by
            have heq : k % 2 + 2 * (k / 2) = k := by omega
            conv_lhs => rw [← heq, zpow_add, zpow_mul, h, one_zpow, mul_one]
          have cases : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases cases with hc | hc <;> simp [mod, hc, Set.mem_insert_iff, Set.mem_singleton_iff]
        · intro hu
          rcases (show u = 1 ∨ u = s from by simpa using hu) with rfl | rfl
          · exact X.one_mem
          · exact mem_zpowers s
      have commute := permutes X
      rw [carriers] at commute
      have cosets := (ncTwoElementProductsIff s H inside).mp commute
      have hit : s * x ∈ s • (H : Set (DihedralGroup n)) := Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
      rw [cosets] at hit
      obtain ⟨y, hy, e⟩ := Set.mem_smul_set.mp hit
      change y * s = s * x at e
      rw [← e, mul_inv_cancel_right]
      exact hy
  constructor
  intro x hx g
  cases g with
  | sr i => exact reflect i x hx
  | r i =>
    have eq : DihedralGroup.r i = DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr i := by simp
    rw [eq, mul_inv_rev]
    simpa only [mul_assoc] using reflect 0 _ (reflect i x hx)

end

section

open Subgroup Finset
open scoped Pointwise

private def ncEightDivisor (k : Fin 4) : ℕ := ![1, 2, 4, 8] k
private def ncEightExponentMultiples (k : Fin 4) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => ncEightDivisor k ∣ i.val)
private def ncEightRotationPart (k : Fin 4) : Finset NCAff8 :=
  (ncEightExponentMultiples k).image ncAff8Rot

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
private theorem ncEightExponentSubgroups (S : Finset (Fin 8))
    (h : 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) :
    ∃ k : Fin 4, S = ncEightExponentMultiples k :=
  (by decide : ∀ S : Finset (Fin 8), (0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) →
    ∃ k : Fin 4, S = ncEightExponentMultiples k) S h

private theorem ncAff8CarrierByTwoCosets (X : Subgroup NCAff8) :
    ∃ k : Fin 4, (X : Set NCAff8) = ncEightRotationPart k ∨
      ∃ i : Fin 8, (X : Set NCAff8) =
        (ncEightRotationPart k ∪ (ncEightRotationPart k).image (ncAff8Ref i * ·) : Finset NCAff8) := by
  classical
  let S : Finset (Fin 8) := univ.filter (fun j => ncAff8Rot j ∈ X)
  have pick (j : Fin 8) : j ∈ S ↔ ncAff8Rot j ∈ X := by simp [S]
  have sub : ∀ i j : Fin 8, ncAff8Rot (i - j) = ncAff8Rot i * (ncAff8Rot j)⁻¹ := by decide
  have closed : 0 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S := by
    refine ⟨(pick 0).mpr X.one_mem, ?_⟩
    intro a ha b hb
    apply (pick _).mpr
    rw [sub]
    exact X.mul_mem ((pick _).mp ha) (X.inv_mem ((pick _).mp hb))
  obtain ⟨k, hk⟩ := ncEightExponentSubgroups S closed
  have rotation (j : Fin 8) :
      ncAff8Rot j ∈ X ↔ j ∈ ncEightExponentMultiples k := by rw [← hk, pick]
  have inclusion : (ncEightRotationPart k : Set NCAff8) ⊆ X := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (rotation j).mpr hj
  have form := normalCalculusModular16AffineDescription.2.2.2.2.2.2.2
  refine ⟨k, ?_⟩
  by_cases out : ∃ i : Fin 8, ncAff8Ref i ∈ X
  · obtain ⟨i, hi⟩ := out
    right
    refine ⟨i, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨j, rfl | rfl⟩ := form x
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, (rotation j).mp hx, rfl⟩))
      · have diff (i j : Fin 8) : ∃ w : Fin 8, (ncAff8Ref i)⁻¹ * ncAff8Ref j = ncAff8Rot w :=
          (by decide : ∀ i j : Fin 8, ∃ w : Fin 8,
            (ncAff8Ref i)⁻¹ * ncAff8Ref j = ncAff8Rot w) i j
        obtain ⟨w, hw⟩ := diff i j
        have m : ncAff8Rot w ∈ X := hw ▸ X.mul_mem (X.inv_mem hi) hx
        have eq : ncAff8Ref i * ncAff8Rot w = ncAff8Ref j := by rw [← hw, mul_inv_cancel_left]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨ncAff8Rot w, Finset.mem_image.mpr ⟨w, (rotation w).mp m, rfl⟩, eq⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with l | r
      · exact inclusion l
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp r
        exact X.mul_mem hi (inclusion hy)
  · left
    ext x
    constructor
    · intro hx
      obtain ⟨j, rfl | rfl⟩ := form x
      · exact Finset.mem_image.mpr ⟨j, (rotation j).mp hx, rfl⟩
      · exact False.elim (out ⟨j, hx⟩)
    · intro hx
      exact inclusion hx

private def ncAff8Candidates : Finset (Finset NCAff8) :=
  (univ : Finset (Fin 4)).image ncEightRotationPart ∪
  (univ : Finset (Fin 4 × Fin 8)).image (fun p =>
    ncEightRotationPart p.1 ∪ (ncEightRotationPart p.1).image (ncAff8Ref p.2 * ·))

private def ncAff8Subgroups : Finset (Finset NCAff8) :=
  ncAff8Candidates.filter (fun S => 1 ∈ S ∧ S * S = S ∧ S⁻¹ = S)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2500000 in
theorem normalCalculusAffineAllSubgroupProductsTable :
    ncAff8Subgroups.card = 11 ∧ ∀ S T : ncAff8Subgroups,
      S.val * T.val = T.val * S.val := by
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem ncAff8ActualSubgroupCarrier (X : Subgroup NCAff8) :
    ∃ S ∈ ncAff8Subgroups, (X : Set NCAff8) = S := by
  obtain ⟨k, hk⟩ := ncAff8CarrierByTwoCosets X
  have candidate : ∃ S ∈ ncAff8Candidates, (X : Set NCAff8) = S := by
    rcases hk with h | ⟨i,h⟩
    · exact ⟨ncEightRotationPart k, Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)), h⟩
    · exact ⟨_, Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(k,i), Finset.mem_univ _, rfl⟩)), h⟩
  obtain ⟨S, hS, h⟩ := candidate
  have m : ∀ a : NCAff8, a ∈ S ↔ a ∈ X := fun a => Iff.of_eq
    (congrArg (fun T : Set NCAff8 => a ∈ T) h.symm)
  refine ⟨S, Finset.mem_filter.mpr ⟨hS, (m 1).mpr X.one_mem, ?_, ?_⟩, h⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp ha
      exact (m _).mpr (X.mul_mem ((m _).mp hx) ((m _).mp hy))
    · intro ha
      exact Finset.mem_mul.mpr ⟨a, ha, 1, (m 1).mpr X.one_mem, mul_one _⟩
  · ext a
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      exact (m _).mpr (X.inv_mem ((m _).mp hy))
    · intro hx
      exact Finset.mem_inv.mpr ⟨a⁻¹, (m _).mpr (X.inv_mem ((m _).mp hx)), inv_inv _⟩

theorem normalCalculusAffineEveryPairPermutes (H K : Subgroup NCAff8) :
    (H : Set NCAff8) * (K : Set NCAff8) = (K : Set NCAff8) * (H : Set NCAff8) := by
  obtain ⟨S,hS,eS⟩ := ncAff8ActualSubgroupCarrier H
  obtain ⟨T,hT,eT⟩ := ncAff8ActualSubgroupCarrier K
  rw [eS,eT,← Finset.coe_mul,← Finset.coe_mul,
    normalCalculusAffineAllSubgroupProductsTable.2 ⟨S, hS⟩ ⟨T, hT⟩]

end

end Arche.Lessons.Cosets.NormalCalculus
