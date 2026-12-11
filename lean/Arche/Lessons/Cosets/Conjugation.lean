import Mathlib

namespace Arche.Lessons.Cosets.Conjugation

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

def conjugateElement (g x : G) : G := g * x * g⁻¹

def conjugateSubset (g : G) (S : Set G) : Set G := conjugateElement g '' S

private theorem conjugationIdentity (x : G) : conjugateElement 1 x = x := by
  simp [conjugateElement]

private theorem conjugationCompose (h g x : G) :
    conjugateElement h (conjugateElement g x) = conjugateElement (h * g) x := by
  rw [conjugateElement, conjugateElement, conjugateElement, mul_inv_rev]
  ac_rfl

-- grp.cosets.conjugate.proof-three-axioms-from-e-inverse-product
def conjugacyByEquivalenceAxioms (G : Type*) [Group G] : Setoid G where
  r x y := ∃ g, y = conjugateElement g x
  iseqv := by
    constructor
    · exact fun x => ⟨1, (conjugationIdentity x).symm⟩
    · rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [conjugationCompose, inv_mul_cancel, conjugationIdentity]⟩
    · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, conjugationCompose h g x⟩

-- grp.cosets.conjugate.proof-orbits-of-conjugation
@[instance_reducible]
def conjugationAction (G : Type*) [Group G] : MulAction G G where
  smul := conjugateElement
  one_smul := conjugationIdentity
  mul_smul h g x := (conjugationCompose h g x).symm

theorem conjugacyByOrbits (x y : G) :
    letI := conjugationAction G
    MulAction.orbitRel G G y x ↔ (conjugacyByEquivalenceAxioms G).r x y := by
  change (∃ g : G, conjugateElement g x = y) ↔ ∃ g : G, y = conjugateElement g x
  simp only [eq_comm]

-- grp.cosets.conjugation-preserves-structure.proof-inner-factors-cancel
def conjugationByCancellation (g : G) : G ≃* G where
  toFun := conjugateElement g
  invFun := conjugateElement g⁻¹
  left_inv x := by rw [conjugationCompose, inv_mul_cancel, conjugationIdentity]
  right_inv x := by rw [conjugationCompose, mul_inv_cancel, conjugationIdentity]
  map_mul' x y := by
    simp only [conjugateElement, mul_assoc]
    rw [← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]

private theorem conjugationMul (g x y : G) :
    conjugateElement g (x * y) = conjugateElement g x * conjugateElement g y :=
  (conjugationByCancellation g).map_mul x y

private theorem conjugationOne (g : G) : conjugateElement g (1 : G) = 1 := by
  simp [conjugateElement]

private theorem conjugationInverse (g x : G) :
    conjugateElement g x⁻¹ = (conjugateElement g x)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← conjugationMul, mul_inv_cancel, conjugationOne]

private theorem conjugationNatPower (g x : G) (n : ℕ) :
    conjugateElement g (x ^ n) = conjugateElement g x ^ n := by
  induction n with
  | zero => simp [conjugationOne]
  | succ n ih => rw [pow_succ, conjugationMul, ih, pow_succ]

theorem conjugationIntegerPowerByInduction (g x : G) (k : ℤ) :
    conjugateElement g (x ^ k) = conjugateElement g x ^ k := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using conjugationNatPower g x n
  | negSucc n =>
    rw [zpow_negSucc, conjugationInverse, conjugationNatPower, zpow_negSucc]

theorem conjugationPreservesOrderByExponents (g x : G) :
    orderOf (conjugateElement g x) = orderOf x := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← conjugationNatPower, pow_orderOf_eq_one, conjugationOne]
  · apply orderOf_dvd_of_pow_eq_one
    apply (conjugationByCancellation g).injective
    change conjugateElement g (x ^ orderOf (conjugateElement g x)) = conjugateElement g 1
    rw [conjugationNatPower, pow_orderOf_eq_one, conjugationOne]

theorem conjugationPreservesCommute (g x y : G) (c : Commute x y) :
    Commute (conjugateElement g x) (conjugateElement g y) := by
  change conjugateElement g x * conjugateElement g y =
    conjugateElement g y * conjugateElement g x
  rw [← conjugationMul, ← conjugationMul, c.eq]

theorem conjugationOfProductSets (g : G) (S T : Set G) :
    conjugateSubset g (S * T) = conjugateSubset g S * conjugateSubset g T := by
  ext x
  constructor
  · rintro ⟨y, ym, rfl⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp ym
    exact Set.mem_mul.mpr ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, (conjugationMul g s t).symm⟩
  · intro hm
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ := Set.mem_mul.mp hm
    exact ⟨s * t, Set.mem_mul.mpr ⟨s, hs, t, ht, rfl⟩, conjugationMul g s t⟩

theorem conjugationCompositionOnSets (h g : G) (S : Set G) :
    conjugateSubset h (conjugateSubset g S) = conjugateSubset (h * g) S := by
  unfold conjugateSubset
  rw [Set.image_image]
  congr 1
  funext x
  exact conjugationCompose h g x

private theorem conjugationIdentityOnSets (S : Set G) : conjugateSubset 1 S = S := by
  unfold conjugateSubset
  rw [show conjugateElement (1 : G) = id from funext conjugationIdentity, Set.image_id]

theorem conjugationEqualityOnSets (g : G) (S T : Set G) :
    conjugateSubset g S = conjugateSubset g T ↔ S = T := by
  constructor
  · intro e
    have inverse := congrArg (conjugateSubset g⁻¹) e
    rw [conjugationCompositionOnSets, conjugationCompositionOnSets, inv_mul_cancel,
      conjugationIdentityOnSets, conjugationIdentityOnSets] at inverse
    exact inverse
  · exact congrArg (conjugateSubset g)

-- grp.cosets.conjugation-preserves-structure.proof-carry-the-cyclic-subgroup
private theorem conjugationOfCyclicCarrier (g x : G) :
    conjugateSubset g (zpowers x : Set G) = (zpowers (conjugateElement g x) : Set G) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hw
    exact mem_zpowers_iff.mpr ⟨k, (conjugationIntegerPowerByInduction g x k).symm⟩
  · intro hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    exact ⟨x ^ k, mem_zpowers_iff.mpr ⟨k, rfl⟩, conjugationIntegerPowerByInduction g x k⟩

theorem conjugationPreservesOrderByCyclicSubgroup (g x : G) :
    orderOf (conjugateElement g x) = orderOf x := by
  rw [← Nat.card_zpowers, ← Nat.card_zpowers]
  have e := (conjugationByCancellation g).toEquiv.image (zpowers x : Set G)
  change ↑(zpowers x : Set G) ≃ ↑(conjugateSubset g (zpowers x : Set G)) at e
  rw [conjugationOfCyclicCarrier] at e
  exact (Nat.card_congr e).symm

-- grp.cosets.class-of-central-element.proof-unwind-the-definition
theorem singletonConjugacyClassIffCentral (x : G) :
    Set.range (fun g => conjugateElement g x) = {x} ↔ ∀ g : G, g * x = x * g := by
  have equ (g : G) : conjugateElement g x = x ↔ g * x = x * g := by
    dsimp [conjugateElement]
    exact mul_inv_eq_iff_eq_mul
  constructor
  · intro h g
    apply (equ g).mp
    have m : conjugateElement g x ∈ Set.range (fun g => conjugateElement g x) := ⟨g, rfl⟩
    rw [h] at m
    exact m
  · intro h
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact (equ g).mpr (h g)
    · intro hy
      have e : y = x := hy
      rw [e]
      exact ⟨1, conjugationIdentity x⟩

-- grp.cosets.conjugate-of-coset.proof-insert-g-inverse-g
theorem conjugationLeftCosetAsProduct (g a : G) (S : Set G) :
    conjugateSubset g (a • S) = conjugateElement g a • conjugateSubset g S := by
  ext x
  constructor
  · rintro ⟨y, yh, rfl⟩
    obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp yh
    exact Set.mem_smul_set.mpr ⟨conjugateElement g h, ⟨h, hh, rfl⟩, (conjugationMul g a h).symm⟩
  · intro m
    obtain ⟨y, ⟨h, hh, rfl⟩, rfl⟩ := Set.mem_smul_set.mp m
    exact ⟨a * h, Set.mem_smul_set.mpr ⟨h, hh, rfl⟩, conjugationMul g a h⟩

theorem conjugationRightCosetAsProduct (g a : G) (S : Set G) :
    conjugateSubset g (MulOpposite.op a • S) = MulOpposite.op (conjugateElement g a) • conjugateSubset g S := by
  ext x
  constructor
  · rintro ⟨y, yh, rfl⟩
    obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.mp yh
    exact Set.mem_smul_set.mpr ⟨conjugateElement g h, ⟨h, hh, rfl⟩, (conjugationMul g h a).symm⟩
  · intro m
    obtain ⟨y, ⟨h, hh, rfl⟩, rfl⟩ := Set.mem_smul_set.mp m
    exact ⟨h * a, Set.mem_smul_set.mpr ⟨h, hh, rfl⟩, conjugationMul g h a⟩

theorem leftCosetIsRightCosetOfConjugate (a : G) (S : Set G) :
    a • S = MulOpposite.op a • conjugateSubset a S := by
  ext x
  constructor
  · intro m
    obtain ⟨s, hs, rfl⟩ := Set.mem_smul_set.mp m
    exact Set.mem_smul_set.mpr ⟨conjugateElement a s, ⟨s, hs, rfl⟩,
      by simp [conjugateElement, mul_assoc]⟩
  · intro m
    obtain ⟨y, ⟨s, hs, rfl⟩, rfl⟩ := Set.mem_smul_set.mp m
    exact Set.mem_smul_set.mpr ⟨s, hs, by simp [conjugateElement, mul_assoc]⟩

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.conjugate-subgroup.proof-image-under-conjugation
def conjugateSubgroupByImage (g : G) (H : Subgroup G) : Subgroup G where
  carrier := conjugateSubset g H
  one_mem' := ⟨1, H.one_mem, conjugationOne g⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, H.mul_mem hx hy, conjugationMul g x y⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, H.inv_mem hx, conjugationInverse g x⟩

private theorem conjugateMembership (g : G) (H : Subgroup G) (y : G) :
    y ∈ conjugateSubgroupByImage g H ↔ conjugateElement g⁻¹ y ∈ H := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ H at hx
    simpa only [conjugationCompose, inv_mul_cancel, conjugationIdentity] using hx
  · intro hm
    exact ⟨conjugateElement g⁻¹ y, hm, by rw [conjugationCompose, mul_inv_cancel, conjugationIdentity]⟩

def conjugateSubgroupIsomorphism (g : G) (H : Subgroup G) : H ≃* conjugateSubgroupByImage g H where
  toFun x := ⟨conjugateElement g x, x.val, x.property, rfl⟩
  invFun y := ⟨conjugateElement g⁻¹ y, (conjugateMembership g H y).mp y.property⟩
  left_inv x := Subtype.ext (by
    change conjugateElement g⁻¹ (conjugateElement g x.val) = x.val
    rw [conjugationCompose, inv_mul_cancel, conjugationIdentity])
  right_inv y := Subtype.ext (by
    change conjugateElement g (conjugateElement g⁻¹ y.val) = y.val
    rw [conjugationCompose, mul_inv_cancel, conjugationIdentity])
  map_mul' x y := Subtype.ext (conjugationMul g x y)

private abbrev leftCosetSets (H : Subgroup G) := Set.range (fun a : G => a • (H : Set G))

private noncomputable def quotientAsActualLeftCosets (H : Subgroup G) :
    (G ⧸ H) ≃ leftCosetSets H :=
  Equiv.ofBijective
    (Quotient.lift (fun a : G => ⟨a • (H : Set G), a, rfl⟩) (by
      intro a b r
      exact Subtype.ext ((leftCoset_eq_iff H).mpr (QuotientGroup.leftRel_apply.mp r))))
    (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro a b e
        have eq : a • (H : Set G) = b • (H : Set G) := congrArg Subtype.val e
        exact QuotientGroup.eq.mpr ((leftCoset_eq_iff H).mp eq)
      · rintro ⟨_, a, rfl⟩
        exact ⟨QuotientGroup.mk a, rfl⟩)

noncomputable def conjugationOfCosetSets (g : G) (H : Subgroup G) :
    leftCosetSets H ≃ leftCosetSets (conjugateSubgroupByImage g H) :=
  Equiv.ofBijective
    (fun X => ⟨conjugateSubset g X.val, by
      obtain ⟨a, ha⟩ := X.property
      refine ⟨conjugateElement g a, ?_⟩
      rw [← ha, conjugationLeftCosetAsProduct]
      rfl⟩)
    (by
      constructor
      · intro X Y e
        exact Subtype.ext ((conjugationEqualityOnSets g X.val Y.val).mp (congrArg Subtype.val e))
      · rintro ⟨_, b, rfl⟩
        refine ⟨⟨conjugateElement g⁻¹ b • (H : Set G), conjugateElement g⁻¹ b, rfl⟩, ?_⟩
        apply Subtype.ext
        change conjugateSubset g (conjugateElement g⁻¹ b • (H : Set G)) =
          b • (conjugateSubgroupByImage g H : Set G)
        rw [conjugationLeftCosetAsProduct, conjugationCompose, mul_inv_cancel, conjugationIdentity]
        rfl)

theorem conjugateSubgroupIndexByCosets (g : G) (H : Subgroup G) :
    (conjugateSubgroupByImage g H).index = H.index := by
  exact Nat.card_congr (((quotientAsActualLeftCosets H).trans (conjugationOfCosetSets g H)).trans
    (quotientAsActualLeftCosets (conjugateSubgroupByImage g H)).symm).symm

def subgroupConjugacyByConjugation (G : Type*) [Group G] : Setoid (Subgroup G) where
  r H K := ∃ g, (K : Set G) = conjugateSubset g H
  iseqv := by
    constructor
    · exact fun H => ⟨1, (conjugationIdentityOnSets (H : Set G)).symm⟩
    · rintro H K ⟨g, e⟩
      exact ⟨g⁻¹, by rw [e, conjugationCompositionOnSets, inv_mul_cancel, conjugationIdentityOnSets]⟩
    · rintro H K L ⟨g, e⟩ ⟨h, f⟩
      exact ⟨h * g, by rw [f, e, conjugationCompositionOnSets]⟩

-- grp.cosets.conjugate-subgroup.proof-subgroup-test-directly
def conjugateSubgroupByOneStep (g : G) (H : Subgroup G) : Subgroup G :=
  Subgroup.ofDiv (conjugateSubset g H) ⟨1, ⟨1, H.one_mem, conjugationOne g⟩⟩ (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have inverse : (conjugateElement g y)⁻¹ = conjugateElement g y⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      change (g * y * g⁻¹) * (g * y⁻¹ * g⁻¹) = 1
      group
    exact ⟨x * y⁻¹, H.mul_mem hx (H.inv_mem hy), by rw [inverse, conjugationMul]⟩)

-- grp.cosets.conjugation-respects-meets-and-joins.proof-order-preserving-bijection
theorem conjugationOfIntersectionsByImage {ι : Type*} (g : G) (H : ι → Subgroup G) :
    conjugateSubgroupByImage g (⨅ i, H i) = ⨅ i, conjugateSubgroupByImage g (H i) := by
  ext y
  constructor
  · rintro ⟨x, all, rfl⟩
    exact mem_iInf.mpr fun i => ⟨x, mem_iInf.mp all i, rfl⟩
  · intro all
    refine ⟨conjugateElement g⁻¹ y, mem_iInf.mpr ?_, ?_⟩
    · intro i
      obtain ⟨x, hx, eq⟩ := mem_iInf.mp all i
      have e : conjugateElement g⁻¹ y = x := by
        rw [← eq, conjugationCompose, inv_mul_cancel, conjugationIdentity]
      exact e.symm ▸ hx
    · rw [conjugationCompose, mul_inv_cancel, conjugationIdentity]

private theorem conjugationOfClosureOneInclusion (g : G) (S : Set G) :
    closure (conjugateSubset g S) ≤ conjugateSubgroupByImage g (closure S) :=
  by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_closure hx, rfl⟩

theorem conjugationOfClosureByMinimality (g : G) (S : Set G) :
    conjugateSubgroupByImage g (closure S) = closure (conjugateSubset g S) := by
  refine le_antisymm ?_ (conjugationOfClosureOneInclusion g S)
  have inverse := conjugationOfClosureOneInclusion g⁻¹ (conjugateSubset g S)
  rw [conjugationCompositionOnSets, inv_mul_cancel, conjugationIdentityOnSets] at inverse
  rintro _ ⟨x, hx, rfl⟩
  have m := inverse hx
  apply (conjugateMembership g⁻¹ (closure (conjugateSubset g S)) x).mp at m
  rw [inv_inv] at m
  exact m

private theorem conjugationOfJoinsFromClosure {ι : Type*} (g : G) (H : ι → Subgroup G)
    (commute : ∀ S : Set G, conjugateSubgroupByImage g (closure S) = closure (conjugateSubset g S)) :
    conjugateSubgroupByImage g (⨆ i, H i) = ⨆ i, conjugateSubgroupByImage g (H i) := by
  have join (K : ι → Subgroup G) : closure (⋃ i, (K i : Set G)) = ⨆ i, K i := by
    simp only [Subgroup.closure_iUnion, Subgroup.closure_eq]
  rw [← join H, ← join (fun i => conjugateSubgroupByImage g (H i)), commute]
  apply congrArg Subgroup.closure
  unfold conjugateSubset
  rw [Set.image_iUnion]
  rfl

theorem conjugationOfJoinsByMinimality {ι : Type*} (g : G) (H : ι → Subgroup G) :
    conjugateSubgroupByImage g (⨆ i, H i) = ⨆ i, conjugateSubgroupByImage g (H i) :=
  conjugationOfJoinsFromClosure g H (conjugationOfClosureByMinimality g)

-- grp.cosets.conjugation-respects-meets-and-joins.proof-conjugate-the-words
private theorem generatedElementsAreWords (S : Set G) (y : G) (mem : y ∈ closure S) :
    ∃ word : List G, (∀ a ∈ word, a ∈ S ∨ a⁻¹ ∈ S) ∧ word.prod = y := by
  induction mem using Subgroup.closure_induction with
  | mem z hz => exact ⟨[z], by simpa using Or.inl hz, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u, hu, rfl⟩ := ihx
    obtain ⟨v, hv, rfl⟩ := ihy
    refine ⟨u ++ v, ?_, List.prod_append⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)
  | inv x _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    refine ⟨(u.map Inv.inv).reverse, ?_, (List.prod_inv_reverse u).symm⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    simpa only [inv_inv] using (hu b hb).symm

private theorem signWordGivesGeneratedElement (S : Set G) (w : List G)
    (letters : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) : w.prod ∈ closure S := by
  induction w with
  | nil => exact (closure S).one_mem
  | cons a w ih =>
    have head : a ∈ closure S := by
      rcases letters a (by simp) with h | h
      · exact subset_closure h
      · simpa only [inv_inv] using (closure S).inv_mem (subset_closure h)
    exact (closure S).mul_mem head (ih (fun a ha => letters a (List.mem_cons_of_mem _ ha)))

private theorem conjugationOfWord (g : G) (w : List G) :
    conjugateElement g w.prod = (w.map (conjugateElement g)).prod := by
  induction w with
  | nil => exact conjugationOne g
  | cons x w ih => rw [List.prod_cons, conjugationMul, List.map_cons, List.prod_cons, ih]

private theorem conjugationOfClosureWordsInclusion (g : G) (S : Set G) :
    conjugateSubgroupByImage g (closure S) ≤ closure (conjugateSubset g S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, rfl⟩ := generatedElementsAreWords S x hx
  rw [conjugationOfWord]
  apply signWordGivesGeneratedElement
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases hw b hb with h | h
  · exact Or.inl ⟨b, h, rfl⟩
  · exact Or.inr ⟨b⁻¹, h, conjugationInverse g b⟩

theorem conjugationOfClosureByWords (g : G) (S : Set G) :
    conjugateSubgroupByImage g (closure S) = closure (conjugateSubset g S) := by
  refine le_antisymm (conjugationOfClosureWordsInclusion g S) ?_
  intro y hy
  have m := conjugationOfClosureWordsInclusion g⁻¹ (conjugateSubset g S)
    (show conjugateElement g⁻¹ y ∈ conjugateSubgroupByImage g⁻¹ (closure (conjugateSubset g S)) from
      ⟨y, hy, rfl⟩)
  rw [conjugationCompositionOnSets, inv_mul_cancel, conjugationIdentityOnSets] at m
  exact (conjugateMembership g (closure S) y).mpr m

theorem conjugationOfIntersectionsByInverse {ι : Type*} (g : G) (H : ι → Subgroup G) :
    conjugateSubgroupByImage g (⨅ i, H i) = ⨅ i, conjugateSubgroupByImage g (H i) := by
  ext y
  rw [conjugateMembership, mem_iInf, mem_iInf]
  simp only [conjugateMembership]

theorem conjugationOfJoinsByWords {ι : Type*} (g : G) (H : ι → Subgroup G) :
    conjugateSubgroupByImage g (⨆ i, H i) = ⨆ i, conjugateSubgroupByImage g (H i) :=
  conjugationOfJoinsFromClosure g H (conjugationOfClosureByWords g)

end

section

open Subgroup
open scoped Cardinal Pointwise

variable {G : Type*} [Group G]

theorem conjugacyClassAsOrbit (x : G) :
    @MulAction.orbit G G (conjugationAction G).toSMul x =
      Set.range (fun g : G => conjugateElement g x) := rfl

theorem conjugationLeavesIdentityClass :
    Set.range (fun g : G => conjugateElement g 1) = {1} :=
  (singletonConjugacyClassIffCentral 1).mpr (fun g => by simp)

theorem conjugationSingletonClassesIffCommute :
    (∀ x : G, Set.range (fun g : G => conjugateElement g x) = {x}) ↔
      ∀ x g : G, g * x = x * g := by
  constructor
  · intro h x
    exact (singletonConjugacyClassIffCentral x).mp (h x)
  · intro h x
    exact (singletonConjugacyClassIffCentral x).mpr (h x)

theorem conjugateSubgroupCardinalByImage (g : G) (H : Subgroup G) :
    #(↥(conjugateSubgroupByImage g H)) = #(↥H) :=
  Cardinal.mk_congr (conjugateSubgroupIsomorphism g H).symm.toEquiv

theorem conjugateSubgroupCardinalIndexByCosets (g : G) (H : Subgroup G) :
    #(G ⧸ conjugateSubgroupByImage g H) = #(G ⧸ H) :=
  Cardinal.mk_congr (((quotientAsActualLeftCosets H).trans (conjugationOfCosetSets g H)).trans
    (quotientAsActualLeftCosets (conjugateSubgroupByImage g H)).symm).symm

theorem conjugationBinaryMeetAndJoin (g : G) (H K : Subgroup G) :
    conjugateSubgroupByImage g (H ⊓ K) = conjugateSubgroupByImage g H ⊓ conjugateSubgroupByImage g K ∧
    conjugateSubgroupByImage g (H ⊔ K) = conjugateSubgroupByImage g H ⊔ conjugateSubgroupByImage g K := by
  let pair : Bool → Subgroup G := fun b => cond b H K
  exact ⟨by simpa [iInf_bool_eq, pair] using conjugationOfIntersectionsByImage g pair,
    by simpa [iSup_bool_eq, pair] using conjugationOfJoinsByMinimality g pair⟩

end

section

open Finset Subgroup

private abbrev ConjS3 := Equiv.Perm (Fin 3)
private abbrev ConjS4 := Equiv.Perm (Fin 4)

private def cj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹
private def cjTransposition12 : ConjS3 := Equiv.swap 0 1
private def cjTransposition13 : ConjS3 := Equiv.swap 0 2
private def cjTransposition23 : ConjS3 := Equiv.swap 1 2
private def cjCycle3 : ConjS3 := cjTransposition12 * cjTransposition23
private def cjCycle4 (i j k : Fin 4) : ConjS4 := Equiv.swap i j * Equiv.swap j k
private def cjQuarterTurn : ConjS4 := cjCycle4 0 1 2 * Equiv.swap 2 3
private def cjDiagonalReflection : ConjS4 := Equiv.swap 1 3

-- grp.cosets.pair-square-reflection-and-relabelled-cycle
theorem openingConjugationRelabelsPoints {α : Type*} (g x : Equiv.Perm α) (i : α) :
    (cj g x) (g i) = g (x i) := by
  change g (x (g.symm (g i))) = g (x i)
  rw [g.symm_apply_apply]

theorem openingReflectionPointTable :
    let r := cjQuarterTurn
    let s := cjDiagonalReflection
    List.ofFn (fun i => (r⁻¹ i, s (r⁻¹ i), cj r s i)) =
      ([(3, 1, 2), (0, 0, 1), (1, 3, 0), (2, 2, 3)] : List (Fin 4 × Fin 4 × Fin 4)) ∧
    cj r s = Equiv.swap 0 2 ∧ r 0 = 1 ∧ r 2 = 3 ∧
    r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ cj (r ^ 2) s = s := by decide

theorem openingCyclePointTable :
    let x := cjCycle4 0 1 2
    let g := cjCycle4 0 1 3
    List.ofFn (fun i => (g i, g⁻¹ (g i), x (g⁻¹ (g i)), cj g x (g i))) =
      ([(1, 0, 1, 3), (3, 1, 2, 2), (2, 2, 0, 1), (0, 3, 3, 0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) ∧
    cj g x = cjCycle4 1 3 2 := by decide

private def cjFiniteClass {G : Type*} [Group G] [DecidableEq G] (U : Finset G) (x : G) : Finset G :=
  U.image (fun g => cj g x)

private def cjFiniteCarriers {G : Type*} [Group G] [DecidableEq G] [Fintype G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S

private def cjSubgroupClass {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (H : Finset G) : Finset (Finset G) :=
  Finset.univ.image (fun g => H.image (cj g))

private def cjS3A : Finset ConjS3 := {1, cjCycle3, cjCycle3⁻¹}

-- grp.cosets.eg-classes-of-small-groups, S₃.
theorem symmetricThreeConjugacyClasses :
    let U : Finset ConjS3 := univ
    let T : Finset ConjS3 := {cjTransposition12, cjTransposition13, cjTransposition23}
    let C : Finset ConjS3 := {cjCycle3, cjCycle3⁻¹}
    cjFiniteClass U 1 = {1} ∧ cjFiniteClass U cjTransposition12 = T ∧
    cjFiniteClass U cjCycle3 = C ∧ ({1} : Finset ConjS3) ∪ T ∪ C = U ∧
    T.card = 3 ∧ C.card = 2 := by decide

private abbrev ConjD4 := DihedralGroup 4
private def cjD4r : ConjD4 := DihedralGroup.r 1
private def cjD4s : ConjD4 := DihedralGroup.sr 0

-- grp.cosets.eg-classes-of-small-groups, D₄.
theorem dihedralFourConjugacyClasses :
    let U : Finset ConjD4 := univ
    let r := cjD4r
    let s := cjD4s
    let N : Finset ConjD4 := {r, r ^ 3}
    let D : Finset ConjD4 := {s, r ^ 2 * s}
    let E : Finset ConjD4 := {r * s, r ^ 3 * s}
    cjFiniteClass U 1 = {1} ∧ cjFiniteClass U (r ^ 2) = {r ^ 2} ∧
    cjFiniteClass U r = N ∧ cjFiniteClass U s = D ∧ cjFiniteClass U (r * s) = E ∧
    ({1} : Finset ConjD4) ∪ {r ^ 2} ∪ N ∪ D ∪ E = U ∧
    N.card = 2 ∧ D.card = 2 ∧ E.card = 2 := by decide

theorem dihedralFourReflectionClassesOnSquare :
    let r := cjQuarterTurn
    let s := cjDiagonalReflection
    r ^ 2 * s = Equiv.swap 0 2 ∧
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    r ^ 3 * s = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide

-- grp.cosets.eg-classes-of-small-groups, Q₈.
theorem quaternionEightConjugacyClasses :
    let U : Finset (QuaternionGroup 2) := univ
    let z : QuaternionGroup 2 := QuaternionGroup.a 2
    let i : QuaternionGroup 2 := QuaternionGroup.a 1
    let j : QuaternionGroup 2 := QuaternionGroup.xa 0
    let k := i * j
    let I : Finset (QuaternionGroup 2) := {i, z * i}
    let J : Finset (QuaternionGroup 2) := {j, z * j}
    let K : Finset (QuaternionGroup 2) := {k, z * k}
    i ^ 2 = z ∧ j ^ 2 = z ∧ k ^ 2 = z ∧ j * k = i ∧ k * i = j ∧
    cjFiniteClass U 1 = {1} ∧ cjFiniteClass U z = {z} ∧
    cjFiniteClass U i = I ∧ cjFiniteClass U j = J ∧ cjFiniteClass U k = K ∧
    ({1} : Finset (QuaternionGroup 2)) ∪ {z} ∪ I ∪ J ∪ K = U ∧
    I.card = 2 ∧ J.card = 2 ∧ K.card = 2 := by decide

private def cjEvenS4 : Finset ConjS4 := univ.filter (fun g => g.sign = 1)

-- grp.cosets.eg-classes-of-small-groups, A₄, and grp.cosets.false-element-conjugate-to-inverse.
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem alternatingFourConjugacyClasses :
    let A := cjEvenS4
    let d := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
    let D : Finset ConjS4 :=
      {d, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
    let c := cjCycle4 0 1 2
    let P : Finset ConjS4 := {c, cjCycle4 0 2 3, cjCycle4 0 3 1, cjCycle4 1 3 2}
    let M : Finset ConjS4 := {c⁻¹, cjCycle4 0 3 2, cjCycle4 0 1 3, cjCycle4 1 2 3}
    cjFiniteClass A 1 = {1} ∧ cjFiniteClass A d = D ∧
    cjFiniteClass A c = P ∧ cjFiniteClass A c⁻¹ = M ∧
    ({1} : Finset ConjS4) ∪ D ∪ P ∪ M = A ∧ D.card = 3 ∧ P.card = 4 ∧ M.card = 4 ∧
    (Finset.univ : Finset ConjS4).filter (fun g => cj g c = c⁻¹) =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} ∧
    cjFiniteClass univ c = P ∪ M ∧ P.image Inv.inv = M ∧ c⁻¹ ∉ cjFiniteClass A c := by decide

-- grp.cosets.eg-conjugate-subgroups-s3-d4, S₃.
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem symmetricThreeSubgroupConjugacyClasses :
    let I : Finset ConjS3 := {1}
    let A := cjS3A
    let T12 : Finset ConjS3 := {1, cjTransposition12}
    let T13 : Finset ConjS3 := {1, cjTransposition13}
    let T23 : Finset ConjS3 := {1, cjTransposition23}
    let U : Finset ConjS3 := univ
    (cjFiniteCarriers : Finset (Finset ConjS3)) = {I, A, T12, T13, T23, U} ∧
    T12.image (cj cjTransposition13) = T23 ∧ T12.image (cj cjTransposition23) = T13 ∧
    cjSubgroupClass T12 = {T12, T13, T23} ∧
    cjSubgroupClass I = {I} ∧ cjSubgroupClass A = {A} ∧ cjSubgroupClass U = {U} := by decide

-- grp.cosets.eg-conjugate-subgroups-s3-d4, D₄.
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem dihedralFourSubgroupConjugacyClasses :
    let r := cjD4r
    let s := cjD4s
    let I : Finset ConjD4 := {1}
    let Z : Finset ConjD4 := {1, r ^ 2}
    let T0 : Finset ConjD4 := {1, s}
    let T1 : Finset ConjD4 := {1, r * s}
    let T2 : Finset ConjD4 := {1, r ^ 2 * s}
    let T3 : Finset ConjD4 := {1, r ^ 3 * s}
    let R : Finset ConjD4 := {1, r, r ^ 2, r ^ 3}
    let P : Finset ConjD4 := {1, r ^ 2, s, r ^ 2 * s}
    let Q : Finset ConjD4 := {1, r ^ 2, r * s, r ^ 3 * s}
    let U : Finset ConjD4 := univ
    (cjFiniteCarriers : Finset (Finset ConjD4)) = {I, Z, T0, T1, T2, T3, R, P, Q, U} ∧
    cjSubgroupClass T0 = {T0, T2} ∧ cjSubgroupClass T1 = {T1, T3} ∧
    (∀ S ∈ ({I, Z, R, P, Q, U} : Finset (Finset ConjD4)), cjSubgroupClass S = {S}) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro S mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- grp.cosets.eg-conjugate-subgroups-s3-d4, S₄. Conjugation moves the fixed point.
theorem symmetricFourStabilizerConjugates (p : ConjS4) (i : Fin 4) :
    (fun q : ConjS4 => cj p q) '' (MulAction.stabilizer ConjS4 i : Set ConjS4) =
      (MulAction.stabilizer ConjS4 (p i) : Set ConjS4) := by
  ext q
  constructor
  · rintro ⟨h, hh, rfl⟩
    change cj p h (p i) = p i
    rw [openingConjugationRelabelsPoints, show h i = i from hh]
  · intro hq
    have e : cj p (cj p⁻¹ q) = q := by simp [cj, mul_assoc]
    refine ⟨cj p⁻¹ q, ?_, e⟩
    change cj p⁻¹ q i = i
    have fix : q (p i) = p i := hq
    change p.symm (q (p i)) = i
    rw [fix, p.symm_apply_apply]

theorem symmetricFourStabilizerConjugacyClassData :
    (∀ i : Fin 4, (univ.filter (fun p : ConjS4 => p i = i)).card = 6) ∧
    (∀ i j : Fin 4, ∃ p : ConjS4, p i = j) ∧
    (∀ i j : Fin 4, i ≠ j →
      univ.filter (fun p : ConjS4 => p i = i) ≠ univ.filter (fun p : ConjS4 => p j = j)) := by decide

-- grp.cosets.false-same-order-conjugate and the abelian inverse example.
theorem orderThreeElementsDoNotConjugate :
    let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let b : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
    orderOf a = 3 ∧ orderOf b = 3 ∧ a⁻¹ = b ∧ ¬ IsConj a b := by
  intro a b
  have o (x : Multiplicative (ZMod 3)) (h : x ^ 3 = 1) (hne : x ≠ 1) : orderOf x = 3 := by
    have d := orderOf_dvd_of_pow_eq_one h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp d with d | d
    · exact False.elim (hne (orderOf_eq_one_iff.mp d))
    · exact d
  refine ⟨o a ?_ ?_, o b ?_ ?_, ?_, ?_⟩
  · dsimp [a]; decide
  · dsimp [a]; decide
  · dsimp [b]; decide
  · dsimp [b]; decide
  · dsimp [a, b]; decide
  · rw [isConj_iff_eq]
    dsimp [a, b]; decide

-- grp.cosets.false-same-order-subgroups-conjugate, the V₄ and D₄ witnesses.
theorem equalOrderSubgroupsCanHaveDifferentConjugacyClasses :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let a : G := Multiplicative.ofAdd (1, 0)
    let b : G := Multiplicative.ofAdd (0, 1)
    let H : Finset G := {1, a}
    let K : Finset G := {1, b}
    let L : Finset G := {1, a * b}
    H.card = 2 ∧ K.card = 2 ∧ L.card = 2 ∧
    cjSubgroupClass H = {H} ∧ cjSubgroupClass K = {K} ∧ cjSubgroupClass L = {L} ∧
    H ≠ K ∧ H ≠ L ∧ K ≠ L ∧
    cjSubgroupClass ({1, cjD4r ^ 2} : Finset ConjD4) = {{1, cjD4r ^ 2}} ∧
    ({1, cjD4s} : Finset ConjD4).card = 2 ∧ ({1, cjD4r ^ 2} : Finset ConjD4).card = 2 ∧
    ({1, cjD4s} : Finset ConjD4) ≠ {1, cjD4r ^ 2} := by decide

theorem dihedralReflectionAndHalfTurnSameOrder :
    orderOf cjD4s = 2 ∧ orderOf (cjD4r ^ 2) = 2 ∧
    cjFiniteClass (univ : Finset ConjD4) (cjD4r ^ 2) = {cjD4r ^ 2} ∧
    cjD4s ∉ cjFiniteClass (univ : Finset ConjD4) (cjD4r ^ 2) := by
  have o (x : ConjD4) (h : x ^ 2 = 1) (hne : x ≠ 1) : orderOf x = 2 := by
    have d := orderOf_dvd_of_pow_eq_one h
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp d with d | d
    · exact False.elim (hne (orderOf_eq_one_iff.mp d))
    · exact d
  exact ⟨o _ (by decide) (by decide), o _ (by decide) (by decide), by decide, by decide⟩

-- grp.cosets.false-conjugate-in-subgroup
theorem symmetricThreeAmbientConjugacyMaySplit :
    cj cjTransposition23 cjCycle3 = cjCycle3⁻¹ ∧ cjTransposition23 ∉ cjS3A ∧
    cjFiniteClass cjS3A cjCycle3 = {cjCycle3} ∧
    cjCycle3⁻¹ ∉ cjFiniteClass cjS3A cjCycle3 := by decide

-- grp.cosets.false-conjugate-twice-by-gh
theorem conjugatingTwiceUsesLastConjugatorFirst :
    let g := cjTransposition12
    let h := cjTransposition13
    let x := cjTransposition12
    cj g x = x ∧ cj h (cj g x) = cjTransposition23 ∧
    g * h = cjCycle3⁻¹ ∧ cj (g * h) x = cjTransposition13 ∧
    h * g = cjCycle3 ∧ cj (h * g) x = cjTransposition23 ∧
    cj h (cj g x) ≠ cj (g * h) x := by decide

end

section

open DihedralGroup

-- grp.cosets.eg-classes-of-dn. ZMod n indexes the exponents of the normal forms.
theorem dihedralNormalFormsForConjugation (n : ℕ) (g : DihedralGroup n) :
    (∃ i : ZMod n, g = r i) ∨ ∃ i : ZMod n, g = r i * sr 0 := by
  cases g with
  | r i => exact Or.inl ⟨i, rfl⟩
  | sr i => exact Or.inr ⟨-i, by simp⟩

theorem dihedralConjugationCalculations (n : ℕ) (j k : ZMod n) :
    (sr 0 : DihedralGroup n) * r k * (sr 0)⁻¹ = r (-k) ∧
    r j * r k * (r j)⁻¹ = r k ∧
    (r j * sr 0) * r k * (r j * sr 0)⁻¹ = r (-k) ∧
    r j * (r k * sr 0) * (r j)⁻¹ = r (k + 2 * j) * sr 0 ∧
    sr 0 * (r k * sr 0) * (sr 0)⁻¹ = r (-k) * sr 0 := by
  have inv : (r j * sr 0 : DihedralGroup n)⁻¹ = r j * sr 0 := by simp
  rw [inv]
  constructor
  · simp
  constructor
  · simp
  constructor
  · simp
  constructor
  · simp
    ring
  · simp

theorem dihedralRotationConjugacyClass (n : ℕ) (k : ZMod n) :
    Set.range (fun g : DihedralGroup n => g * r k * g⁻¹) = {r k, r (-k)} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    dsimp only
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := dihedralNormalFormsForConjugation n g
    · rw [(dihedralConjugationCalculations n j k).2.1]
      simp
    · rw [(dihedralConjugationCalculations n j k).2.2.1]
      simp
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨1, by simp⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨sr 0, (dihedralConjugationCalculations n 0 k).1⟩

theorem dihedralConjugationWrittenWithIntegerPowers (n : ℕ) (j k : ℤ) :
    let a : DihedralGroup n := r 1
    let s : DihedralGroup n := sr 0
    a ^ (n : ℕ) = 1 ∧ s ^ (2 : ℕ) = 1 ∧
    s * a ^ k * s⁻¹ = a ^ (-k) ∧ s * a ^ k = a ^ (-k) * s ∧
    a ^ j * a ^ k * (a ^ j)⁻¹ = a ^ k ∧
    (a ^ j * s) * a ^ k * (a ^ j * s)⁻¹ = a ^ (-k) ∧
    a ^ j * (a ^ k * s) * (a ^ j)⁻¹ = a ^ (k + 2 * j) * s ∧
    s * (a ^ k * s) * s⁻¹ = a ^ (-k) * s := by
  dsimp only
  have h := dihedralConjugationCalculations n (j : ZMod n) (k : ZMod n)
  have f : (sr 0 : DihedralGroup n) ^ (2 : ℕ) = 1 := by rw [pow_two]; simp
  refine ⟨by simp, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [r_zpow, one_mul, Int.cast_neg] using h.1
  · simp
  · simpa only [r_zpow, one_mul] using h.2.1
  · simpa only [r_zpow, one_mul, Int.cast_neg] using h.2.2.1
  · simpa only [r_zpow, one_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h.2.2.2.1
  · simpa only [r_zpow, one_mul, Int.cast_neg] using h.2.2.2.2

end

section

open Subgroup
open scoped Cardinal

private abbrev ConjAffineQ := ℚ ≃ᵃ[ℚ] ℚ
private def conjAffineTranslation (b : ℚ) : ConjAffineQ := AffineEquiv.constVAdd ℚ ℚ b
private def conjAffineDouble : ConjAffineQ :=
  AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))

-- grp.cosets.eg-affine-group-of-q. On the rational line every affine automorphism
-- has a nonzero slope, and every such affine formula comes from one.
theorem rationalAffineEquivalencesExactlyNonzeroSlope (f : ℚ → ℚ) :
    (∃ e : ConjAffineQ, (e : ℚ → ℚ) = f) ↔
      ∃ (a b : ℚ), a ≠ 0 ∧ ∀ q, f q = a * q + b := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.linear 1, e 0, ?_, ?_⟩
    · intro hz
      have h : e.linear 1 = e.linear 0 := by rw [map_zero]; exact hz
      exact one_ne_zero (e.linear.injective h)
    · intro q
      have formula := e.map_vadd (0 : ℚ) q
      have slope := e.linear.map_smul q (1 : ℚ)
      change e (q + 0) = e.linear q + e 0 at formula
      simp only [smul_eq_mul, mul_one] at slope
      rw [add_zero, slope, mul_comm q] at formula
      exact formula
  · rintro ⟨a, b, ha, formula⟩
    let scale : ConjAffineQ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 a ha)
    refine ⟨conjAffineTranslation b * scale, funext fun q => ?_⟩
    rw [formula]
    change b + (a * (q - 0) + 0) = a * q + b
    ring

theorem affineCompositionAndInverseFormula (f g : ConjAffineQ) (a b c d : ℚ)
    (an : a ≠ 0) (hf : ∀ q, f q = a * q + b) (hg : ∀ q, g q = c * q + d) (q : ℚ) :
    (f * g) q = (a * c) * q + (a * d + b) ∧
    f⁻¹ q = a⁻¹ * q - a⁻¹ * b := by
  constructor
  · change f (g q) = _
    rw [hf, hg]
    ring
  · apply f.injective
    change f (f.symm q) = f (a⁻¹ * q - a⁻¹ * b)
    rw [f.apply_symm_apply, hf]
    field_simp
    ring

private theorem conjAffineDoubleApply (q : ℚ) : conjAffineDouble q = 2 * q := by
  change (2 : ℚ) * (q - 0) + 0 = 2 * q
  ring

private theorem conjAffineDoubleInverse (q : ℚ) : conjAffineDouble⁻¹ q = q / 2 := by
  apply conjAffineDouble.injective
  change conjAffineDouble (conjAffineDouble.symm q) = conjAffineDouble (q / 2)
  rw [conjAffineDouble.apply_symm_apply, conjAffineDoubleApply]
  ring

private theorem conjAffineTranslationPower (m : ℤ) (q : ℚ) :
    (conjAffineTranslation 1 ^ m) q = q + m := by
  rw [conjAffineTranslation, ← AffineEquiv.constVAdd_zsmul]
  change m • (1 : ℚ) + q = q + m
  rw [zsmul_eq_mul, mul_one, add_comm]

private theorem conjAffineScalingTranslation (m : ℤ) :
    conjAffineDouble * conjAffineTranslation 1 ^ m * conjAffineDouble⁻¹ =
      conjAffineTranslation 1 ^ (2 * m : ℤ) := by
  ext q
  change conjAffineDouble ((conjAffineTranslation 1 ^ m) (conjAffineDouble⁻¹ q)) = _
  rw [conjAffineDoubleInverse, conjAffineTranslationPower, conjAffineDoubleApply,
    conjAffineTranslationPower, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem conjAffineConverseTranslation (q : ℚ) :
    (conjAffineDouble⁻¹ * conjAffineTranslation 1 * conjAffineDouble) q = q + 1 / 2 := by
  change conjAffineDouble⁻¹ (1 + conjAffineDouble q) = _
  rw [conjAffineDoubleApply, conjAffineDoubleInverse]
  ring

private def conjAffineH : Subgroup ConjAffineQ := zpowers (conjAffineTranslation 1)
private def conjAffineEvenH : Subgroup ConjAffineQ :=
  conjAffineH.map (MulAut.conj conjAffineDouble).toMonoidHom

private theorem conjAffineEvenHMembership (x : ConjAffineQ) :
    x ∈ conjAffineEvenH ↔ ∃ m : ℤ, conjAffineTranslation 1 ^ (2 * m : ℤ) = x := by
  rw [conjAffineEvenH, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hy
    exact ⟨m, (conjAffineScalingTranslation m).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨conjAffineTranslation 1 ^ m, zpow_mem (mem_zpowers _) _, ?_⟩
    exact conjAffineScalingTranslation m

private theorem conjAffinePowersInjective :
    Function.Injective (fun m : ℤ => conjAffineTranslation 1 ^ m) := by
  intro m n e
  have v := congrArg (fun f : ConjAffineQ => f 0) e
  simp only [conjAffineTranslationPower, zero_add] at v
  exact_mod_cast v

-- grp.cosets.false-conjugate-into-is-equal, including reverse inclusion and cardinality.
theorem rationalAffineConjugationProperWithEqualCountableCardinality :
    conjAffineEvenH < conjAffineH ∧
    conjAffineDouble * conjAffineTranslation 1 * conjAffineDouble⁻¹ =
      conjAffineTranslation 1 ^ (2 : ℤ) ∧
    (conjAffineDouble⁻¹ * conjAffineTranslation 1 * conjAffineDouble) ∉ conjAffineH ∧
    Cardinal.mk conjAffineH = ℵ₀ ∧ Cardinal.mk conjAffineEvenH = ℵ₀ := by
  have hlt : conjAffineEvenH < conjAffineH := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      obtain ⟨m, rfl⟩ := (conjAffineEvenHMembership x).mp hx
      exact zpow_mem (mem_zpowers _) _
    · intro e
      have hm : conjAffineTranslation 1 ∈ conjAffineEvenH := e ▸ (mem_zpowers _)
      obtain ⟨m, hm⟩ := (conjAffineEvenHMembership _).mp hm
      have impossible := conjAffinePowersInjective (hm.trans (zpow_one _).symm)
      omega
  have inverseNot : (conjAffineDouble⁻¹ * conjAffineTranslation 1 * conjAffineDouble) ∉ conjAffineH := by
    intro hm
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hm
    have v := congrArg (fun f : ConjAffineQ => f 0) hm
    simp only [conjAffineConverseTranslation, conjAffineTranslationPower, zero_add] at v
    have v' : ((2 * m : ℤ) : ℚ) = 1 := by push_cast; linarith
    have v'' : (2 * m : ℤ) = 1 := by exact_mod_cast v'
    omega
  let c : ℤ → conjAffineH := fun m => ⟨conjAffineTranslation 1 ^ m, zpow_mem (mem_zpowers _) _⟩
  let d : ℤ → conjAffineEvenH := fun m =>
    ⟨conjAffineTranslation 1 ^ (2 * m : ℤ), (conjAffineEvenHMembership _).mpr ⟨m, rfl⟩⟩
  have ec : Function.Bijective c := by
    constructor
    · intro m n e
      exact conjAffinePowersInjective (congrArg Subtype.val e)
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hx
      exact ⟨m, rfl⟩
  have ed : Function.Bijective d := by
    constructor
    · intro m n e
      have v : 2 * m = 2 * n := conjAffinePowersInjective (congrArg Subtype.val e)
      omega
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := (conjAffineEvenHMembership _).mp hx
      exact ⟨m, rfl⟩
  refine ⟨hlt, ?_, inverseNot, ?_, ?_⟩
  · simpa only [zpow_one, mul_one] using conjAffineScalingTranslation 1
  · rw [← Cardinal.mk_congr (Equiv.ofBijective c ec), Cardinal.mk_int]
  · rw [← Cardinal.mk_congr (Equiv.ofBijective d ed), Cardinal.mk_int]

end

section

open Matrix
open scoped Polynomial

-- grp.cosets.eg-similar-matrices. Reading the j-th column of QB = AQ gives the
-- coordinates of A applied to the j-th vector of the new basis.
theorem similarityBasisCoordinates {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Matrix ι ι F) (Q : (Matrix ι ι F)ˣ) (j : ι) :
    let B := Q.inv * A * (↑Q : Matrix ι ι F)
    (↑Q : Matrix ι ι F).mulVec (fun i => B i j) =
      A.mulVec (fun i => (↑Q : Matrix ι ι F) i j) := by
  intro B
  have eq : Q.val * B = A * Q.val := by
    change Q.val * (Q.inv * A * Q.val) = A * Q.val
    rw [← mul_assoc, ← mul_assoc, Q.val_inv, one_mul]
  funext i
  exact congrArg (fun M : Matrix ι ι F => M i j) eq

private theorem similarityDeterminantByMultiplication {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P Rinv A : Matrix ι ι R) (invP : P * Rinv = 1) :
    Matrix.det (P * A * Rinv) = Matrix.det A := by
  have d := congrArg Matrix.det invP
  rw [Matrix.det_mul, Matrix.det_one] at d
  simp only [Matrix.det_mul]
  rw [mul_right_comm, d, one_mul]

-- The characteristic matrix tI - PAP⁻¹ is itself conjugated over F[t].
theorem matrixSimilarityInvariantsByDeterminantTraceAndCharacteristicMatrix
    {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (P : (Matrix ι ι F)ˣ) (A : Matrix ι ι F) :
    let B := (↑P : Matrix ι ι F) * A * P.inv
    B.det = A.det ∧ B.trace = A.trace ∧ B.charpoly = A.charpoly ∧
      spectrum F B = spectrum F A := by
  intro B
  let p : Matrix ι ι F := P
  let pi : Matrix ι ι F := P.inv
  have pp : p * pi = 1 := P.val_inv
  have ip : pi * p = 1 := P.inv_val
  have tr : B.trace = A.trace := by
    change Matrix.trace ((p * A) * pi) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, ip, one_mul]
  let liftC : Matrix ι ι F →+* Matrix ι ι F[X] := (Polynomial.C : F →+* F[X]).mapMatrix
  have pl : liftC p * liftC pi = 1 := by rw [← map_mul, pp, map_one]
  have commute :
      liftC p * Matrix.scalar ι (Polynomial.X : F[X]) =
        Matrix.scalar ι (Polynomial.X : F[X]) * liftC p :=
    (Matrix.scalar_comm _ (fun x => Commute.all _ x) _).symm
  have char :
      B.charmatrix = liftC p * A.charmatrix * liftC pi := by
    change Matrix.scalar ι (Polynomial.X : F[X]) - liftC (p * A * pi) =
      liftC p * (Matrix.scalar ι (Polynomial.X : F[X]) - liftC A) * liftC pi
    rw [Matrix.mul_sub, Matrix.sub_mul, commute, mul_assoc (Matrix.scalar ι (Polynomial.X : F[X])),
      pl, mul_one, map_mul, map_mul]
  have poly : B.charpoly = A.charpoly := by
    change B.charmatrix.det = A.charmatrix.det
    rw [char]
    exact similarityDeterminantByMultiplication _ _ _ pl
  refine ⟨similarityDeterminantByMultiplication p pi A pp, tr, poly, ?_⟩
  ext x
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, poly]

theorem matrixSimilarityPreservesGroupOrder {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    (P A : (Matrix ι ι F)ˣ) : orderOf (P * A * P⁻¹) = orderOf A := by
  have step : SemiconjBy P A (P * A * P⁻¹) := by
    change P * A = (P * A * P⁻¹) * P
    rw [mul_assoc (P * A), inv_mul_cancel, mul_one]
  exact (step.orderOf_eq P).symm

-- The two columns of Q are the two displayed eigenvectors; R is the explicit inverse.
theorem rationalMatrixEigenbasisExample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]
    R * Q = 1 ∧ Q * R = 1 ∧
    (fun i => Q i 0) = ![1, 0] ∧ (fun i => Q i 1) = ![1, 1] ∧
    A.mulVec ![1, 0] = ![1, 0] ∧ A.mulVec ![1, 1] = (2 : ℚ) • ![1, 1] ∧
    R * A * Q = D ∧ Q * D * R = A := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem upperAndLowerTriangularMatricesSimilar :
    let U : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let L : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
    P * P = 1 ∧ P * U * P = L ∧ U 1 0 = 0 ∧ L 1 0 ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, rfl, one_ne_zero⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- The note for dimensions at least three: these share trace and determinant
-- but have different characteristic polynomials, as evaluation at 2 shows.
theorem traceAndDeterminantDoNotDetermineCharacteristicPolynomial :
    let A : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![1, 6, 6]
    let B : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![2, 2, 9]
    A.trace = B.trace ∧ A.det = B.det ∧ A.charpoly ≠ B.charpoly := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Matrix.trace_diagonal, Fin.sum_univ_three]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_three]
  · intro eq
    have check := congrArg (Polynomial.eval (2 : ℚ)) eq
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Polynomial.eval_prod, Polynomial.eval_prod,
      Fin.prod_univ_three, Fin.prod_univ_three] at check
    norm_num at check

end

section

open Finset Subgroup
open scoped Pointwise

private abbrev ConjIllustrationS3 := Equiv.Perm (Fin 3)
private def conjIllustrationBy {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹
private def conjIllustrationH : Finset ConjIllustrationS3 := {1, Equiv.swap 0 1}
private def conjIllustrationK : Finset ConjIllustrationS3 := {1, Equiv.swap 0 2}
private def conjIllustrationL : Finset ConjIllustrationS3 := {1, Equiv.swap 1 2}

-- grp.cosets.conjugate-subset. The two constructions have different types.
theorem symmetricThreeConjugateElementsAndFamily :
    let S := (conjIllustrationH : Set ConjIllustrationS3)
    let T : Set ConjIllustrationS3 := Set.univ
    let A : Set ConjIllustrationS3 := {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
    let B : Set (Set ConjIllustrationS3) :=
      {(conjIllustrationH : Set ConjIllustrationS3), (conjIllustrationK : Set ConjIllustrationS3),
        (conjIllustrationL : Set ConjIllustrationS3)}
    {x | ∃ g ∈ T, ∃ s ∈ S, conjIllustrationBy g s = x} = A ∧
    {U | ∃ g ∈ T, conjIllustrationBy g '' S = U} = B ∧
    ¬ ∃ U : Subgroup ConjIllustrationS3, (U : Set ConjIllustrationS3) = A := by
  intro S T A B
  let F : Finset (Finset ConjIllustrationS3) :=
    (univ : Finset ConjIllustrationS3).image (fun g => conjIllustrationH.image (conjIllustrationBy g))
  have f : F = {conjIllustrationH, conjIllustrationK, conjIllustrationL} := by decide
  have a : F.biUnion id = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
    rw [f]
    decide
  have b : {U : Set ConjIllustrationS3 | ∃ g ∈ T, conjIllustrationBy g '' S = U} =
      (fun V : Finset ConjIllustrationS3 => (V : Set ConjIllustrationS3)) '' (F : Set (Finset ConjIllustrationS3)) := by
    ext U
    constructor
    · rintro ⟨g, _, rfl⟩
      refine ⟨conjIllustrationH.image (conjIllustrationBy g), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
      · exact Finset.coe_image
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hV
      exact ⟨g, Set.mem_univ _, Finset.coe_image.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · have a' : (↑(F.biUnion id) : Set ConjIllustrationS3) = A := by rw [a]; simp [A]
    rw [← a']
    ext x
    constructor
    · rintro ⟨g, _, s, hs, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
    · intro hx
      obtain ⟨V, hV, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hV
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨g, Set.mem_univ _, s, hs, rfl⟩
  · rw [b, f]
    simp [B]
  · rintro ⟨U, hU⟩
    let a : ConjIllustrationS3 := Equiv.swap 0 1
    let b : ConjIllustrationS3 := Equiv.swap 0 2
    have ha : a ∈ A := by simp [A, a]
    have hb : b ∈ A := by simp [A, b]
    have prod : a * b ∈ (U : Set ConjIllustrationS3) :=
      U.mul_mem (show a ∈ (U : Set ConjIllustrationS3) by rwa [hU])
        (show b ∈ (U : Set ConjIllustrationS3) by rwa [hU])
    rw [hU] at prod
    exact (by decide : a * b ∉ ({1, a, b, Equiv.swap 1 2} : Finset ConjIllustrationS3)) (by
      change a * b = 1 ∨ a * b = a ∨ a * b = b ∨ a * b = Equiv.swap 1 2 at prod
      simpa only [Finset.mem_insert, Finset.mem_singleton] using prod)

private def conjIllustrationRotationClass (n : ℕ) [NeZero n] (j : ZMod n) :
    Finset (DihedralGroup n) :=
  Finset.univ.image (fun g : DihedralGroup n => conjIllustrationBy g (DihedralGroup.r j))

private def conjIllustrationClassInRotations (n : ℕ) [NeZero n] (j : ZMod n) :
    Finset (DihedralGroup n) :=
  (Finset.univ : Finset (ZMod n)).image (fun i => conjIllustrationBy (DihedralGroup.r i) (DihedralGroup.r j))

-- Remarks following Exercise 6. In both dihedral examples the class within
-- the rotations is a singleton. The half-turn in D₆ has no split.
theorem indexTwoSplittingForRotationsInD5AndD6 :
    (∀ k : ZMod 5, conjIllustrationClassInRotations 5 k = {DihedralGroup.r k} ∧
      (conjIllustrationRotationClass 5 k).card = if k = 0 then 1 else 2) ∧
    (∀ k : ZMod 6, conjIllustrationClassInRotations 6 k = {DihedralGroup.r k} ∧
      (conjIllustrationRotationClass 6 k).card = if k = 0 ∨ k = 3 then 1 else 2) := by
  exact ⟨by decide, by decide⟩

private abbrev ConjIllustrationS4 := Equiv.Perm (Fin 4)
private def conjIllustrationEvenS4 : Finset ConjIllustrationS4 := univ.filter (fun g => g.sign = 1)
private def conjIllustration3Cycle : ConjIllustrationS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def conjIllustrationDoubleSwap : ConjIllustrationS4 := Equiv.swap 0 1 * Equiv.swap 2 3

theorem indexTwoSplittingAndCenterInA4 :
    let A := conjIllustrationEvenS4
    let c := conjIllustration3Cycle
    let d := conjIllustrationDoubleSwap
    (∀ g : ConjIllustrationS4, conjIllustrationBy g c = c → g ∈ A) ∧
    (∃ g : ConjIllustrationS4, g ∉ A ∧ conjIllustrationBy g d = d) ∧
    (A.image (fun g => conjIllustrationBy g c)).card = 4 ∧
    (A.image (fun g => conjIllustrationBy g c⁻¹)).card = 4 ∧
    (univ.image (fun g => conjIllustrationBy g c) : Finset ConjIllustrationS4).card = 8 ∧
    (A.image (fun g => conjIllustrationBy g d)) = univ.image (fun g => conjIllustrationBy g d) ∧
    (∀ p ∈ A, (∀ g ∈ A, conjIllustrationBy g p = p) → p = 1) := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

section

open Subgroup

@[instance_reducible]
private def orbitComparisonAction (G : Type*) [Group G] : MulAction G G where
  smul g x := g * x * g⁻¹
  one_smul x := show (1 : G) * x * (1 : G)⁻¹ = x by simp
  mul_smul g h x := show (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ by
    simp [mul_inv_rev, mul_assoc]

-- Comparison after grp.cosets.conjugate.proof-orbits-of-conjugation.
theorem conjugationOrbitStabilizerByCancellation {G : Type*} [Group G] (x : G) :
    letI := orbitComparisonAction G
    MulAction.stabilizer G x = centralizer ({x} : Set G) := by
  ext g
  change g * x * g⁻¹ = x ↔ g ∈ centralizer ({x} : Set G)
  rw [mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]

noncomputable def conjugationOrbitClassEquivCentralizerCosets {G : Type*} [Group G] (x : G) :
    Set.range (fun g : G => g * x * g⁻¹) ≃ G ⧸ centralizer ({x} : Set G) := by
  letI := orbitComparisonAction G
  exact (MulAction.orbitEquivQuotientStabilizer G x).trans
    (Subgroup.quotientEquivOfEq (conjugationOrbitStabilizerByCancellation x))

theorem conjugationOrbitClassEquivCentralizerCosets_symm_apply {G : Type*} [Group G] (x g : G) :
    ((conjugationOrbitClassEquivCentralizerCosets x).symm (QuotientGroup.mk g)).val =
      g * x * g⁻¹ := rfl

theorem conjugationOrbitClassCardinalityDividesGroupOrder {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card ↥(Set.range (fun g : G => g * x * g⁻¹)) = (centralizer ({x} : Set G)).index ∧
    Nat.card ↥(Set.range (fun g : G => g * x * g⁻¹)) * Nat.card (centralizer ({x} : Set G)) =
      Nat.card G ∧ Nat.card ↥(Set.range (fun g : G => g * x * g⁻¹)) ∣ Nat.card G := by
  have count : Nat.card ↥(Set.range (fun g : G => g * x * g⁻¹)) = (centralizer ({x} : Set G)).index :=
    Nat.card_congr (conjugationOrbitClassEquivCentralizerCosets x)
  have blocks := (centralizer ({x} : Set G)).index_mul_card
  rw [← count] at blocks
  exact ⟨count, blocks, ⟨_, blocks.symm⟩⟩

private def illustrationQuarterTurn : Equiv.Perm (ℚ × ℚ) where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp

private def illustrationReflection : Equiv.Perm (ℚ × ℚ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp

private def illustrationSquareVertex : Fin 4 → ℚ × ℚ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

-- Opening pair, the coordinate geometry and the labelled permutations agree.
theorem openingSquarePlaneGeometry :
    let R := illustrationQuarterTurn
    let S := illustrationReflection
    let v := illustrationSquareVertex
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    (∀ i, R (v i) = v (r i)) ∧ (∀ i, S (v i) = v (s i)) ∧
    (∀ p : ℚ × ℚ, (R * S * R⁻¹) p = (-p.1, p.2)) ∧
    (∀ p : ℚ × ℚ, (R ^ (2 : ℕ) * S * (R ^ (2 : ℕ))⁻¹) p = S p) ∧
    (∀ p : ℚ × ℚ, S p = p ↔ p.2 = 0) ∧
    (∀ p : ℚ × ℚ, (R * S * R⁻¹) p = p ↔ p.1 = 0) ∧
    (∀ p : ℚ × ℚ, (R p).1 = 0 ↔ p.2 = 0) := by
  dsimp only
  have turn (p : ℚ × ℚ) :
      (illustrationQuarterTurn * illustrationReflection * illustrationQuarterTurn⁻¹) p = (-p.1, p.2) := by
    change (-(-(-p.1)), p.2) = (-p.1, p.2)
    simp
  refine ⟨by decide, by decide, turn, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [pow_two]
    change (-(-p.1), -(-(-p.2))) = (p.1, -p.2)
    simp
  · intro p
    change (p.1, -p.2) = p ↔ p.2 = 0
    constructor
    · intro eq
      have h := congrArg Prod.snd eq
      change -p.2 = p.2 at h
      linarith
    · intro h
      exact Prod.ext rfl (by change -p.2 = p.2; rw [h, neg_zero])
  · intro p
    rw [turn]
    constructor
    · intro eq
      have h := congrArg Prod.fst eq
      change -p.1 = p.1 at h
      linarith
    · intro h
      exact Prod.ext (by change -p.1 = p.1; rw [h, neg_zero]) rfl
  · intro p
    change -p.2 = 0 ↔ p.2 = 0
    exact neg_eq_zero

end

section

variable {G : Type*} [Group G]

private def exerciseConj (g x : G) : G := g * x * g⁻¹

private theorem exerciseConjCompose (g k x : G) :
    exerciseConj (g * k) x = exerciseConj g (exerciseConj k x) := by
  simp [exerciseConj, mul_inv_rev, mul_assoc]

private theorem exerciseConjOne (x : G) : exerciseConj 1 x = x := by simp [exerciseConj]

private theorem exerciseRelabel {α : Type*} (p x : Equiv.Perm α) (i : α) :
    exerciseConj p x (p i) = p (x i) := by
  simp [exerciseConj, Equiv.Perm.mul_apply]

private abbrev ExerciseS4 := Equiv.Perm (Fin 4)
private abbrev ExerciseS3 := Equiv.Perm (Fin 3)
private abbrev exerciseS4Double : ExerciseS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev exerciseS4Cycle : ExerciseS4 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem exercise01RelabelledPermutations :
    exerciseConj exerciseS4Double (Equiv.swap 0 2 * Equiv.swap 2 3) =
      Equiv.swap 1 3 * Equiv.swap 3 2 ∧
    exerciseConj exerciseS4Cycle exerciseS4Double =
      Equiv.swap 1 2 * Equiv.swap 0 3 := by
  constructor
  · apply Equiv.ext
    intro z
    obtain ⟨i, rfl⟩ := exerciseS4Double.surjective z
    rw [exerciseRelabel]
    exact (by decide : ∀ i : Fin 4, exerciseS4Double ((Equiv.swap 0 2 * Equiv.swap 2 3 : ExerciseS4) i) =
      (Equiv.swap 1 3 * Equiv.swap 3 2 : ExerciseS4) (exerciseS4Double i)) i
  · apply Equiv.ext
    intro z
    obtain ⟨i, rfl⟩ := exerciseS4Cycle.surjective z
    rw [exerciseRelabel]
    exact (by decide : ∀ i : Fin 4, exerciseS4Cycle (exerciseS4Double i) =
      (Equiv.swap 1 2 * Equiv.swap 0 3 : ExerciseS4) (exerciseS4Cycle i)) i

private theorem exercise01ReflectionCrossesPower (r s : G) (rel : s * r = r⁻¹ * s) (k : ℕ) :
    s * r ^ k = (r⁻¹) ^ k * s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, rel, ← mul_assoc, ← pow_succ]

theorem exercise01Dihedral :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    exerciseConj r s = r ^ 2 * s ∧ exerciseConj s r = r ^ 3 := by
  dsimp only
  let r : DihedralGroup 4 := DihedralGroup.r 1
  let s : DihedralGroup 4 := DihedralGroup.sr 0
  have rel : s * r = r⁻¹ * s := by decide
  have inv : r⁻¹ = r ^ 3 := by decide
  have third : (r⁻¹) ^ 3 = r := by decide
  constructor
  · change r * s * r⁻¹ = r ^ 2 * s
    rw [mul_assoc, inv, exercise01ReflectionCrossesPower r s rel, third, ← mul_assoc, pow_two]
  · change s * r * s⁻¹ = r ^ 3
    rw [rel, mul_inv_cancel_right, inv]

theorem exercise01DihedralAsPermutations :
    let r : ExerciseS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : ExerciseS4 := Equiv.swap 1 3
    r ^ 2 * s = Equiv.swap 0 2 := by decide

theorem exercise01Quaternions :
    let z : QuaternionGroup 2 := QuaternionGroup.a 2
    let i : QuaternionGroup 2 := QuaternionGroup.a 1
    let j : QuaternionGroup 2 := QuaternionGroup.xa 0
    let k := i * j
    i⁻¹ = z * i ∧ j⁻¹ = z * j ∧ j * k = i ∧ k * i = j ∧
    exerciseConj i j = z * j ∧ exerciseConj j i = z * i := by
  dsimp only
  let z : QuaternionGroup 2 := QuaternionGroup.a 2
  let i : QuaternionGroup 2 := QuaternionGroup.a 1
  let j : QuaternionGroup 2 := QuaternionGroup.xa 0
  let k := i * j
  have iInv : i⁻¹ = z * i := by decide
  have jInv : j⁻¹ = z * j := by decide
  have jk : j * k = i := by decide
  have ki : k * i = j := by decide
  have jSquare : j * j = z := by decide
  have kSquare : k * k = z := by decide
  have kj : k * j = z * i := by rw [← ki]; rw [← mul_assoc, kSquare]
  have ji : j * i = z * k := by rw [← jk]; rw [← mul_assoc, jSquare]
  refine ⟨iInv, jInv, jk, ki, ?_, ?_⟩
  · change k * i⁻¹ = z * j
    rw [iInv, ← mul_assoc, show k * z = z * k by decide, mul_assoc, ki]
  · change (j * i) * j⁻¹ = z * i
    rw [ji, jInv, show (z * k) * (z * j) = k * j by decide, kj]

private abbrev ExerciseMatrix := Matrix (Fin 2) (Fin 2) ℚ

private def exercise01P : ExerciseMatrix := !![1, 1; 0, 1]
private def exercise01PInv : ExerciseMatrix := !![1, -1; 0, 1]
private def exercise01A : ExerciseMatrix := !![1, 0; 0, 2]
private def exercise01AInv : ExerciseMatrix := !![1, 0; 0, 1 / 2]

private def exercise01GLP : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨exercise01P, exercise01PInv, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exercise01P, exercise01PInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply], by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exercise01P, exercise01PInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

private def exercise01GLA : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨exercise01A, exercise01AInv, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exercise01A, exercise01AInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply], by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exercise01A, exercise01AInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

theorem exercise01MatrixProduct :
    exercise01P * exercise01A = !![1, 2; 0, 2] ∧
    (exerciseConj exercise01GLP exercise01GLA).val = !![1, 1; 0, 2] := by
  have pa : exercise01P * exercise01A = !![1, 2; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [exercise01P, exercise01A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨pa, ?_⟩
  change (exercise01P * exercise01A) * exercise01PInv = _
  rw [pa]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [exercise01PInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem exercise03ConjugationNatPowers (g x : G) (k : ℕ) :
    (exerciseConj g x) ^ k = exerciseConj g (x ^ k) := by
  induction k with
  | zero => simp [exerciseConj]
  | succ k ih =>
    unfold exerciseConj at *
    calc
      _ = (g * x ^ k * g⁻¹) * (g * x * g⁻¹) := by rw [pow_succ, ih]
      _ = g * x ^ k * (g⁻¹ * g) * x * g⁻¹ := by simp only [mul_assoc]
      _ = g * x ^ k * 1 * x * g⁻¹ := by rw [inv_mul_cancel]
      _ = g * x ^ k * x * g⁻¹ := by rw [mul_one]
      _ = _ := by rw [pow_succ, ← mul_assoc g]

theorem exercise03ConjugationIntegerPowers (g x : G) (k : ℤ) :
    (exerciseConj g x) ^ k = exerciseConj g (x ^ k) := by
  have inv : (exerciseConj g x)⁻¹ = exerciseConj g x⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    simp [exerciseConj, mul_assoc, ← mul_assoc x]
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using exercise03ConjugationNatPowers g x n
  | negSucc n =>
    calc
      _ = ((exerciseConj g x)⁻¹) ^ (n + 1) := by rw [zpow_negSucc, inv_pow]
      _ = (exerciseConj g x⁻¹) ^ (n + 1) := by rw [inv]
      _ = exerciseConj g (x⁻¹ ^ (n + 1)) := exercise03ConjugationNatPowers g x⁻¹ _
      _ = _ := by rw [zpow_negSucc, inv_pow]

theorem exercise07CyclicRotations (a b c : G) :
    exerciseConj a⁻¹ (a * b * c) = b * c * a ∧
      exerciseConj c (a * b * c) = c * a * b := by
  constructor <;> simp [exerciseConj, mul_assoc, ← mul_assoc a⁻¹]

theorem exercise07ReverseOrderWitness :
    let a : ExerciseS3 := Equiv.swap 0 1
    let b : ExerciseS3 := Equiv.swap 0 2
    let c : ExerciseS3 := Equiv.swap 0 1 * Equiv.swap 1 2
    c = (a * b)⁻¹ ∧ a * b * c = 1 ∧ a * c * b = c ∧
      ¬ IsConj (a * b * c) (a * c * b) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (Equiv.swap 0 1 * Equiv.swap 0 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) : ExerciseS3) = 1 by decide,
      show (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 2 : ExerciseS3) =
        Equiv.swap 0 1 * Equiv.swap 1 2 by decide, isConj_iff]
  rintro ⟨p, hp⟩
  simp only [mul_one, mul_inv_cancel] at hp
  exact (by decide : (1 : ExerciseS3) ≠ Equiv.swap 0 1 * Equiv.swap 1 2) hp

private def exerciseConjSet (g : G) (S : Set G) : Set G := exerciseConj g '' S

private theorem exerciseConjSetCompose (g k : G) (S : Set G) :
    exerciseConjSet (g * k) S = exerciseConjSet g (exerciseConjSet k S) := by
  rw [exerciseConjSet, exerciseConjSet, exerciseConjSet, Set.image_image]
  congr 1
  funext x
  exact exerciseConjCompose g k x

private theorem exerciseConjSetOne (S : Set G) : exerciseConjSet (1 : G) S = S := by
  have eq : exerciseConj (1 : G) = id := funext exerciseConjOne
  simp [exerciseConjSet, eq]

theorem exercise04CompareConjugateSets (H : Subgroup G) (x y : G) :
    exerciseConjSet x (H : Set G) = exerciseConjSet y H ↔ exerciseConjSet (y⁻¹ * x) H = H := by
  constructor
  · intro same
    have result := congrArg (exerciseConjSet y⁻¹) same
    rwa [← exerciseConjSetCompose, ← exerciseConjSetCompose, inv_mul_cancel, exerciseConjSetOne] at result
  · intro same
    have result := congrArg (exerciseConjSet y) same
    rwa [← exerciseConjSetCompose, mul_inv_cancel_left] at result

private def exercise04Normalizer (H : Subgroup G) : Subgroup G where
  carrier := {g | exerciseConjSet g (H : Set G) = H}
  one_mem' := exerciseConjSetOne _
  mul_mem' {g k} hg hk := by
    change exerciseConjSet g (H : Set G) = H at hg
    change exerciseConjSet k (H : Set G) = H at hk
    change exerciseConjSet (g * k) (H : Set G) = H
    rw [exerciseConjSetCompose, hk, hg]
  inv_mem' {g} hg := by
    have inv := congrArg (exerciseConjSet g⁻¹) hg
    rw [← exerciseConjSetCompose, inv_mul_cancel, exerciseConjSetOne] at inv
    exact inv.symm

theorem exercise04NormalizerContains (H : Subgroup G) : H ≤ exercise04Normalizer H := by
  intro h hm
  apply Set.Subset.antisymm
  · rintro x ⟨k, hk, rfl⟩
    exact H.mul_mem (H.mul_mem hm hk) (H.inv_mem hm)
  · intro k hk
    refine ⟨h⁻¹ * k * h, H.mul_mem (H.mul_mem (H.inv_mem hm) hk) hm, ?_⟩
    simp [exerciseConj, mul_assoc]

theorem exercise04CosetCriterion (H : Subgroup G) (x y : G) :
    exerciseConjSet x (H : Set G) = exerciseConjSet y H ↔
      x • (exercise04Normalizer H : Set G) = y • (exercise04Normalizer H : Set G) := by
  rw [eq_comm (a := x • (exercise04Normalizer H : Set G)), leftCoset_eq_iff]
  exact exercise04CompareConjugateSets H x y

private abbrev Exercise04Conjugates (H : Subgroup G) :=
  Set.range fun g : G => exerciseConjSet g (H : Set G)

noncomputable def exercise04CosetsEquivConjugates (H : Subgroup G) :
    (G ⧸ exercise04Normalizer H) ≃ Exercise04Conjugates H := by
  let f : (G ⧸ exercise04Normalizer H) → Exercise04Conjugates H :=
    Quotient.lift (fun g : G => ⟨exerciseConjSet g (H : Set G), g, rfl⟩) (fun a b rel => by
      have m : a⁻¹ * b ∈ exercise04Normalizer H := QuotientGroup.leftRel_apply.mp rel
      exact Subtype.ext ((exercise04CompareConjugateSets H b a).mpr m).symm)
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    induction x using Quotient.inductionOn' with
    | _ a =>
      induction y using Quotient.inductionOn' with
      | _ b =>
        have same : exerciseConjSet a (H : Set G) = exerciseConjSet b H := congrArg Subtype.val eq
        exact QuotientGroup.eq.mpr ((exercise04CompareConjugateSets H b a).mp same.symm)
  · rintro ⟨S, g, rfl⟩
    exact ⟨(g : G ⧸ exercise04Normalizer H), rfl⟩

theorem exercise04CountConjugates (H : Subgroup G) :
    Nat.card (Exercise04Conjugates H) = (exercise04Normalizer H).index :=
  Nat.card_congr (exercise04CosetsEquivConjugates H).symm


open DihedralGroup

private abbrev exercise02S (k : ZMod n) : DihedralGroup n := sr (-k)

theorem exercise02RotationConjugates (i k : ZMod n) :
    exerciseConj (r i) (r k) = r k ∧ exerciseConj (exercise02S i) (r k) = r (-k) := by
  constructor
  · simp only [exerciseConj, DihedralGroup.inv_r, r_mul_r, r.injEq]
    ring
  · simp only [exerciseConj, DihedralGroup.inv_sr, sr_mul_r, sr_mul_sr, r.injEq]
    ring

theorem exercise02ReflectionConjugates (i k : ZMod n) :
    exerciseConj (r i) (exercise02S k) = exercise02S (k + 2 * i) ∧
      exerciseConj (exercise02S i) (exercise02S k) = exercise02S (-k + 2 * i) := by
  constructor
  · simp only [exerciseConj, DihedralGroup.inv_r, r_mul_sr, sr_mul_r, sr.injEq]
    ring
  · simp only [exerciseConj, DihedralGroup.inv_sr, sr_mul_sr, r_mul_sr, sr.injEq]
    ring

theorem exercise02RotationPairs (i j : ZMod n) :
    IsConj (r i) (r j) ↔ j = i ∨ j = -i := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    change exerciseConj g (r i) = r j at hg
    cases g with
    | r k =>
      rw [(exercise02RotationConjugates k i).1, r.injEq] at hg
      exact Or.inl hg.symm
    | sr k =>
      have form : exercise02S (-k) = sr k := by simp
      rw [← form, (exercise02RotationConjugates (-k) i).2, r.injEq] at hg
      exact Or.inr hg.symm
  · rintro (rfl | rfl)
    · exact ⟨r 0, (exercise02RotationConjugates 0 _).1⟩
    · exact ⟨exercise02S 0, (exercise02RotationConjugates 0 _).2⟩

theorem exercise02ReflectionExponents (i j : ZMod n) :
    IsConj (exercise02S i) (exercise02S j) ↔ ∃ k : ZMod n, j = i + 2 * k := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    change exerciseConj g (exercise02S i) = exercise02S j at hg
    cases g with
    | r k =>
      rw [(exercise02ReflectionConjugates k i).1] at hg
      exact ⟨k, neg_injective (sr.inj hg).symm⟩
    | sr k =>
      have form : exercise02S (-k) = sr k := by simp
      rw [← form, (exercise02ReflectionConjugates (-k) i).2] at hg
      have exp := neg_injective (sr.inj hg).symm
      refine ⟨-k - i, exp.trans ?_⟩
      ring
  · rintro ⟨k, rfl⟩
    exact ⟨r k, (exercise02ReflectionConjugates k i).1⟩

private theorem exercise02ReflectionNeverRotation (i j : ZMod n) :
    ¬ IsConj (r i) (exercise02S j) := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  change exerciseConj g (r i) = exercise02S j at hg
  cases g with
  | r k => rw [(exercise02RotationConjugates k i).1] at hg; cases hg
  | sr k =>
    have form : exercise02S (-k) = sr k := by simp
    rw [← form, (exercise02RotationConjugates (-k) i).2] at hg
    cases hg

private def exercise02FiniteClass {M : Type*} [Group M] [Fintype M] [DecidableEq M] (x : M) : Finset M :=
  Finset.univ.image (fun g => exerciseConj g x)

theorem exercise02DihedralFiveClasses :
    let a : Finset (DihedralGroup 5) := {1}
    let b : Finset (DihedralGroup 5) := {r 1, r 4}
    let c : Finset (DihedralGroup 5) := {r 2, r 3}
    let d : Finset (DihedralGroup 5) := {exercise02S 0, exercise02S 1, exercise02S 2, exercise02S 3, exercise02S 4}
    exercise02FiniteClass 1 = a ∧ exercise02FiniteClass (r 1) = b ∧
    exercise02FiniteClass (r 2) = c ∧ exercise02FiniteClass (exercise02S 0) = d ∧
    a ∪ b ∪ c ∪ d = Finset.univ ∧ a.card = 1 ∧ b.card = 2 ∧ c.card = 2 ∧ d.card = 5 := by decide

theorem exercise02DihedralSixClasses :
    let a : Finset (DihedralGroup 6) := {1}
    let b : Finset (DihedralGroup 6) := {r 3}
    let c : Finset (DihedralGroup 6) := {r 1, r 5}
    let d : Finset (DihedralGroup 6) := {r 2, r 4}
    let e : Finset (DihedralGroup 6) := {exercise02S 0, exercise02S 2, exercise02S 4}
    let f : Finset (DihedralGroup 6) := {exercise02S 1, exercise02S 3, exercise02S 5}
    exercise02FiniteClass 1 = a ∧ exercise02FiniteClass (r 3) = b ∧
    exercise02FiniteClass (r 1) = c ∧ exercise02FiniteClass (r 2) = d ∧
    exercise02FiniteClass (exercise02S 0) = e ∧ exercise02FiniteClass (exercise02S 1) = f ∧
    a ∪ b ∪ c ∪ d ∪ e ∪ f = Finset.univ ∧
    a.card = 1 ∧ b.card = 1 ∧ c.card = 2 ∧ d.card = 2 ∧ e.card = 3 ∧ f.card = 3 := by decide

theorem exercise09DihedralInverse (x : DihedralGroup n) : IsConj x x⁻¹ := by
  rw [isConj_iff]
  cases x with
  | r k => exact ⟨exercise02S 0, (exercise02RotationConjugates 0 k).2⟩
  | sr k => exact ⟨1, by simp only [one_mul, inv_one, mul_one, DihedralGroup.inv_sr]⟩

theorem exercise09InverseThreeCycleNotEvenConjugate :
    ∀ p : ExerciseS4, exerciseConj p exerciseS4Cycle = exerciseS4Cycle⁻¹ →
      p = Equiv.swap 1 2 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 0 1 := by
  intro p h
  have point (i : Fin 4) : p (exerciseS4Cycle i) = exerciseS4Cycle⁻¹ (p i) := by
    rw [← exerciseRelabel, h]
  exact (by decide : ∀ q : ExerciseS4,
    (∀ i : Fin 4, q (exerciseS4Cycle i) = exerciseS4Cycle⁻¹ (q i)) →
      q = Equiv.swap 1 2 ∨ q = Equiv.swap 0 2 ∨ q = Equiv.swap 0 1) p point

theorem exercise09OddConjugators :
    ¬ ∃ p : ExerciseS4, p ∈ alternatingGroup (Fin 4) ∧
      exerciseConj p exerciseS4Cycle = exerciseS4Cycle⁻¹ := by
  rintro ⟨p, hp, eq⟩
  have sign := Equiv.Perm.mem_alternatingGroup.mp hp
  rcases exercise09InverseThreeCycleNotEvenConjugate p eq with rfl | rfl | rfl
  · exact (by decide : Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) ≠ 1) sign
  · exact (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) ≠ 1) sign
  · exact (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) ≠ 1) sign

private def exercise09FixedPoints {α : Type*} (p : Equiv.Perm α) : Set α := {i | p i = i}

private theorem exercise09FixedPointTransport {α : Type*} (p x : Equiv.Perm α) :
    p '' exercise09FixedPoints x = exercise09FixedPoints (exerciseConj p x) := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    change x j = j at hj
    change exerciseConj p x (p j) = p j
    rw [exerciseRelabel, hj]
  · intro hm
    obtain ⟨j, rfl⟩ := p.surjective i
    change exerciseConj p x (p j) = p j at hm
    rw [exerciseRelabel] at hm
    exact ⟨j, p.injective hm, rfl⟩

theorem exercise09OrderTwoDifferentFixedPoints :
    orderOf (Equiv.swap 0 1 : ExerciseS4) = 2 ∧ orderOf exerciseS4Double = 2 ∧
    ¬ IsConj (Equiv.swap 0 1 : ExerciseS4) exerciseS4Double := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide), ?_⟩
  rw [isConj_iff]
  rintro ⟨p, eq⟩
  have count := (p.injective.injOn (s := exercise09FixedPoints (Equiv.swap 0 1 : ExerciseS4))).ncard_image
  rw [exercise09FixedPointTransport, show exerciseConj p (Equiv.swap 0 1 : ExerciseS4) =
    exerciseS4Double from eq] at count
  have fixed (x : ExerciseS4) : (exercise09FixedPoints x).ncard =
      ((Finset.univ : Finset (Fin 4)).filter (fun i => x i = i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [exercise09FixedPoints]
  rw [fixed, fixed] at count
  exact (by decide : ¬ (((Finset.univ : Finset (Fin 4)).filter (fun i => exerciseS4Double i = i)).card =
    ((Finset.univ : Finset (Fin 4)).filter (fun i => (Equiv.swap 0 1) i = i)).card)) count

private def exercise02RotationIndex [NeZero n] (i : ZMod n) : Fin (n / 2 + 1) :=
  ⟨min i.val (-i).val, by
    by_cases zero : i = 0
    · simp [zero]
    · have h : NeZero i := ⟨zero⟩
      rw [ZMod.val_neg_of_ne_zero]
      have below := ZMod.val_lt i
      omega⟩

private theorem exercise02RotationIndexFiber [NeZero n] (i j : ZMod n) :
    exercise02RotationIndex i = exercise02RotationIndex j ↔ IsConj (r i) (r j) := by
  rw [exercise02RotationPairs]
  constructor
  · intro equality
    have vals : min i.val (-i).val = min j.val (-j).val := congrArg Fin.val equality
    by_cases a : i.val ≤ (-i).val <;> by_cases b : j.val ≤ (-j).val
    · rw [min_eq_left a, min_eq_left b] at vals
      exact Or.inl (ZMod.val_injective n vals).symm
    · rw [min_eq_left a, min_eq_right (by omega : (-j).val ≤ j.val)] at vals
      exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg (ZMod.val_injective n vals).symm)
    · rw [min_eq_right (by omega : (-i).val ≤ i.val), min_eq_left b] at vals
      exact Or.inr (ZMod.val_injective n vals).symm
    · rw [min_eq_right (by omega : (-i).val ≤ i.val), min_eq_right (by omega : (-j).val ≤ j.val)] at vals
      exact Or.inl (neg_injective (ZMod.val_injective n vals)).symm
  · rintro (rfl | rfl)
    · rfl
    · apply Fin.ext
      change min i.val (-i).val = min (-i).val (-(-i)).val
      rw [neg_neg, min_comm]

private theorem exercise02RotationIndexSurj (n : ℕ) [NeZero n] :
    Function.Surjective (exercise02RotationIndex (n := n)) := by
  intro key
  let i : ZMod n := key.val
  have npos := NeZero.pos n
  have below := key.isLt
  have eq : i.val = key.val := ZMod.val_natCast_of_lt (by omega)
  refine ⟨i, Fin.ext ?_⟩
  change min i.val (-i).val = key.val
  by_cases zero : i = 0
  · rw [zero, neg_zero, min_self, ← zero, eq]
  · have : NeZero i := ⟨zero⟩
    rw [ZMod.val_neg_of_ne_zero, eq, min_eq_left]
    omega

private theorem exercise02OddReflections (n : ℕ) (odd : Odd n) (i j : ZMod n) :
    IsConj (exercise02S i) (exercise02S j) := by
  obtain ⟨m, hm⟩ := odd
  have one : (2 : ZMod n) * (((m + 1 : ℕ) : ZMod n)) = 1 := by
    have zero : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    have hz : (2 : ZMod n) * (m : ZMod n) + 1 = 0 := by
      have casted := congrArg (fun q : ℕ => (q : ZMod n)) hm
      push_cast at casted
      exact casted.symm.trans zero
    push_cast
    linear_combination hz
  apply (exercise02ReflectionExponents i j).mpr
  refine ⟨(((m + 1 : ℕ) : ZMod n)) * (j - i), ?_⟩
  rw [← mul_assoc, one, one_mul]
  ring

private def exercise02Parity (i : ZMod n) : Fin 2 := ⟨i.val % 2, by omega⟩

private theorem exercise02EvenReflectionParity [NeZero n] (even : Even n) (i j : ZMod n) :
    exercise02Parity i = exercise02Parity j ↔ IsConj (exercise02S i) (exercise02S j) := by
  rw [exercise02ReflectionExponents]
  constructor
  · intro same
    have valSame : i.val % 2 = j.val % 2 := congrArg Fin.val same
    have equiv : (j.val : ℤ) = (i.val : ℤ) + 2 * (((j.val : ℤ) - i.val) / 2) := by omega
    refine ⟨(((j.val : ℤ) - i.val) / 2 : ℤ), ?_⟩
    have casted := congrArg (fun k : ℤ => (k : ZMod n)) equiv
    push_cast at casted
    simpa only [ZMod.natCast_zmod_val] using casted
  · rintro ⟨k, rfl⟩
    let j := i + 2 * k
    have castEq : (((i.val : ℤ) + 2 * k.val : ℤ) : ZMod n) = ((j.val : ℤ) : ZMod n) := by
      push_cast
      simp only [ZMod.natCast_zmod_val, j]
    have div := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp castEq
    have two : (2 : ℤ) ∣ (n : ℤ) := by
      obtain ⟨q, hq⟩ := even
      exact ⟨q, by exact_mod_cast (show n = 2 * q by omega)⟩
    have twoDiv := dvd_trans two div
    apply Fin.ext
    change i.val % 2 = j.val % 2
    omega

private noncomputable def exercise02ClassIndexEquiv (n m : ℕ) [NeZero n]
    (reflection : ZMod n → Fin m) (onto : Function.Surjective reflection)
    (fibers : ∀ a b, reflection a = reflection b ↔ IsConj (exercise02S a) (exercise02S b)) :
    ConjClasses (DihedralGroup n) ≃ Fin (n / 2 + 1) ⊕ Fin m := by
  let key : DihedralGroup n → Fin (n / 2 + 1) ⊕ Fin m :=
    fun d => match d with
    | r i => Sum.inl (exercise02RotationIndex i)
    | sr i => Sum.inr (reflection (-i))
  have keys (a b : DihedralGroup n) : key a = key b ↔ IsConj a b := by
    cases a with
    | r i =>
      cases b with
      | r j =>
        change Sum.inl (exercise02RotationIndex i) = (Sum.inl (exercise02RotationIndex j) :
          Fin (n / 2 + 1) ⊕ Fin m) ↔ _
        rw [Sum.inl.injEq, exercise02RotationIndexFiber]
      | sr j =>
        have never : ¬ IsConj (r i) (sr j) := by
          simpa only [exercise02S, neg_neg] using exercise02ReflectionNeverRotation i (-j)
        change Sum.inl (exercise02RotationIndex i) = Sum.inr (reflection (-j)) ↔ IsConj (r i) (sr j)
        constructor
        · intro h
          cases h
        · exact fun h => (never h).elim
    | sr i =>
      cases b with
      | r j =>
        have never : ¬ IsConj (sr i) (r j) := by
          have hr : ¬ IsConj (r j) (sr i) := by
            simpa only [exercise02S, neg_neg] using exercise02ReflectionNeverRotation j (-i)
          exact fun c => hr c.symm
        change Sum.inr (reflection (-i)) = Sum.inl (exercise02RotationIndex j) ↔ IsConj (sr i) (r j)
        constructor
        · intro h
          cases h
        · exact fun h => (never h).elim
      | sr j =>
        change Sum.inr (reflection (-i)) = (Sum.inr (reflection (-j)) :
          Fin (n / 2 + 1) ⊕ Fin m) ↔ IsConj (sr i) (sr j)
        rw [Sum.inr.injEq]
        simpa only [exercise02S, neg_neg] using fibers (-i) (-j)
  let f : ConjClasses (DihedralGroup n) → Fin (n / 2 + 1) ⊕ Fin m :=
    Quotient.lift key (fun a b rel => (keys a b).2 rel)
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((keys a b).mp eq)
  · rintro (a | b)
    · obtain ⟨i, hi⟩ := exercise02RotationIndexSurj n a
      exact ⟨ConjClasses.mk (r i), congrArg Sum.inl hi⟩
    · obtain ⟨i, hi⟩ := onto b
      refine ⟨ConjClasses.mk (exercise02S i), ?_⟩
      change Sum.inr (reflection (-(-i))) = Sum.inr b
      rw [neg_neg, hi]

theorem exercise02OddClassCount (n : ℕ) (odd : Odd n) :
    Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2 := by
  have : NeZero n := ⟨by obtain ⟨k, hk⟩ := odd; omega⟩
  have equiv := exercise02ClassIndexEquiv n 1 (fun _ => 0)
    (fun t => ⟨0, Subsingleton.elim _ _⟩)
    (fun a b => ⟨fun _ => exercise02OddReflections n odd a b, fun _ => rfl⟩)
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨k, hk⟩ := odd
  omega

theorem exercise02EvenClassCount (n : ℕ) (even : Even n) (atLeast : 3 ≤ n) :
    Nat.card (ConjClasses (DihedralGroup n)) = (n + 6) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have onto : Function.Surjective (exercise02Parity (n := n)) := by
    intro x
    have less := x.isLt
    refine ⟨(x.val : ZMod n), Fin.ext ?_⟩
    change (x.val : ZMod n).val % 2 = x.val
    rw [ZMod.val_natCast_of_lt (by omega : x.val < n), Nat.mod_eq_of_lt less]
  have equiv := exercise02ClassIndexEquiv n 2 exercise02Parity onto (exercise02EvenReflectionParity even)
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem exercise05NonnegativePowers (a x : G) (t : ℤ) (relation : exerciseConj a x = x ^ t) (k : ℕ) :
    exerciseConj (a ^ k) x = x ^ (t ^ k) := by
  induction k with
  | zero => simp [exerciseConjOne]
  | succ k ih =>
    rw [pow_succ', exerciseConjCompose, ih, ← exercise03ConjugationIntegerPowers, relation, ← zpow_mul, pow_succ']

private theorem exerciseConjUndo (a x : G) : exerciseConj a⁻¹ (exerciseConj a x) = x := by
  rw [← exerciseConjCompose, inv_mul_cancel, exerciseConjOne]

theorem exercise05InfiniteOrderOnlyUnits (a x : G) (t : ℤ) (relation : exerciseConj a x = x ^ t)
    (inf : orderOf x = 0) (u : ℤ) (back : exerciseConj a⁻¹ x = x ^ u) :
    t = 1 ∨ t = -1 := by
  have eq := congrArg (exerciseConj a) back
  rw [← exerciseConjCompose, mul_inv_cancel, exerciseConjOne, ← exercise03ConjugationIntegerPowers,
    relation, ← zpow_mul] at eq
  have dvd := (orderOf_dvd_sub_iff_zpow_eq_zpow (x := x) (a := t * u) (b := 1)).mpr
    (by simpa only [zpow_one] using eq.symm)
  rw [inf, Nat.cast_zero, zero_dvd_iff] at dvd
  have one : t * u = 1 := by omega
  exact Int.isUnit_iff.mp ⟨⟨t, u, one, by rwa [mul_comm]⟩, rfl⟩

theorem exercise05UnitInverseConjugation (a x : G) (t : ℤ) (relation : exerciseConj a x = x ^ t)
    (unit : t = 1 ∨ t = -1) (k : ℕ) : exerciseConj (a⁻¹ ^ k) x = x ^ (t ^ k) := by
  have sq : t * t = 1 := by rcases unit with rfl | rfl <;> decide
  have solved : x = (exerciseConj a⁻¹ x) ^ t := by
    have result := congrArg (exerciseConj a⁻¹) relation
    rwa [exerciseConjUndo, ← exercise03ConjugationIntegerPowers] at result
  have back : exerciseConj a⁻¹ x = x ^ t := by
    calc
      _ = (exerciseConj a⁻¹ x) ^ (t * t) := by rw [sq, zpow_one]
      _ = ((exerciseConj a⁻¹ x) ^ t) ^ t := by rw [zpow_mul]
      _ = _ := by rw [← solved]
  exact exercise05NonnegativePowers a⁻¹ x t back k

theorem exercise05FiniteModularInverse (a x : G) (t : ℤ) (relation : exerciseConj a x = x ^ t)
    (fin : 0 < orderOf x) :
    ∃ u : ℤ, (orderOf x : ℤ) ∣ t * u - 1 ∧
      ∀ k : ℕ, exerciseConj (a⁻¹ ^ k) x = x ^ (u ^ k) := by
  have sameOrder : orderOf (x ^ t) = orderOf x := by
    rw [← relation]
    exact orderOf_injective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective x
  have coprime : Int.gcd (orderOf x : ℤ) t = 1 := by
    by_cases zero : t = 0
    · rw [zero, zpow_zero, orderOf_one] at sameOrder
      simp [zero, ← sameOrder]
    · have eq := (orderOf_zpow' x zero).symm.trans sameOrder
      change orderOf x / Int.gcd (orderOf x : ℤ) t = orderOf x at eq
      have positive : 0 < Int.gcd (orderOf x : ℤ) t := Nat.gcd_pos_of_pos_left _ fin
      by_contra neq
      have gt : 1 < Int.gcd (orderOf x : ℤ) t := by omega
      exact (Nat.ne_of_lt (Nat.div_lt_self fin gt)) eq
  let u := Int.gcdB (orderOf x : ℤ) t
  have bezout := Int.gcd_eq_gcd_ab (orderOf x : ℤ) t
  rw [coprime, Nat.cast_one] at bezout
  have divided : (orderOf x : ℤ) ∣ t * u - 1 := by
    refine ⟨-Int.gcdA (orderOf x : ℤ) t, ?_⟩
    change t * Int.gcdB (orderOf x : ℤ) t - 1 = _
    linarith
  have forward : exerciseConj a (x ^ u) = x := by
    rw [← exercise03ConjugationIntegerPowers, relation, ← zpow_mul]
    simpa only [zpow_one] using (orderOf_dvd_sub_iff_zpow_eq_zpow (x := x)).mp divided
  have back : exerciseConj a⁻¹ x = x ^ u := by
    have result := congrArg (exerciseConj a⁻¹) forward
    rwa [exerciseConjUndo, eq_comm] at result
  exact ⟨u, divided, exercise05NonnegativePowers a⁻¹ x u back⟩


private theorem exercise05TranslationPower (R : Type*) [Ring R] (m : ℤ) (q : R) :
    ((Equiv.constVAdd R (1 : R)) ^ m) q = (m : R) + q := by
  have equality := ((Equiv.constVAddHom R R).map_zpow (Multiplicative.ofAdd (1 : R)) m).symm
  change (Equiv.constVAdd R (1 : R)) ^ m = _ at equality
  rw [equality]
  change ((Multiplicative.ofAdd (1 : R)) ^ m).toAdd + q = _
  change m • (1 : R) + q = _
  simp

private def exercise05ScaleTwo : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 (by norm_num)

theorem exercise05AffineCounterexample :
    let a := exercise05ScaleTwo
    let x := Equiv.constVAdd ℚ (1 : ℚ)
    exerciseConj a x = x ^ 2 ∧
      (∀ q : ℚ, exerciseConj a⁻¹ x q = q + 1 / 2) ∧
      ¬ ∃ m : ℤ, exerciseConj a⁻¹ x = x ^ m := by
  dsimp only
  have backward (q : ℚ) : exerciseConj exercise05ScaleTwo⁻¹ (Equiv.constVAdd ℚ (1 : ℚ)) q = q + 1 / 2 := by
    change (2 : ℚ)⁻¹ * (1 + 2 * q) = _
    ring
  refine ⟨?_, backward, ?_⟩
  · apply Equiv.ext
    intro q
    have power := exercise05TranslationPower ℚ 2 q
    change ((Equiv.constVAdd ℚ (1 : ℚ)) ^ ((2 : ℕ) : ℤ)) q = _ at power
    rw [zpow_natCast] at power
    change 2 * (1 + (2 : ℚ)⁻¹ * q) = _
    rw [power]
    push_cast
    ring
  · rintro ⟨m, hm⟩
    have atZero := congrArg (fun p : Equiv.Perm ℚ => p 0) hm
    rw [backward, exercise05TranslationPower] at atZero
    have even : (m : ℚ) * 2 = 1 := by linarith
    exact (by omega : m * 2 ≠ 1) (by exact_mod_cast even)

theorem exercise05AllIntegerPowers (a x : G) (t : ℤ) (relation : exerciseConj a x = x ^ t) :
    (∀ k : ℤ, ∃ u : ℤ, exerciseConj (a ^ k) x = x ^ u) ↔
      0 < orderOf x ∨ t = 1 ∨ t = -1 := by
  constructor
  · intro all
    by_cases nonzero : 0 < orderOf x
    · exact Or.inl nonzero
    · obtain ⟨u, back⟩ := all (-1)
      rw [zpow_neg_one] at back
      exact Or.inr (exercise05InfiniteOrderOnlyUnits a x t relation (by omega) u back)
  · intro cases k
    cases k with
    | ofNat k =>
      exact ⟨t ^ k, by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        exercise05NonnegativePowers a x t relation k⟩
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      rcases cases with fin | unit
      · obtain ⟨u, _, all⟩ := exercise05FiniteModularInverse a x t relation fin
        exact ⟨u ^ (k + 1), all _⟩
      · exact ⟨t ^ (k + 1), exercise05UnitInverseConjugation a x t relation unit _⟩

private def exercise05SignChange : Equiv.Perm ℚ := Equiv.mulLeft₀ (-1) (by norm_num)

theorem exercise05InfiniteDihedralInstance :
    let a := exercise05SignChange
    let x := Equiv.constVAdd ℚ (1 : ℚ)
    exerciseConj a x = x⁻¹ ∧ orderOf x = 0 ∧
      ∀ k : ℕ, exerciseConj (a ^ k) x = x ^ ((-1 : ℤ) ^ k) ∧
        exerciseConj (a⁻¹ ^ k) x = x ^ ((-1 : ℤ) ^ k) := by
  dsimp only
  have relation : exerciseConj exercise05SignChange (Equiv.constVAdd ℚ (1 : ℚ)) =
      (Equiv.constVAdd ℚ (1 : ℚ)) ^ (-1 : ℤ) := by
    apply Equiv.ext
    intro q
    rw [exercise05TranslationPower]
    change (-1 : ℚ) * (1 + (-1 : ℚ)⁻¹ * q) = _
    push_cast
    ring
  refine ⟨by simpa only [zpow_neg_one] using relation, ?_, ?_⟩
  · have eq := congrArg (fun p : Equiv.Perm ℚ => p 0) (zpow_pow_orderOf
      (x := Equiv.constVAdd ℚ (1 : ℚ)) (i := (1 : ℤ)))
    rw [zpow_one] at eq
    change ((Equiv.constVAdd ℚ (1 : ℚ)) ^ ((orderOf (Equiv.constVAdd ℚ (1 : ℚ)) : ℕ) : ℤ)) 0 = 0
      at eq
    rw [exercise05TranslationPower, add_zero] at eq
    exact_mod_cast eq
  · intro k
    exact ⟨exercise05NonnegativePowers _ _ (-1) relation k,
      exercise05UnitInverseConjugation _ _ (-1) relation (Or.inr rfl) k⟩

private def exercise05ScaleSeven : Equiv.Perm (ZMod 7) where
  toFun q := 2 * q
  invFun q := 4 * q
  left_inv q := by dsimp only; rw [← mul_assoc, show (4 : ZMod 7) * 2 = 1 by decide, one_mul]
  right_inv q := by dsimp only; rw [← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide, one_mul]
private def exercise05TranslateSeven : Equiv.Perm (ZMod 7) := Equiv.constVAdd (ZMod 7) (1 : ZMod 7)

theorem exercise05FiniteAffineInstance :
    exerciseConj exercise05ScaleSeven exercise05TranslateSeven = exercise05TranslateSeven ^ (2 : ℤ) ∧
    exerciseConj exercise05ScaleSeven⁻¹ exercise05TranslateSeven = exercise05TranslateSeven ^ (4 : ℤ) ∧
    (∀ k : ℕ, exerciseConj (exercise05ScaleSeven⁻¹ ^ k) exercise05TranslateSeven =
      exercise05TranslateSeven ^ ((4 : ℤ) ^ k)) := by
  have back : exerciseConj exercise05ScaleSeven⁻¹ exercise05TranslateSeven =
      exercise05TranslateSeven ^ (4 : ℤ) := by decide
  exact ⟨by decide, back, exercise05NonnegativePowers _ _ 4 back⟩

private def exercise06Class (H : Subgroup G) (h : G) : Set G := {x | ∃ k ∈ H, exerciseConj k h = x}

private def exercise06Centralizer (h : G) : Set G := {g | g * h = h * g}

theorem exercise06ClassInclusion (H : Subgroup G) (h : G) (hh : h ∈ H) :
    exercise06Class H h ⊆ conjugatesOf h ∩ (H : Set G) := by
  rintro x ⟨k, hk, rfl⟩
  exact ⟨isConj_iff.mpr ⟨k, rfl⟩, H.mul_mem (H.mul_mem hk hh) (H.inv_mem hk)⟩

theorem exercise06CentralizerCriterion (H : Subgroup G) (h : G) (hh : h ∈ H) :
    exercise06Class H h = conjugatesOf h ↔ (H : Set G) * exercise06Centralizer h = Set.univ := by
  constructor
  · intro equality
    apply Set.eq_univ_of_forall
    intro g
    have mem : exerciseConj g h ∈ exercise06Class H h := by
      rw [equality]
      exact isConj_iff.mpr ⟨g, rfl⟩
    obtain ⟨k, hk, eq⟩ := mem
    have commuted := congrArg (fun x => exerciseConj k⁻¹ x) eq
    rw [← exerciseConjCompose, ← exerciseConjCompose, inv_mul_cancel, exerciseConjOne] at commuted
    have commute : k⁻¹ * g ∈ exercise06Centralizer h := by
      have right := congrArg (· * (k⁻¹ * g)) commuted.symm
      change (k⁻¹ * g) * h * (k⁻¹ * g)⁻¹ * (k⁻¹ * g) = h * (k⁻¹ * g) at right
      rwa [inv_mul_cancel_right] at right
    exact Set.mem_mul.mpr ⟨k, hk, k⁻¹ * g, commute, mul_inv_cancel_left _ _⟩
  · intro whole
    refine Set.Subset.antisymm (fun _ hx => (exercise06ClassInclusion H h hh hx).1) ?_
    intro x hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hx
    have mem : g ∈ (H : Set G) * exercise06Centralizer h := by rw [whole]; exact Set.mem_univ _
    obtain ⟨k, hk, c, hc, rfl⟩ := Set.mem_mul.mp mem
    have fix : exerciseConj c h = h := by
      change c * h = h * c at hc
      unfold exerciseConj
      rw [hc, mul_inv_cancel_right]
    refine ⟨k, hk, ?_⟩
    change exerciseConj k h = exerciseConj (k * c) h
    rw [exerciseConjCompose, fix]

private abbrev exercise06S3Cycle : ExerciseS3 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev exercise06S3Swap : ExerciseS3 := Equiv.swap 0 1
private def exercise06EvenS3 : Finset ExerciseS3 := Finset.univ.filter fun p => Equiv.Perm.sign p = 1

private def exercise06FiniteClass {M : Type*} [Group M] [DecidableEq M] (S : Finset M) (h : M) : Finset M :=
  S.image (fun g => exerciseConj g h)

theorem exercise06ExamplesInS3 :
    exercise06FiniteClass Finset.univ exercise06S3Swap = {exercise06S3Swap, Equiv.swap 0 2, Equiv.swap 1 2} ∧
    ¬ exercise06FiniteClass Finset.univ exercise06S3Swap ⊆ {1, exercise06S3Swap} ∧
    exercise06FiniteClass exercise06EvenS3 exercise06S3Cycle = {exercise06S3Cycle} ∧
    exercise06FiniteClass Finset.univ exercise06S3Cycle ∩ exercise06EvenS3 =
      {exercise06S3Cycle, exercise06S3Cycle⁻¹} := by decide

private def exercise06EvenS4 : Finset ExerciseS4 := Finset.univ.filter fun p => Equiv.Perm.sign p = 1
private def exercise06CentralizersInS4 (h : ExerciseS4) : Finset ExerciseS4 :=
  Finset.univ.filter fun p => p * h = h * p

theorem exercise06CentralizerAndClassTests :
    exercise06CentralizersInS4 exerciseS4Cycle = {1, exerciseS4Cycle, exerciseS4Cycle⁻¹} ∧
    exercise06CentralizersInS4 exerciseS4Cycle ⊆ exercise06EvenS4 ∧
    (Equiv.swap 0 1 : ExerciseS4) ∈ exercise06CentralizersInS4 exerciseS4Double ∧
    (Equiv.swap 0 1 : ExerciseS4) ∉ exercise06EvenS4 ∧
    (exercise06FiniteClass Finset.univ exerciseS4Cycle).card = 8 ∧
    (exercise06FiniteClass exercise06EvenS4 exerciseS4Cycle).card = 4 ∧
    exercise06FiniteClass Finset.univ exerciseS4Double =
      {exerciseS4Double, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} ∧
    exercise06FiniteClass exercise06EvenS4 exerciseS4Double =
      {exerciseS4Double, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} := by decide

private theorem exercise06OutsideLeft (H : Subgroup G) (idx : H.index = 2) (g : G) (outside : g ∉ H) :
    g • (H : Set G) = (H : Set G)ᶜ := by
  obtain ⟨q, _, unique⟩ := (Nat.card_eq_two_iff' ((1 : G) : G ⧸ H)).mp idx
  have other {a : G} (ha : a ∉ H) : (a : G ⧸ H) = q := by
    apply unique
    intro same
    have mem := QuotientGroup.eq.mp same.symm
    exact ha (by simpa using mem)
  ext a
  change a ∈ g • (H : Set G) ↔ a ∉ H
  rw [mem_leftCoset_iff]
  constructor
  · intro hm ha
    have gInv : g⁻¹ ∈ H := by
      have h' := H.mul_mem hm (H.inv_mem ha)
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using h'
    exact outside (H.inv_mem_iff.mp gInv)
  · intro ha
    exact QuotientGroup.eq.mp ((other outside).trans (other ha).symm)

private theorem exercise06IndexTwoConjugation (H : Subgroup G) (idx : H.index = 2) (g : G) :
    exerciseConjSet g (H : Set G) = H := by
  have contain (k : G) : exerciseConjSet k (H : Set G) ⊆ H := by
    by_cases inH : k ∈ H
    · have eq : exerciseConjSet k (H : Set G) = H := exercise04NormalizerContains H inH
      rw [eq]
    · rintro y ⟨h, hh, rfl⟩
      by_contra outside
      have coset : exerciseConj k h ∈ k • (H : Set G) := by
        rw [exercise06OutsideLeft H idx k inH]
        exact outside
      have solved : h * k⁻¹ ∈ H := by
        rw [mem_leftCoset_iff] at coset
        simpa [exerciseConj, ← mul_assoc, inv_mul_cancel] using coset
      have kInv : k⁻¹ ∈ H := by
        have product := H.mul_mem (H.inv_mem hh) solved
        simpa only [inv_mul_cancel_left] using product
      exact inH (H.inv_mem_iff.mp kInv)
  apply (contain g).antisymm
  intro x hx
  have inInv : exerciseConj g⁻¹ x ∈ H := contain g⁻¹ ⟨x, hx, rfl⟩
  refine ⟨_, inInv, ?_⟩
  rw [← exerciseConjCompose, mul_inv_cancel, exerciseConjOne]

private theorem exercise06OutsideRight (H : Subgroup G) (idx : H.index = 2) (g : G) (outside : g ∉ H) :
    MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ := by
  have norm : H.Normal := ⟨fun h hh k => by
    have mem : exerciseConj k h ∈ exerciseConjSet k (H : Set G) := ⟨h, hh, rfl⟩
    rwa [exercise06IndexTwoConjugation H idx k] at mem⟩
  rw [← eq_cosets_of_normal H norm, exercise06OutsideLeft H idx g outside]

theorem exercise06IndexTwoCentralizerAlternatives (H : Subgroup G) (idx : H.index = 2) (h : G) :
    (exercise06Centralizer h ⊆ (H : Set G) →
      (H : Set G) * exercise06Centralizer h = (H : Set G)) ∧
    (¬ exercise06Centralizer h ⊆ (H : Set G) →
      (H : Set G) * exercise06Centralizer h = (Set.univ : Set G)) := by
  have ident : (1 : G) ∈ exercise06Centralizer h := by simp [exercise06Centralizer]
  constructor
  · intro inside
    apply Set.Subset.antisymm
    · rintro x ⟨k, hk, c, hc, rfl⟩
      exact H.mul_mem hk (inside hc)
    · exact fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, ident, mul_one x⟩
  · intro fail
    obtain ⟨c, hc, outside⟩ := Set.not_subset.mp fail
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ H
    · exact Set.mem_mul.mpr ⟨x, hx, 1, ident, mul_one x⟩
    · have hcoset : x ∈ MulOpposite.op c • (H : Set G) := by
        rw [exercise06OutsideRight H idx c outside]
        exact hx
      change x ∈ (fun k : G => k * c) '' (H : Set G) at hcoset
      obtain ⟨k, hk, rfl⟩ := hcoset
      exact Set.mul_mem_mul hk hc

theorem exercise06IndexTwoClassSplit (H : Subgroup G) (idx : H.index = 2) (h : G)
    (g : G) (outside : g ∉ H) :
    conjugatesOf h = exercise06Class H h ∪ exercise06Class H (exerciseConj g h) ∧
    exerciseConj g '' exercise06Class H h = exercise06Class H (exerciseConj g h) := by
  have norm := exercise06IndexTwoConjugation H idx
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := isConj_iff.mp hx
      by_cases aIn : a ∈ H
      · exact Or.inl ⟨a, aIn, rfl⟩
      · have coset : a ∈ MulOpposite.op g • (H : Set G) := by
          rw [exercise06OutsideRight H idx g outside]
          exact aIn
        change a ∈ (fun k : G => k * g) '' (H : Set G) at coset
        obtain ⟨k, hk, rfl⟩ := coset
        exact Or.inr ⟨k, hk, (exerciseConjCompose k g h).symm⟩
    · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
      · exact isConj_iff.mpr ⟨k, rfl⟩
      · exact isConj_iff.mpr ⟨k * g, exerciseConjCompose k g h⟩
  · have commute (k : G) :
        exerciseConj g (exerciseConj k h) = exerciseConj (exerciseConj g k) (exerciseConj g h) := by
      rw [← exerciseConjCompose, ← exerciseConjCompose]
      congr 1
      unfold exerciseConj
      rw [inv_mul_cancel_right]
    ext x
    constructor
    · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
      have mem : exerciseConj g k ∈ exerciseConjSet g (H : Set G) := ⟨k, hk, rfl⟩
      rw [norm] at mem
      exact ⟨exerciseConj g k, mem, (commute k).symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hkIn : k ∈ exerciseConjSet g (H : Set G) := by rwa [norm]
      obtain ⟨a, ha, rfl⟩ := hkIn
      exact ⟨exerciseConj a h, ⟨a, ha, rfl⟩, commute a⟩

private def exercise08Image (g : ExerciseS4) (S : Finset ExerciseS4) := S.image (exerciseConj g)
private def exercise08Orbit (U : Finset ExerciseS4) (S : Finset ExerciseS4) := U.image (exercise08Image · S)
private def exercise08Even : Finset ExerciseS4 := Finset.univ.filter fun p => Equiv.Perm.sign p = 1

private def exercise08Double13 : ExerciseS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def exercise08Double14 : ExerciseS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def exercise08V : Finset ExerciseS4 := {1, exerciseS4Double, exercise08Double13, exercise08Double14}

private def exercise08OrderTwo (g : ExerciseS4) : Finset ExerciseS4 := {1, g}
private def exercise08OrderThree (g : ExerciseS4) : Finset ExerciseS4 := {1, g, g⁻¹}

private def exercise08Cycles (i j k : Fin 4) : ExerciseS4 := Equiv.swap i j * Equiv.swap j k

theorem exercise08RelabelWitnesses :
    exerciseS4Cycle ∈ exercise08Even ∧ exerciseS4Cycle⁻¹ ∈ exercise08Even ∧
    exerciseConj exerciseS4Cycle exerciseS4Double = exercise08Double14 ∧
    exerciseConj exerciseS4Cycle⁻¹ exerciseS4Double = exercise08Double13 ∧
    exerciseS4Double ∈ exercise08Even ∧ exercise08Double13 ∈ exercise08Even ∧ exercise08Double14 ∈ exercise08Even ∧
    exerciseS4Double 3 = 2 ∧ exercise08Double13 3 = 1 ∧ exercise08Double14 3 = 0 := by decide

private theorem exercise08SupportTransport (p x : ExerciseS4) (i : Fin 4) :
    exerciseConj p x (p i) = p i ↔ x i = i := by
  rw [exerciseRelabel]
  exact p.injective.eq_iff

theorem exercise08FourPointStabilizers :
    (Finset.univ.filter fun p : ExerciseS4 => p ∈ exercise08Even ∧ p 3 = 3) =
      exercise08OrderThree exerciseS4Cycle ∧
    (Finset.univ.filter fun p : ExerciseS4 => p ∈ exercise08Even ∧ p 2 = 2) =
      exercise08OrderThree (exercise08Cycles 0 1 3) ∧
    (Finset.univ.filter fun p : ExerciseS4 => p ∈ exercise08Even ∧ p 1 = 1) =
      exercise08OrderThree (exercise08Cycles 0 2 3) ∧
    (Finset.univ.filter fun p : ExerciseS4 => p ∈ exercise08Even ∧ p 0 = 0) =
      exercise08OrderThree (exercise08Cycles 1 2 3) := by decide

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise08AlternatingFourSubgroupClasses :
    exercise08Orbit exercise08Even {1} = {{1}} ∧
    exercise08Orbit exercise08Even exercise08Even = {exercise08Even} ∧
    exercise08Orbit exercise08Even exercise08V = {exercise08V} ∧
    exercise08Orbit exercise08Even (exercise08OrderTwo exerciseS4Double) =
      {exercise08OrderTwo exerciseS4Double, exercise08OrderTwo exercise08Double13,
        exercise08OrderTwo exercise08Double14} ∧
    exercise08Orbit exercise08Even (exercise08OrderThree exerciseS4Cycle) =
      {exercise08OrderThree exerciseS4Cycle, exercise08OrderThree (exercise08Cycles 0 1 3),
        exercise08OrderThree (exercise08Cycles 0 2 3), exercise08OrderThree (exercise08Cycles 1 2 3)} := by decide

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise08SymmetricFourSubgroupClasses :
    let a : ExerciseS4 := Equiv.swap 0 1
    let b : ExerciseS4 := Equiv.swap 2 3
    let U : Finset ExerciseS4 := Finset.univ
    let selected := {exercise08OrderTwo a, exercise08OrderTwo b,
      exercise08OrderTwo exerciseS4Double, exercise08OrderTwo exercise08Double13}
    exerciseConj exercise08Double13 a = b ∧
    exerciseConj (Equiv.swap 1 2) exerciseS4Double = exercise08Double13 ∧
    exercise08Orbit U (exercise08OrderTwo a) ∩ selected =
      {exercise08OrderTwo a, exercise08OrderTwo b} ∧
    exercise08Orbit U (exercise08OrderTwo exerciseS4Double) ∩ selected =
      {exercise08OrderTwo exerciseS4Double, exercise08OrderTwo exercise08Double13} := by decide

private def exercise08At (i : Fin 4) : Finset ExerciseS4 :=
  Finset.univ.filter fun p => p ∈ exercise08Even ∧ p i = i

private theorem exercise08SignConjugation (p x : ExerciseS4) :
    Equiv.Perm.sign (exerciseConj p x) = Equiv.Perm.sign x := by
  rw [exerciseConj, map_mul, map_mul, map_inv]
  calc
    _ = (Equiv.Perm.sign p * (Equiv.Perm.sign p)⁻¹) * Equiv.Perm.sign x := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

theorem exercise08ConjugationRelabelsStabilizer (p : ExerciseS4) (i : Fin 4) :
    exercise08Image p (exercise08At i) = exercise08At (p i) := by
  ext x
  simp only [exercise08Image, exercise08At, exercise08Even, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨even, fixed⟩, rfl⟩
    exact ⟨(exercise08SignConjugation p y).trans even,
      (exercise08SupportTransport p y i).mpr fixed⟩
  · rintro ⟨even, fixed⟩
    let y := exerciseConj p⁻¹ x
    have equality : exerciseConj p y = x := by
      dsimp [y]
      rw [← exerciseConjCompose, mul_inv_cancel, exerciseConjOne]
    refine ⟨y, ⟨?_, ?_⟩, equality⟩
    · simpa only [exercise08SignConjugation, y] using even
    · exact (exercise08SupportTransport p y i).mp (equality ▸ fixed)

theorem exercise08ConjugationPreservesListSize (p : ExerciseS4) (S : Finset ExerciseS4) :
    (exercise08Image p S).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y eq
  have eq' := congrArg (exerciseConj p⁻¹) eq
  rwa [← exerciseConjCompose, ← exerciseConjCompose, inv_mul_cancel, exerciseConjOne, exerciseConjOne] at eq'

theorem exercise08RelabelsFourOrderThreeSubgroups :
    exercise08Image exerciseS4Double (exercise08OrderThree exerciseS4Cycle) =
      exercise08OrderThree (exercise08Cycles 0 1 3) ∧
    exercise08Image exercise08Double13 (exercise08OrderThree exerciseS4Cycle) =
      exercise08OrderThree (exercise08Cycles 0 2 3) ∧
    exercise08Image exercise08Double14 (exercise08OrderThree exerciseS4Cycle) =
      exercise08OrderThree (exercise08Cycles 1 2 3) := by
  obtain ⟨a, b, c, d⟩ := exercise08FourPointStabilizers
  change exercise08At 3 = _ at a
  change exercise08At 2 = _ at b
  change exercise08At 1 = _ at c
  change exercise08At 0 = _ at d
  rw [← a, ← b, ← c, ← d, exercise08ConjugationRelabelsStabilizer, exercise08ConjugationRelabelsStabilizer,
    exercise08ConjugationRelabelsStabilizer]
  exact ⟨rfl, rfl, rfl⟩

private def exercise05AffineNormalForm (ab : Fin 3 × Fin 7) : Equiv.Perm (ZMod 7) :=
  exercise05TranslateSeven ^ ab.2.val * exercise05ScaleSeven ^ ab.1.val

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 19000 in
private def exercise05AffineSubgroup : Subgroup (Equiv.Perm (ZMod 7)) where
  carrier := Set.range exercise05AffineNormalForm
  one_mem' := ⟨(0, 0), rfl⟩
  mul_mem' {x y} := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact (by decide : ∀ i j : Fin 3 × Fin 7, ∃ k : Fin 3 × Fin 7,
      exercise05AffineNormalForm k = exercise05AffineNormalForm i * exercise05AffineNormalForm j) a b
  inv_mem' {x} := by
    rintro ⟨a, rfl⟩
    exact (by decide : ∀ i : Fin 3 × Fin 7, ∃ j : Fin 3 × Fin 7,
      exercise05AffineNormalForm j = (exercise05AffineNormalForm i)⁻¹) a

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 19000 in
theorem exercise05AffineOrderTwentyOne :
    exercise05AffineSubgroup = Subgroup.closure {exercise05ScaleSeven, exercise05TranslateSeven} ∧
    Nat.card exercise05AffineSubgroup = 21 := by
  let L : Subgroup (Equiv.Perm (ZMod 7)) := Subgroup.closure {exercise05ScaleSeven, exercise05TranslateSeven}
  have translateIn : exercise05TranslateSeven ∈ L := Subgroup.subset_closure (by simp)
  have scaleIn : exercise05ScaleSeven ∈ L := Subgroup.subset_closure (by simp)
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact L.mul_mem (L.pow_mem translateIn b.val) (L.pow_mem scaleIn a.val)
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases hx with rfl | (rfl : x = exercise05TranslateSeven)
    · exact ⟨(1, 0), by decide⟩
    · exact ⟨(0, 1), by decide⟩
  · have inj : Function.Injective exercise05AffineNormalForm :=
      (by decide : ∀ i j : Fin 3 × Fin 7, exercise05AffineNormalForm i = exercise05AffineNormalForm j → i = j)
    change Nat.card (Set.range exercise05AffineNormalForm) = 21
    rw [← Nat.card_congr (Equiv.ofInjective exercise05AffineNormalForm inj), Nat.card_prod, Nat.card_fin, Nat.card_fin]

end

section

variable {G : Type*} [Group G]

-- x.grp.cosets.conjugation.14(a), transport the equation through inverse conjugation.
theorem exerciseConjugateCentralizerTransport (g x : G) :
    {z : G | Commute z (MulAut.conj g x)} = MulAut.conj g '' {z : G | Commute z x} := by
  ext z
  constructor
  · intro hz
    refine ⟨(MulAut.conj g).symm z, ?_, (MulAut.conj g).apply_symm_apply z⟩
    change Commute z (MulAut.conj g x) at hz
    have mapped := hz.map (MulAut.conj g).symm.toMonoidHom
    change Commute ((MulAut.conj g).symm z) ((MulAut.conj g).symm (MulAut.conj g x)) at mapped
    rwa [MulEquiv.symm_apply_apply] at mapped
  · rintro ⟨t, ht, rfl⟩
    exact (show Commute t x from ht).map (MulAut.conj g).toMonoidHom

-- x.grp.cosets.conjugation.14(b), restrict conjugation and its inverse to the square-root fibers.
def exerciseConjugateSquareRoots (g x : G) :
    {z : G // z ^ 2 = x} ≃ {z : G // z ^ 2 = MulAut.conj g x} where
  toFun z := ⟨MulAut.conj g z.val, by rw [← map_pow, z.property]⟩
  invFun z := ⟨(MulAut.conj g).symm z.val, by rw [← map_pow, z.property, MulEquiv.symm_apply_apply]⟩
  left_inv z := Subtype.ext ((MulAut.conj g).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((MulAut.conj g).apply_symm_apply z.val)

private abbrev ExerciseConjS4 := Equiv.Perm (Fin 4)
private def exerciseConj123 : ExerciseConjS4 := List.formPerm [0,1,2]
private def exerciseConj234 : ExerciseConjS4 := List.formPerm [1,2,3]
private def exerciseConj1234 : ExerciseConjS4 := List.formPerm [0,1,2,3]

-- x.grp.cosets.conjugation.14(c), exclude order six, then a 3-cycle's root must be its inverse.
set_option maxRecDepth 10000 in
theorem exerciseConjS4SquareRoot123 (z : ExerciseConjS4) :
    z ^ 2 = exerciseConj123 ↔ z = exerciseConj123⁻¹ := by
  constructor
  · intro square
    have sixth : z ^ 6 = 1 := by
      rw [show (6 : ℕ) = 2*3 by decide, pow_mul, square]
      decide
    have possibilities : z ^ 2 = 1 ∨ z ^ 3 = 1 :=
      (by decide : ∀ q : ExerciseConjS4, q ^ 6 = 1 → q ^ 2 = 1 ∨ q ^ 3 = 1) z sixth
    have three : z ^ 3 = 1 :=
      possibilities.resolve_left (fun h => (by decide : exerciseConj123 ≠ 1) (square.symm.trans h))
    have inv : z ^ 2 = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show (2 + 1 : ℕ) = 3 by decide, three]
    rw [← square, inv, inv_inv]
  · rintro rfl
    decide

theorem exerciseConjS4SquareRoot234 (z : ExerciseConjS4) :
    z ^ 2 = exerciseConj234 ↔ z = exerciseConj234⁻¹ := by
  have relabel : MulAut.conj exerciseConj1234 exerciseConj123 = exerciseConj234 := by decide
  rw [← relabel]
  let e := exerciseConjS4SquareRoot123 ((MulAut.conj exerciseConj1234).symm z)
  have cond : z ^ 2 = MulAut.conj exerciseConj1234 exerciseConj123 ↔
      ((MulAut.conj exerciseConj1234).symm z) ^ 2 = exerciseConj123 := by
    constructor
    · intro eq
      rw [← map_pow, eq, MulEquiv.symm_apply_apply]
    · intro eq
      apply (MulAut.conj exerciseConj1234).symm.injective
      rwa [map_pow, MulEquiv.symm_apply_apply]
  rw [cond, e, ← map_inv]
  exact ⟨fun h => (MulAut.conj exerciseConj1234).symm_apply_eq.mp h,
    fun h => (MulAut.conj exerciseConj1234).symm_apply_eq.mpr h⟩

private def exerciseConjPointCentralizer (x : G) : Subgroup G where
  carrier := {g | g * x = x * g}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change Commute g x at hg
    change Commute h x at hh
    exact hg.mul_left hh
  inv_mem' := by
    intro g hg
    change Commute g x at hg
    exact hg.inv_left

private theorem exerciseConjClassEqualIff (x g h : G) :
    MulAut.conj g x = MulAut.conj h x ↔ h⁻¹*g ∈ exerciseConjPointCentralizer x := by
  change g*x*g⁻¹ = h*x*h⁻¹ ↔ (h⁻¹*g)*x = x*(h⁻¹*g)
  constructor
  · intro eq
    calc
      _ = h⁻¹*(g*x*g⁻¹)*g := by group
      _ = h⁻¹*(h*x*h⁻¹)*g := by rw [eq]
      _ = _ := by group
  · intro eq
    calc
      _ = h*((h⁻¹*g)*x)*g⁻¹ := by group
      _ = h*(x*(h⁻¹*g))*g⁻¹ := by rw [eq]
      _ = _ := by group

-- x.grp.cosets.conjugation.15, gC ↦ gxg⁻¹ is well-defined, injective, and onto the named class.
noncomputable def exerciseConjClassFromCosets (x : G) :
    (G ⧸ exerciseConjPointCentralizer x) ≃ Set.range (fun g : G => MulAut.conj g x) :=
  Equiv.ofBijective
    (Quotient.lift (fun g : G => ⟨MulAut.conj g x, g, rfl⟩) (fun g h rel => by
      apply Subtype.ext
      exact (exerciseConjClassEqualIff x h g).mpr (QuotientGroup.eq.mp (Quotient.sound rel)) |>.symm))
    ⟨fun a b => Quotient.inductionOn₂ a b (fun g h eq =>
      QuotientGroup.eq.mpr ((exerciseConjClassEqualIff x h g).mp (congrArg Subtype.val eq).symm)),
      fun ⟨_, g, eq⟩ => ⟨QuotientGroup.mk g, Subtype.ext eq⟩⟩

theorem exerciseConjClassSizeDivides (x : G) :
    Nat.card (Set.range fun g : G => MulAut.conj g x) ∣ Nat.card G := by
  rw [← Nat.card_congr (exerciseConjClassFromCosets x), ← Subgroup.index_eq_card]
  exact Subgroup.index_dvd_card _

-- x.grp.cosets.conjugation.16, iterate the conjugation relation, then set k = orderOf a.
theorem exerciseConjIteratesPower (a x : G) (t : ℤ)
    (rel : MulAut.conj a x = x ^ t) (k : ℕ) :
    MulAut.conj (a ^ k) x = x ^ (t ^ k) := by
  induction k with
  | zero => simp [MulAut.one_def]
  | succ k ih =>
    rw [pow_succ' a k, map_mul, MulAut.mul_def, MulEquiv.trans_apply, ih,
      map_zpow, rel, ← zpow_mul, pow_succ' t k]

theorem exerciseConjExponentCongruence (a x : G) (t : ℤ)
    (rel : MulAut.conj a x = x ^ t) :
    (orderOf x : ℤ) ∣ t ^ orderOf a - 1 := by
  have step := exerciseConjIteratesPower a x t rel (orderOf a)
  rw [pow_orderOf_eq_one, map_one, MulAut.one_def, MulEquiv.refl_apply] at step
  exact orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (step.symm.trans (zpow_one x).symm)

theorem exerciseConjOrderThreeFiveImpossible (a x : G) (ha : orderOf a = 3) (hx : orderOf x = 5) :
    MulAut.conj a x ≠ x ^ (2 : ℤ) := by
  intro rel
  have impossible := exerciseConjExponentCongruence a x 2 rel
  rw [ha, hx] at impossible
  exact (by decide : ¬ (5 : ℤ) ∣ 2^3-1) impossible

end

section

variable {G : Type*} [Group G]

private abbrev exerciseConjSubgroup (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

-- Exercise 10, finite sets with the same cardinality cannot be properly included.
theorem exerciseFiniteConjugateContainmentEquality (g : G) (H : Subgroup G) [Finite H]
    (contain : exerciseConjSubgroup g H ≤ H) : exerciseConjSubgroup g H = H := by
  have count : Nat.card (exerciseConjSubgroup g H) = Nat.card H :=
    (Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).symm
  exact Subgroup.eq_of_le_of_card_ge contain count.ge

-- Exercise 10, the bijection m ↦ 2m explains the failure for infinite sets.
def exerciseIntegersToEvens : ℤ ≃ {x : ℤ // 2 ∣ x} where
  toFun x := ⟨2*x, x, rfl⟩
  invFun x := x.val / 2
  left_inv x := by change (2*x)/2 = x; omega
  right_inv x := by
    apply Subtype.ext
    have := x.property
    change 2*(x.val/2) = x.val
    omega

theorem exerciseEvenIntegersProper : {x : ℤ | 2 ∣ x} ⊂ (Set.univ : Set ℤ) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
  intro eq
  have h : (1 : ℤ) ∈ {x : ℤ | 2 ∣ x} := eq.symm ▸ Set.mem_univ _
  exact (by decide : ¬ (2 : ℤ) ∣ 1) h

-- Exercise 12(a), the conjugating equivalence preserves cardinality even for infinite H.
theorem exerciseUniqueCardSubgroupConjugate (H : Subgroup G)
    (unique : ∀ K : Subgroup G, Cardinal.mk K = Cardinal.mk H → K = H) (g : G) :
    exerciseConjSubgroup g H = H :=
  unique _ (Cardinal.mk_congr ((MulAut.conj g).subgroupMap H).toEquiv.symm)

-- Exercise 12(b), the cyclic subgroup of order n in D_n is unique because all reflections have order two.
theorem exerciseDihedralUniqueCyclicOfOrder {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (DihedralGroup n)) (cyclic : IsCyclic H) (size : Nat.card H = n) :
    H = Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g, hg, rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.mp cyclic
  rw [Nat.card_zpowers] at size
  match g with
  | .r i =>
    have inside : DihedralGroup.r i ∈ Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
      rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr inside)
    rw [Nat.card_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_r_one, size]
  | .sr i =>
    rw [DihedralGroup.orderOf_sr] at size
    omega

theorem exerciseDihedralRotationsFixedByConjugation {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    exerciseConjSubgroup g (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) =
      Subgroup.zpowers (DihedralGroup.r (1 : ZMod n)) := by
  let R := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
  let e := (MulAut.conj g).subgroupMap R
  apply exerciseDihedralUniqueCyclicOfOrder hn
  · exact isCyclic_of_surjective e.toMonoidHom e.surjective
  · exact (Nat.card_congr e.toEquiv).symm.trans (by change Nat.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))) = n; rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one])

-- Exercise 13(a), aH is the right coset of the conjugate subgroup with representative a.
theorem exerciseLeftCosetAsConjugateRight (a : G) (H : Subgroup G) :
    a • (H : Set G) = MulOpposite.op a • (exerciseConjSubgroup a H : Set G) := by
  ext x
  rw [mem_leftCoset_iff, mem_rightCoset_iff]
  change a⁻¹*x ∈ H ↔ x*a⁻¹ ∈ exerciseConjSubgroup a H
  constructor
  · intro hx
    refine ⟨a⁻¹*x, hx, ?_⟩
    change a * (a⁻¹*x) * a⁻¹ = x*a⁻¹
    group
  · rintro ⟨h, hh, eq⟩
    change a*h*a⁻¹ = x*a⁻¹ at eq
    have algebra : a⁻¹ * x = h := by
      calc
        _ = a⁻¹*(x*a⁻¹)*a := by group
        _ = a⁻¹*(a*h*a⁻¹)*a := by rw [← eq]
        _ = _ := by group
    rwa [algebra]

theorem exerciseLeftCosetIsRightIffConjugateFixed (a : G) (H : Subgroup G) :
    (∃ b : G, a • (H : Set G) = MulOpposite.op b • (H : Set G)) ↔
      exerciseConjSubgroup a H = H := by
  constructor
  · rintro ⟨b, ab⟩
    have mem : a ∈ MulOpposite.op b • (H : Set G) :=
      ab ▸ (by simpa using mem_leftCoset a H.one_mem)
    have meet := (rightCoset_eq_iff H).mpr ((mem_rightCoset_iff b).mp mem)
    have both : MulOpposite.op a • (exerciseConjSubgroup a H : Set G) =
        MulOpposite.op a • (H : Set G) := (exerciseLeftCosetAsConjugateRight a H).symm.trans (ab.trans meet)
    apply SetLike.coe_injective
    change (Equiv.mulRight a) '' (exerciseConjSubgroup a H : Set G) =
      (Equiv.mulRight a) '' (H : Set G) at both
    exact (Equiv.mulRight a).injective.image_injective both
  · intro eq
    exact ⟨a, by rw [exerciseLeftCosetAsConjugateRight a H, eq]⟩

private abbrev ExerciseConjCosetsS3 := Equiv.Perm (Fin 3)
private def exerciseConjCosetsH : Finset ExerciseConjCosetsS3 := {1, Equiv.swap 0 1}
private def exerciseConjCosetsK : Finset ExerciseConjCosetsS3 := {1, Equiv.swap 0 2}
private def exerciseConjCosetsA : ExerciseConjCosetsS3 := Equiv.swap 0 2
private def exerciseConjCosetsB : ExerciseConjCosetsS3 := Equiv.swap 1 2
private def exerciseConjCosetsR : ExerciseConjCosetsS3 := List.formPerm [0,1,2]

-- Exercises 11 and 13, exact S₃ conjugate and explicit left and right cosets.
theorem exerciseConjS3Cosets :
    exerciseConjCosetsH.image (MulAut.conj exerciseConjCosetsA) = {1, exerciseConjCosetsB} ∧
    exerciseConjCosetsH.image (MulAut.conj exerciseConjCosetsA) ≠ exerciseConjCosetsH ∧
    {exerciseConjCosetsA} * exerciseConjCosetsH = {exerciseConjCosetsA, exerciseConjCosetsR} ∧
    (exerciseConjCosetsH.image (MulAut.conj exerciseConjCosetsA)) * {exerciseConjCosetsA} =
      {exerciseConjCosetsA, exerciseConjCosetsR} ∧
    exerciseConjCosetsH * {exerciseConjCosetsA} = {exerciseConjCosetsA, exerciseConjCosetsR ^ 2} ∧
    exerciseConjCosetsH * {exerciseConjCosetsB} = {exerciseConjCosetsB, exerciseConjCosetsR} ∧
    (∀ b : ExerciseConjCosetsS3,
      {exerciseConjCosetsA} * exerciseConjCosetsH ≠ exerciseConjCosetsH * {b}) := by decide

-- Exercise 19(a), insert g⁻¹g between the two factors, in both directions.
theorem exerciseConjProductImages (g : G) (H K : Set G) :
    MulAut.conj g '' (H*K) = (MulAut.conj g '' H) * (MulAut.conj g '' K) := by
  ext x
  constructor
  · rintro ⟨_, ⟨h, hh, k, hk, rfl⟩, rfl⟩
    exact ⟨MulAut.conj g h, ⟨h, hh, rfl⟩, MulAut.conj g k, ⟨k, hk, rfl⟩, (map_mul _ _ _).symm⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨h*k, ⟨h, hh, k, hk, rfl⟩, map_mul _ _ _⟩

theorem exerciseConjProductSubgroup (g : G) (H K P : Subgroup G)
    (carrier : (P : Set G) = (H : Set G) * (K : Set G)) :
    (exerciseConjSubgroup g P : Set G) =
      (exerciseConjSubgroup g H : Set G) * (exerciseConjSubgroup g K : Set G) := by
  change MulAut.conj g '' (P : Set G) = _
  rw [carrier]
  exact exerciseConjProductImages g H K

theorem exerciseConjProductCommutesIff (g : G) (H K : Set G) :
    (MulAut.conj g '' H) * (MulAut.conj g '' K) =
      (MulAut.conj g '' K) * (MulAut.conj g '' H) ↔ H*K = K*H := by
  rw [← exerciseConjProductImages, ← exerciseConjProductImages]
  exact (MulAut.conj g).injective.image_injective.eq_iff

-- Exercise 19(c), conjugation by (23) exchanges the two four-element product sets.
theorem exerciseConjS3ProductsSwap :
    exerciseConjCosetsH.image (MulAut.conj exerciseConjCosetsB) = exerciseConjCosetsK ∧
    exerciseConjCosetsK.image (MulAut.conj exerciseConjCosetsB) = exerciseConjCosetsH ∧
    (exerciseConjCosetsH * exerciseConjCosetsK).image (MulAut.conj exerciseConjCosetsB) =
      exerciseConjCosetsK * exerciseConjCosetsH ∧
    (exerciseConjCosetsH * exerciseConjCosetsK).card = 4 ∧
    (exerciseConjCosetsK * exerciseConjCosetsH).card = 4 ∧ ¬ 4 ∣ Fintype.card ExerciseConjCosetsS3 := by decide

end

section

variable {G : Type*} [Group G]

-- x.grp.cosets.conjugation.18(a), if g² commutes then g does because its order is odd.
theorem exerciseOddInverseConjugateIsOne (odd : Odd (Nat.card G)) (g x : G)
    (toInverse : MulAut.conj g x = x⁻¹) : x = 1 := by
  have two : MulAut.conj (g ^ 2) x = x := by
    rw [pow_two, map_mul, MulAut.mul_def, MulEquiv.trans_apply, toInverse, map_inv, toInverse, inv_inv]
  have commuteTwo : Commute (g ^ 2) x := by
    change g ^ 2 * x * (g ^ 2)⁻¹ = x at two
    exact mul_inv_eq_iff_eq_mul.mp two
  obtain ⟨j, gj⟩ := odd.of_dvd_nat (orderOf_dvd_natCard g)
  have gj' : orderOf g = 2*j+1 := by omega
  have power : (g ^ 2) ^ (j+1) = g := by
    rw [← pow_mul, show 2*(j+1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have commute : Commute g x := power ▸ commuteTwo.pow_left (j+1)
  have xx : x⁻¹ = x := toInverse.symm.trans (by
    change g*x*g⁻¹ = x
    rw [commute.eq, mul_inv_cancel_right])
  have square : x ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (· * x) xx.symm).trans (inv_mul_cancel x)
  have dvdTwo := orderOf_dvd_of_pow_eq_one square
  have oddOrder := odd.of_dvd_nat (orderOf_dvd_natCard x)
  obtain ⟨u, hu⟩ := oddOrder
  have limited := Nat.le_of_dvd (by decide : 0 < 2) dvdTwo
  exact orderOf_eq_one_iff.mp (by omega)

private def exerciseConjInvClass : ConjClasses G → ConjClasses G :=
  Quotient.map (fun x : G => x⁻¹) (fun x y rel => by
    obtain ⟨g, hg⟩ := isConj_iff.mp (show IsConj x y from rel)
    exact isConj_iff.mpr ⟨g, by rw [← hg, ← conj_inv]⟩)

private theorem exerciseConjInvClassInvolutive : Function.Involutive (exerciseConjInvClass (G := G)) :=
  ConjClasses.forall_isConj.mpr fun x =>
    congrArg ConjClasses.mk (inv_inv x)

-- x.grp.cosets.conjugation.18(b), inverse classes pair off except for the identity class.
theorem exerciseOddConjugacyClassCount [Finite G] (odd : Odd (Nat.card G)) :
    Odd (Nat.card (ConjClasses G)) := by
  classical
  let : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  let f := exerciseConjInvClass (G := G)
  have fixes : ∀ c : ConjClasses G, f c = c → c = 1 := by
    intro c h
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk x⁻¹ = ConjClasses.mk x at h
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
    have one := exerciseOddInverseConjugateIsOne odd g x hg
    rw [one]
    rfl
  have fixedOne : f 1 = 1 := by
    change ConjClasses.mk ((1 : G)⁻¹) = ConjClasses.mk 1
    rw [inv_one]
  let e : f.fixedPoints ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨1, fixedOne⟩
      left_inv := fun c => Subtype.ext (fixes c.val c.property).symm
      right_inv := fun _ => rfl }
  have card : Fintype.card f.fixedPoints = 1 := Fintype.card_congr e
  have square : f^[2] = id := funext exerciseConjInvClassInvolutive
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have same := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (by rwa [pow_one])
  rw [card] at same
  change Fintype.card (ConjClasses G) % 2 = 1 % 2 at same
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact same

private abbrev ExerciseConjAffine7 := Equiv.Perm (ZMod 7)

private def exerciseConjTranslate7 : ExerciseConjAffine7 := Equiv.addRight 1
private def exerciseConjDouble7 : ExerciseConjAffine7 where
  toFun q := 2*q
  invFun q := 4*q
  left_inv q := by
    change 4*(2*q) = q
    rw [← mul_assoc, show (4*2 : ZMod 7) = 1 by decide, one_mul]
  right_inv q := by
    change 2*(4*q) = q
    rw [← mul_assoc, show (2*4 : ZMod 7) = 1 by decide, one_mul]

-- x.grp.cosets.conjugation.16(c), compute with the exact maps q ↦ 2q and q ↦ q+1.
theorem exerciseConjAffineSeven :
    (∀ q : ZMod 7, exerciseConjDouble7⁻¹ q = 4*q) ∧
    exerciseConjDouble7 * exerciseConjTranslate7 * exerciseConjDouble7⁻¹ = exerciseConjTranslate7 ^ 2 ∧
    orderOf exerciseConjDouble7 = 3 ∧ orderOf exerciseConjTranslate7 = 7 ∧
    (7 : ℤ) ∣ 2^3-1 := by
  have inv : ∀ q : ZMod 7, exerciseConjDouble7⁻¹ q = 4*q := by decide
  refine ⟨inv, ?_, ?_, ?_, by decide⟩
  · ext q
    change 2 * (4*q + 1) = (q+1)+1
    calc
      _ = 8*q+2 := by ring
      _ = _ := by rw [show (8 : ZMod 7) = 1 by decide, one_mul]; ring
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply orderOf_eq_prime
    · ext q
      have h : ∀ t : ZMod 7, (exerciseConjDouble7 ^ 3) t = t := by decide
      exact h q
    · intro eq
      exact (by decide : exerciseConjDouble7 1 ≠ (1 : ZMod 7)) (congrArg (fun e : ExerciseConjAffine7 => e 1) eq)
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply orderOf_eq_prime
    · ext q
      have h : ∀ t : ZMod 7, (exerciseConjTranslate7 ^ 7) t = t := by decide
      exact h q
    · intro eq
      exact (by decide : exerciseConjTranslate7 0 ≠ (0 : ZMod 7)) (congrArg (fun e : ExerciseConjAffine7 => e 0) eq)

private abbrev ExerciseConjCoordinate7 := ZMod 7 × ZMod 7

private def exerciseConjAffine21Class (p : ExerciseConjCoordinate7) : Finset ExerciseConjCoordinate7 :=
  (Finset.univ : Finset (Fin 3 × ZMod 7)).image fun (i,b) =>
    (p.1, (2 : ZMod 7)^i.val * p.2 + (1-p.1)*b)

-- x.grp.cosets.conjugation.18(c), coordinate conjugation yields precisely the five listed sets.
theorem exerciseConjAffine21Classes :
    let G21 := (Finset.univ : Finset (Fin 3 × ZMod 7)).image
      (fun (i,b) => ((2 : ZMod 7)^i.val,b))
    let two := (Finset.univ : Finset (ZMod 7)).image fun b => ((2 : ZMod 7),b)
    let four := (Finset.univ : Finset (ZMod 7)).image fun b => ((4 : ZMod 7),b)
    G21.card = 21 ∧ G21.image exerciseConjAffine21Class =
      {{(1,0)}, {(1,1),(1,2),(1,4)}, {(1,3),(1,5),(1,6)}, two, four} ∧
      (G21.image exerciseConjAffine21Class).card = 5 ∧ two.card = 7 ∧ four.card = 7 := by
  decide +kernel

end

section

private abbrev ExerciseConjMatQ := Matrix (Fin 2) (Fin 2) ℚ

-- Exercise 17(c), the identity class is a singleton, and the shear is not the identity.
theorem exerciseConjGL2IdentityObstruction (P R : ExerciseConjMatQ)
    (pr : P*R = 1) (rp : R*P = 1) :
    let U : ExerciseConjMatQ := !![1, 1; 0, 1]
    P * 1 * R = 1 ∧ P * U * R ≠ 1 := by
  dsimp only
  refine ⟨by simpa using pr, ?_⟩
  intro similar
  have inv : R * (P * (!![1, 1; 0, 1] : ExerciseConjMatQ) * R) * P = (1 : ExerciseConjMatQ) := by
    rw [similar, mul_one, rp]
  have reduce : R * (P * (!![1, 1; 0, 1] : ExerciseConjMatQ) * R) * P = !![1, 1; 0, 1] := by
    calc
      _ = ((R * P) * (!![1, 1; 0, 1] : ExerciseConjMatQ)) * (R * P) := by simp only [mul_assoc]
      _ = _ := by rw [rp, one_mul, mul_one]
  have e : (1 : ℚ) = 0 := congrArg (fun M : ExerciseConjMatQ => M 0 1) (reduce.symm.trans inv)
  norm_num at e

-- Exercise 17(d), determinant multiplication rules out the stated similarity.
theorem exerciseConjGL2DeterminantObstruction (P R : ExerciseConjMatQ) (pr : P*R = 1) :
    P * (!![2, 0; 0, 1] : ExerciseConjMatQ) * R ≠ (!![1, 0; 0, 3] : ExerciseConjMatQ) := by
  have detpr : P.det * R.det = 1 := by
    rw [← Matrix.det_mul, pr, Matrix.det_one]
  intro eq
  have dets := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, detpr, one_mul] at dets
  norm_num [Matrix.det_fin_two] at dets

private abbrev ExerciseConjMat2 := Matrix (Fin 2) (Fin 2) (ZMod 2)
private def exerciseConjMat2S : ExerciseConjMat2 := !![0,1;1,0]
private def exerciseConjMat2U : ExerciseConjMat2 := !![1,1;0,1]
private def exerciseConjMat2L : ExerciseConjMat2 := !![1,0;1,1]
private def exerciseConjMat2A : ExerciseConjMat2 := !![0,1;1,1]
private def exerciseConjMat2B : ExerciseConjMat2 := !![1,1;1,0]
private def exerciseConjMat2Catalog : Finset ExerciseConjMat2 :=
  {1, exerciseConjMat2S, exerciseConjMat2U, exerciseConjMat2L, exerciseConjMat2A, exerciseConjMat2B}

-- Exercise 17(e), the six listed invertible matrices and the powers that identify the order types.
theorem exerciseConjGL2TwoCatalog :
    ((Finset.univ : Finset ExerciseConjMat2).filter (fun M => M.det ≠ 0)) = exerciseConjMat2Catalog ∧
    exerciseConjMat2Catalog.card = 6 ∧
    ∀ M ∈ exerciseConjMat2Catalog, M = 1 ∨ M ≠ 1 ∧
      ((M = exerciseConjMat2S ∨ M = exerciseConjMat2U ∨ M = exerciseConjMat2L) ∧ M ^ 2 = 1 ∨
      (M = exerciseConjMat2A ∨ M = exerciseConjMat2B) ∧ M ^ 3 = 1) := by
  decide +kernel

-- Exercise 17(e), the precise three conjugating matrices from the written solution.
theorem exerciseConjGL2TwoNamedConjugations :
    exerciseConjMat2S ^ 2 = 1 ∧ exerciseConjMat2U ^ 2 = 1 ∧
    exerciseConjMat2S * exerciseConjMat2U * exerciseConjMat2S = exerciseConjMat2L ∧
    exerciseConjMat2U * exerciseConjMat2S * exerciseConjMat2U = exerciseConjMat2L ∧
    exerciseConjMat2S * exerciseConjMat2A * exerciseConjMat2S = exerciseConjMat2B := by
  decide +kernel

private def exerciseConjMat2Class (M : ExerciseConjMat2) : Finset ExerciseConjMat2 :=
  exerciseConjMat2Catalog.filter (fun N =>
    ∃ P ∈ exerciseConjMat2Catalog, P*M = N*P)

private theorem exerciseConjMat2ClassTest (M N : (ExerciseConjMat2)ˣ) :
    N.val ∈ exerciseConjMat2Class M.val ↔ IsConj M N := by
  have catalog : ∀ P : ExerciseConjMat2, P ∈ exerciseConjMat2Catalog ↔ P.det ≠ 0 := by
    intro P
    rw [← exerciseConjGL2TwoCatalog.1]
    simp
  constructor
  · intro hn
    obtain ⟨P, hp, sem⟩ := (Finset.mem_filter.mp hn).2
    let Q := Matrix.GeneralLinearGroup.mkOfDetNeZero P ((catalog P).mp hp)
    apply isConj_iff.mpr
    refine ⟨Q, mul_inv_eq_iff_eq_mul.mpr ?_⟩
    exact Units.ext sem
  · intro h
    obtain ⟨Q, hQ⟩ := isConj_iff.mp h
    have e : Q * M = N * Q := mul_inv_eq_iff_eq_mul.mp hQ
    apply Finset.mem_filter.mpr
    exact ⟨(catalog N.val).mpr (Matrix.GeneralLinearGroup.det_ne_zero N), Q.val,
      (catalog Q.val).mpr (Matrix.GeneralLinearGroup.det_ne_zero Q), congrArg Units.val e⟩

-- Exercise 17(e), these exact three finite sets exhaust conjugacy and have sizes 1, 3 and 2.
theorem exerciseConjGL2TwoClassSizes :
    exerciseConjMat2Catalog.image exerciseConjMat2Class =
      {{1}, {exerciseConjMat2S, exerciseConjMat2U, exerciseConjMat2L},
        {exerciseConjMat2A, exerciseConjMat2B}} ∧
    (exerciseConjMat2Class 1).card = 1 ∧
    (exerciseConjMat2Class exerciseConjMat2U).card = 3 ∧
    (exerciseConjMat2Class exerciseConjMat2A).card = 2 := by
  decide +kernel

end

section

-- Exercise 12(b), the other two order-four subgroups in D₄ consist of involutions and 1.
theorem exerciseConjD4OtherOrderFourSubgroups :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    let R : Finset (DihedralGroup 4) := {1,r,r^2,r^3}
    let P : Finset (DihedralGroup 4) := {1,r^2,s,r^2*s}
    let Q : Finset (DihedralGroup 4) := {1,r^2,r*s,r^3*s}
    (((Finset.univ : Finset (DihedralGroup 4)).powersetCard 4).filter
      (fun S => 1 ∈ S ∧ S*S = S ∧ S⁻¹ = S)) = {R,P,Q} ∧
    (∀ x ∈ P, x^2 = 1) ∧ (∀ x ∈ Q, x^2 = 1) := by
  decide +kernel

-- Exercise 18(c), compute conjugation directly by composing the affine maps.
theorem exerciseConjAffineCoordinates (a b r s q : ZMod 7) (ha : a ≠ 0) :
    a * (r * (a⁻¹ * (q-b)) + s) + b = r*q + (a*s + (1-r)*b) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  calc
    _ = (a*a⁻¹) * (r*(q-b)) + a*s + b := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]; ring

-- Exercise 18(c), inverse classes are the two translation triples and the two slope families.
theorem exerciseConjAffineCoordinateInversePairs :
    let inv : ZMod 7 × ZMod 7 → ZMod 7 × ZMod 7 := fun (a,b) => (a⁻¹, -(a⁻¹*b))
    let first : Finset (ZMod 7 × ZMod 7) := {(1,1),(1,2),(1,4)}
    let second : Finset (ZMod 7 × ZMod 7) := {(1,3),(1,5),(1,6)}
    let two := (Finset.univ : Finset (ZMod 7)).image fun b => ((2 : ZMod 7),b)
    let four := (Finset.univ : Finset (ZMod 7)).image fun b => ((4 : ZMod 7),b)
    first.image inv = second ∧ second.image inv = first ∧ two.image inv = four ∧ four.image inv = two := by
  decide +kernel

end

end Arche.Lessons.Cosets.Conjugation
