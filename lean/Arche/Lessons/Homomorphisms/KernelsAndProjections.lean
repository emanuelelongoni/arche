import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups

namespace Arche.Lessons.Homomorphisms.KernelsAndProjections

open scoped Pointwise
open MulOpposite

section Kernels

variable {G H : Type*} [Group G] [Group H]

-- canonical-projection.proof-read-off-the-quotient
def canonicalProjection (N : Subgroup G) [N.Normal] : G →* G ⧸ N where
  toFun x := QuotientGroup.mk x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem canonicalProjection_surjective (N : Subgroup G) [N.Normal] :
    Function.Surjective (canonicalProjection N) :=
  fun x => Quotient.inductionOn x (fun a => ⟨a,rfl⟩)

theorem canonicalProjection_kernel (N : Subgroup G) [N.Normal] :
    (canonicalProjection N).ker = N := by
  ext a
  change (a : G ⧸ N) = (1 : G ⧸ N) ↔ a ∈ N
  rw [eq_comm]
  change ((1 : G) : G ⧸ N) = a ↔ a ∈ N
  rw [QuotientGroup.eq, inv_one, one_mul]

theorem canonicalProjection_fibre (N : Subgroup G) [N.Normal] (a : G) :
    (canonicalProjection N) ⁻¹' {canonicalProjection N a} = a • (N : Set G) := by
  ext x
  change (x : G ⧸ N) = a ↔ x ∈ a • (N : Set G)
  rw [eq_comm, QuotientGroup.eq, mem_leftCoset_iff, SetLike.mem_coe]

-- kernel-normal.proof-conjugate-lands-in-kernel
theorem kernelNormalByConjugation (f : G →* H) : f.ker.Normal := by
  constructor
  intro k hk g
  change f k = 1 at hk
  change f (g*k*g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel]

theorem kernelFibreByLeftCancellation (f : G →* H) (a x : G) :
    f x = f a ↔ x ∈ a • (f.ker : Set G) := by
  rw [mem_leftCoset_iff]
  change f x = f a ↔ f (a⁻¹*x) = 1
  rw [map_mul, map_inv]
  constructor
  · intro eq
    rw [eq, inv_mul_cancel]
  · intro eq
    calc
      f x = f a * ((f a)⁻¹ * f x) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = f a := by rw [eq, mul_one]

theorem kernelFibreUsingNormality (f : G →* H) (a : G) :
    f ⁻¹' {f a} = (op a) • (f.ker : Set G) := by
  have cosets := (Arche.Lessons.Cosets.NormalSubgroups.normalityByCycleOfImplications f.ker).2.1.mp
    (kernelNormalByConjugation f) a
  rw [← cosets]
  exact Set.ext (fun x => kernelFibreByLeftCancellation f a x)

-- kernel-normal.proof-left-and-right-fibres
theorem kernelFibreByRightCancellation (f : G →* H) (a x : G) :
    f x = f a ↔ x ∈ op a • (f.ker : Set G) := by
  rw [mem_rightCoset_iff]
  change f x = f a ↔ f (x*a⁻¹) = 1
  rw [map_mul, map_inv]
  constructor
  · intro eq
    rw [eq, mul_inv_cancel]
  · intro eq
    calc
      f x = (f x * (f a)⁻¹) * f a := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = f a := by rw [eq, one_mul]

theorem kernelNormalByFibres (f : G →* H) : f.ker.Normal := by
  apply (Arche.Lessons.Cosets.NormalSubgroups.normalityByCycleOfImplications f.ker).2.1.mpr
  intro a
  have left : f ⁻¹' {f a} = a • (f.ker : Set G) :=
    Set.ext (fun x => kernelFibreByLeftCancellation f a x)
  have right : f ⁻¹' {f a} = op a • (f.ker : Set G) :=
    Set.ext (fun x => kernelFibreByRightCancellation f a x)
  exact left.symm.trans right

theorem nonemptyFibresAreCosets (f : G →* H) (y : H) (h : (f ⁻¹' {y}).Nonempty) :
    ∃ a : G, f ⁻¹' {y} = a • (f.ker : Set G) ∧ f ⁻¹' {y} = op a • (f.ker : Set G) := by
  obtain ⟨a,ha⟩ := h
  change f a = y at ha
  exact ⟨a, by rw [← ha]; exact Set.ext (fun x => kernelFibreByLeftCancellation f a x),
    by rw [← ha]; exact Set.ext (fun x => kernelFibreByRightCancellation f a x)⟩

theorem fibresOutsideImageEmpty (f : G →* H) {y : H} (hy : y ∉ f.range) :
    f ⁻¹' {y} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact hy ⟨a,ha⟩

theorem cosetMapToAnyGroupStructureForcesNormal (N : Subgroup G) [Group (G ⧸ N)]
    (f : G →* G ⧸ N) (asCoset : ∀ a : G, f a = (a : G ⧸ N)) : N.Normal := by
  have h : f.ker = N := by
    ext x
    change f x = 1 ↔ x ∈ N
    rw [← map_one f, asCoset, asCoset, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  rw [← h]
  exact kernelNormalByConjugation f

end Kernels

section Sets

variable {S T I : Type*} (f : S → T)

-- image-preimage-set-rules.proof-chase-elements
theorem preimageUnionByElements (Y : I → Set T) :
    f ⁻¹' (⋃ i, Y i) = ⋃ i, f ⁻¹' Y i := by
  ext x
  change f x ∈ (⋃ i, Y i) ↔ x ∈ ⋃ i, f ⁻¹' Y i
  simp only [Set.mem_iUnion, Set.mem_preimage]

theorem preimageIntersectionByElements (Y : I → Set T) :
    f ⁻¹' (⋂ i, Y i) = ⋂ i, f ⁻¹' Y i := by
  ext x
  change f x ∈ (⋂ i, Y i) ↔ x ∈ ⋂ i, f ⁻¹' Y i
  simp only [Set.mem_iInter, Set.mem_preimage]

theorem preimageComplementByElements (Y : Set T) :
    f ⁻¹' Yᶜ = (f ⁻¹' Y)ᶜ := by
  ext x
  exact Iff.rfl

theorem imageUnionByElements (X : I → Set S) :
    f '' (⋃ i, X i) = ⋃ i, f '' X i := by
  ext y
  simp only [Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hi⟩, e⟩
    exact ⟨i, x, hi, e⟩
  · rintro ⟨i,x,hi,e⟩
    exact ⟨x, ⟨i,hi⟩, e⟩

theorem imageIntersectionByElements (X : I → Set S) :
    f '' (⋂ i, X i) ⊆ ⋂ i, f '' X i := by
  rintro _ ⟨x,hx,rfl⟩
  exact Set.mem_iInter.mpr (fun i => ⟨x, Set.mem_iInter.mp hx i, rfl⟩)

theorem subsetPreimageImageByElements (A : Set S) : A ⊆ f ⁻¹' (f '' A) :=
  fun x hx => ⟨x,hx,rfl⟩

theorem imagePreimageByElements (Y : Set T) :
    f '' (f ⁻¹' Y) = Y ∩ Set.range f := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,x,rfl⟩
  · rintro ⟨hy,x,rfl⟩
    exact ⟨x,hy,rfl⟩

theorem imageIntersectionWhenSaturated (A B : Set S) (h : f ⁻¹' (f '' A) = A) :
    f '' (A ∩ B) = (f '' A) ∩ (f '' B) := by
  ext y
  constructor
  · rintro ⟨x,⟨hxA,hxB⟩,rfl⟩
    exact ⟨⟨x,hxA,rfl⟩,⟨x,hxB,rfl⟩⟩
  · rintro ⟨hA,b,hB,rfl⟩
    have hb : b ∈ f ⁻¹' (f '' A) := hA
    rw [h] at hb
    exact ⟨b,⟨hb,hB⟩,rfl⟩

theorem injectiveAllSubsetsSaturated (hf : Function.Injective f) (A : Set S) :
    f ⁻¹' (f '' A) = A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,eq⟩
    exact hf eq ▸ ha
  · exact subsetPreimageImageByElements f A

theorem imagesAndPreimagesPreserveInclusion :
    Monotone (Set.image f) ∧ Monotone (Set.preimage f) := by
  constructor
  · intro A B h
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,h ha,rfl⟩
  · exact fun _ _ h _ hx => h hx

end Sets

section Subgroups

variable {G H : Type*} [Group G] [Group H]

-- preimage-of-subgroup.proof-subgroup-test-and-conjugate
def subgroupPreimageByTest (f : G →* H) (L : Subgroup H) : Subgroup G where
  carrier := f ⁻¹' (L : Set H)
  one_mem' := by change f 1 ∈ L; rw [map_one]; exact L.one_mem
  mul_mem' {a b} ha hb := by change f (a*b) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
  inv_mem' {a} ha := by change f a⁻¹ ∈ L; rw [map_inv]; exact L.inv_mem ha

theorem subgroupPreimageContainsKernel (f : G →* H) (L : Subgroup H) :
    f.ker ≤ subgroupPreimageByTest f L := by
  intro a ha
  change f a = 1 at ha
  change f a ∈ L
  rw [ha]
  exact L.one_mem

theorem subgroupPreimageContainsCoset (f : G →* H) (L : Subgroup H) {a : G}
    (ha : a ∈ subgroupPreimageByTest f L) :
    a • (f.ker : Set G) ⊆ subgroupPreimageByTest f L := by
  rintro _ ⟨k,hk,rfl⟩
  change f (a*k) ∈ L
  change f k = 1 at hk
  rw [map_mul, hk, mul_one]
  exact ha

theorem preimageNormalByConjugation (f : G →* H) (L : Subgroup H) (hL : L.Normal) :
    (subgroupPreimageByTest f L).Normal := by
  constructor
  intro a ha g
  change f (g*a*g⁻¹) ∈ L
  rw [map_mul, map_mul, map_inv]
  exact hL.conj_mem (f a) ha (f g)

-- preimage-of-subgroup.proof-kernel-of-composite
theorem preimageNormalByCompositeKernel (f : G →* H) (L : Subgroup H) [L.Normal] :
    (subgroupPreimageByTest f L).Normal := by
  let composite := (canonicalProjection L).comp f
  have h : composite.ker = subgroupPreimageByTest f L := by
    ext x
    change (canonicalProjection L) (f x) = 1 ↔ f x ∈ L
    change f x ∈ (canonicalProjection L).ker ↔ f x ∈ L
    rw [canonicalProjection_kernel]
  rw [← h]
  exact kernelNormalByConjugation composite

-- image-of-normal-subgroup.proof-push-conjugates-forward
def subgroupImageByTest (f : G →* H) (A : Subgroup G) : Subgroup H where
  carrier := f '' (A : Set G)
  one_mem' := ⟨1,A.one_mem,map_one f⟩
  mul_mem' := by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; exact ⟨a*b,A.mul_mem ha hb,map_mul f a b⟩
  inv_mem' := by rintro _ ⟨a,ha,rfl⟩; exact ⟨a⁻¹,A.inv_mem ha,map_inv f a⟩

theorem normalImageInRange (f : G →* H) (N : Subgroup G) (hN : N.Normal) :
    ((subgroupImageByTest f N).comap f.range.subtype).Normal := by
  constructor
  rintro y hy ⟨_,g,rfl⟩
  obtain ⟨n,hn,eq⟩ := hy
  exact ⟨g*n*g⁻¹, hN.conj_mem n hn g, by
    change f (g*n*g⁻¹) = f g * (y : H) * (f g)⁻¹
    rw [map_mul, map_mul, map_inv, eq]
    rfl⟩

theorem normalImageUnderSurjection (f : G →* H) (N : Subgroup G) (hN : N.Normal)
    (surj : Function.Surjective f) : (subgroupImageByTest f N).Normal := by
  constructor
  intro x hx y
  obtain ⟨g,rfl⟩ := surj y
  obtain ⟨n,hn,rfl⟩ := hx
  exact ⟨g*n*g⁻¹,hN.conj_mem n hn g, by rw [map_mul, map_mul, map_inv]⟩

-- image-preimage-formulas.proof-same-value-same-coset
theorem preimageImageRightKernel (f : G →* H) (X : Set G) :
    f ⁻¹' (f '' X) = X * (f.ker : Set G) := by
  ext y
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨k,hk,h⟩ := (kernelFibreByLeftCancellation f x y).mp e.symm
    exact ⟨x,hx,k,hk,h⟩
  · rintro ⟨x,hx,k,hk,rfl⟩
    exact ⟨x,hx, ((kernelFibreByLeftCancellation f x _).mpr ⟨k,hk,rfl⟩).symm⟩

theorem preimageImageLeftKernel (f : G →* H) (X : Set G) :
    f ⁻¹' (f '' X) = (f.ker : Set G) * X := by
  ext y
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨k,hk,h⟩ := (kernelFibreByRightCancellation f x y).mp e.symm
    exact ⟨k,hk,x,hx,h⟩
  · rintro ⟨k,hk,x,hx,rfl⟩
    exact ⟨x,hx, ((kernelFibreByRightCancellation f x _).mpr ⟨k,hk,rfl⟩).symm⟩

theorem subgroupPreimageContainmentCycle (f : G →* H) (A : Subgroup G) :
    ((∃ Y : Set H, (A : Set G) = f ⁻¹' Y) → f.ker ≤ A) ∧
    (f.ker ≤ A → (A : Set G) = f ⁻¹' (f '' (A : Set G))) ∧
    ((A : Set G) = f ⁻¹' (f '' (A : Set G)) → ∃ Y : Set H, (A : Set G) = f ⁻¹' Y) := by
  refine ⟨?_,?_,fun h => ⟨_,h⟩⟩
  · rintro ⟨Y,hY⟩ k hk
    have oneMem : (1 : G) ∈ A := A.one_mem
    change (1 : G) ∈ (A : Set G) at oneMem
    change k ∈ (A : Set G)
    rw [hY] at oneMem ⊢
    change f k ∈ Y
    change f k = 1 at hk
    change f 1 ∈ Y at oneMem
    rw [hk]
    simpa only [map_one] using oneMem
  · intro h
    rw [preimageImageRightKernel]
    apply Set.Subset.antisymm
    · exact fun a ha => ⟨a,ha,1,f.ker.one_mem,mul_one _⟩
    · rintro _ ⟨a,ha,k,hk,rfl⟩
      exact A.mul_mem ha (h hk)

theorem subgroupTimesKernelIsSmallest (f : G →* H) (A : Subgroup G) :
    ∃ D : Subgroup G, (D : Set G) = (A : Set G) * (f.ker : Set G) ∧
      A ≤ D ∧ f.ker ≤ D ∧ ∀ E : Subgroup G, A ≤ E → f.ker ≤ E → D ≤ E := by
  let D := subgroupPreimageByTest f (subgroupImageByTest f A)
  have he : (D : Set G) = (A : Set G) * (f.ker : Set G) := preimageImageRightKernel f A
  refine ⟨D,he,?_,?_,?_⟩
  · intro a ha
    change a ∈ (D : Set G)
    rw [he]
    exact ⟨a,ha,1,f.ker.one_mem,mul_one _⟩
  · intro k hk
    change k ∈ (D : Set G)
    rw [he]
    exact ⟨1,A.one_mem,k,hk,one_mul _⟩
  · intro E hA hK x hx
    change x ∈ (D : Set G) at hx
    rw [he] at hx
    obtain ⟨a,ha,k,hk,rfl⟩ := hx
    exact E.mul_mem (hA ha) (hK hk)

end Subgroups

section

open scoped Pointwise
section IntegerExamples

private def kpIntReduction (n : ℕ) : ℤ →+ ZMod n := Int.castAddHom (ZMod n)

private theorem kpReductionOnCanonicalCosets (n : ℕ) :
    (Int.quotientZMultiplesNatEquivZMod n).toAddMonoidHom.comp
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ))) = kpIntReduction n := by
  rfl

private theorem kpIntReductionKer (n : ℕ) : (kpIntReduction n).ker = AddSubgroup.zmultiples (n : ℤ) :=
  ZMod.ker_intCastAddHom n

private theorem kpIntReductionOnto (n : ℕ) : Function.Surjective (kpIntReduction n) :=
  ZMod.intCast_surjective

private theorem kpIntegerPreimageOfDivisor {n : ℕ} {d : ℤ} (h : d ∣ (n : ℤ)) :
    (AddSubgroup.zmultiples (d : ZMod n)).comap (kpIntReduction n) = AddSubgroup.zmultiples d := by
  change (AddSubgroup.zmultiples (kpIntReduction n d)).comap (kpIntReduction n) = _
  rw [← AddMonoidHom.map_zmultiples, AddSubgroup.comap_map_eq_self]
  rw [kpIntReductionKer, Int.zmultiples_le_zmultiples_iff]
  exact h

private theorem kpIntegerFibre (n : ℕ) (a x : ℤ) :
    kpIntReduction n x = kpIntReduction n a ↔ x ∈ (a +ᵥ (AddSubgroup.zmultiples (n : ℤ) : Set ℤ)) := by
  change (x : ZMod n) = (a : ZMod n) ↔ _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  change ((n : ℤ) ∣ a - x) ↔ ∃ z ∈ AddSubgroup.zmultiples (n : ℤ), a + z = x
  constructor
  · intro h
    exact ⟨x - a, Int.mem_zmultiples_iff.mpr (by simpa only [neg_sub] using dvd_neg.mpr h), by omega⟩
  · rintro ⟨z, hz, rfl⟩
    rw [show a - (a + z) = -z by omega, dvd_neg]
    exact Int.mem_zmultiples_iff.mp hz

theorem kernelsProjectionsIntegersModuloSix :
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (6 : ℤ))).ker = AddSubgroup.zmultiples 6 ∧
    (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} ∧
    (AddSubgroup.zmultiples (2 : ZMod 6)).comap (kpIntReduction 6) = AddSubgroup.zmultiples 2 ∧
    (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) =
      ((0 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ)) ∪
      ((2 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ)) ∪
      ((4 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ)) := by
  have table : (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) = {0, 2, 4} := by
    ext x
    change x ∈ AddSubgroup.zmultiples (2 : ZMod 6) ↔ x ∈ ({0, 2, 4} : Set (ZMod 6))
    have powers : x ∈ AddSubgroup.zmultiples (2 : ZMod 6) ↔ ∃ r : ZMod 6, r * 2 = x := by
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(k : ZMod 6), by simp [zsmul_eq_mul]⟩
      · rintro ⟨r, hr⟩
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
        exact ⟨k, by simpa [zsmul_eq_mul] using hr⟩
    rw [powers]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : ZMod 6, (∃ r : ZMod 6, r * 2 = x) ↔ x = 0 ∨ x = 2 ∨ x = 4) x
  have pre := kpIntegerPreimageOfDivisor (n := 6) (d := 2) (by decide)
  refine ⟨QuotientAddGroup.ker_mk' _, table, pre, ?_⟩
  ext x
  rw [← pre]
  change (kpIntReduction 6 x) ∈ (AddSubgroup.zmultiples (2 : ZMod 6) : Set (ZMod 6)) ↔ _
  rw [table]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have zero : x ∈ (0 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) ↔ kpIntReduction 6 x = 0 :=
    (kpIntegerFibre 6 0 x).symm
  have two : x ∈ (2 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) ↔ kpIntReduction 6 x = 2 :=
    (kpIntegerFibre 6 2 x).symm
  have four : x ∈ (4 : ℤ) +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) ↔ kpIntReduction 6 x = 4 :=
    (kpIntegerFibre 6 4 x).symm
  rw [zero, two, four]
  tauto

theorem kernelsProjectionsReductionModuloTwelveFormula (m : ℤ) :
    ((kpIntReduction 12).ker = AddSubgroup.zmultiples 12) ∧
    (AddSubgroup.zmultiples m).map (kpIntReduction 12) = AddSubgroup.zmultiples (m : ZMod 12) ∧
    AddSubgroup.zmultiples (m : ZMod 12) = AddSubgroup.zmultiples (↑(m.gcd 12) : ZMod 12) ∧
    ((AddSubgroup.zmultiples m).map (kpIntReduction 12)).comap (kpIntReduction 12) =
      AddSubgroup.zmultiples m ⊔ AddSubgroup.zmultiples 12 ∧
    AddSubgroup.zmultiples m ⊔ AddSubgroup.zmultiples 12 = AddSubgroup.zmultiples (↑(m.gcd 12) : ℤ) := by
  have mapGen (k : ℤ) : (AddSubgroup.zmultiples k).map (kpIntReduction 12) =
      AddSubgroup.zmultiples (k : ZMod 12) := AddMonoidHom.map_zmultiples _ _
  have sup := Int.zmultiples_sup m 12
  have pre : ((AddSubgroup.zmultiples m).map (kpIntReduction 12)).comap (kpIntReduction 12) =
      AddSubgroup.zmultiples m ⊔ AddSubgroup.zmultiples 12 := by
    rw [AddSubgroup.comap_map_eq, kpIntReductionKer]
    rfl
  have pull := congrArg (AddSubgroup.map (kpIntReduction 12)) (pre.trans sup)
  rw [AddSubgroup.map_comap_eq_self_of_surjective (kpIntReductionOnto 12), mapGen, mapGen] at pull
  change AddSubgroup.zmultiples (m : ZMod 12) = AddSubgroup.zmultiples (↑(m.gcd 12) : ZMod 12) at pull
  exact ⟨kpIntReductionKer 12, mapGen m, pull, pre, sup⟩

theorem kernelsProjectionsReductionTwelveDivisorList :
    (∀ L : AddSubgroup (ZMod 12), ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      L = AddSubgroup.zmultiples (d : ZMod 12) ∧
      L.comap (kpIntReduction 12) = AddSubgroup.zmultiples (d : ℤ)) ∧
    (∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      (AddSubgroup.zmultiples (d : ZMod 12)).comap (kpIntReduction 12) = AddSubgroup.zmultiples (d : ℤ)) := by
  have divisors : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  have kernel := kpIntReductionKer 12
  constructor
  · intro L
    let P := L.comap (kpIntReduction 12)
    obtain ⟨i, hi⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top (g := (1 : ℤ))
      Int.zmultiples_one P
    have H : P = AddSubgroup.zmultiples (i.natAbs : ℤ) := by
      rw [Int.zmultiples_natAbs]
      have hi' : i • (1 : ℤ) = i := by simp
      rw [hi'] at hi
      exact hi.symm
    have containsKer : (kpIntReduction 12).ker ≤ P := by
      intro x hx
      change kpIntReduction 12 x = 0 at hx
      change kpIntReduction 12 x ∈ L
      rw [hx]
      exact L.zero_mem
    rw [kernel, H, Int.zmultiples_le_zmultiples_iff, Int.natCast_dvd_natCast] at containsKer
    refine ⟨i.natAbs, ?_, ?_, H⟩
    · rw [← divisors, Nat.mem_divisors]
      exact ⟨containsKer, by decide⟩
    · have eq := congrArg (AddSubgroup.map (kpIntReduction 12)) H
      rw [show P = L.comap (kpIntReduction 12) from rfl,
        AddSubgroup.map_comap_eq_self_of_surjective (kpIntReductionOnto 12), AddMonoidHom.map_zmultiples] at eq
      exact eq
  · intro d hd
    rw [← divisors, Nat.mem_divisors] at hd
    have div : (d : ℤ) ∣ (12 : ℤ) := by exact_mod_cast hd.1
    exact kpIntegerPreimageOfDivisor (n := 12) div

theorem kernelsProjectionsNineModuloTwelve :
    ((AddSubgroup.zmultiples (9 : ℤ)).map (kpIntReduction 12) : Set (ZMod 12)) = {0, 3, 6, 9} ∧
    ((AddSubgroup.zmultiples (9 : ℤ)).map (kpIntReduction 12)).comap (kpIntReduction 12) =
      AddSubgroup.zmultiples 3 := by
  obtain ⟨_, gen, gcdGen, pre, sum⟩ := kernelsProjectionsReductionModuloTwelveFormula 9
  refine ⟨?_, pre.trans sum⟩
  have rewrite : (AddSubgroup.zmultiples (9 : ℤ)).map (kpIntReduction 12) =
      AddSubgroup.zmultiples (3 : ZMod 12) := gen.trans gcdGen
  rw [rewrite]
  ext x
  change x ∈ AddSubgroup.zmultiples (3 : ZMod 12) ↔ x ∈ ({0, 3, 6, 9} : Set (ZMod 12))
  have powers : x ∈ AddSubgroup.zmultiples (3 : ZMod 12) ↔ ∃ r : ZMod 12, r * 3 = x := by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod 12), by simp [zsmul_eq_mul]⟩
    · rintro ⟨r, hr⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
      exact ⟨k, by simpa [zsmul_eq_mul] using hr⟩
  rw [powers]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact (by decide : ∀ x : ZMod 12, (∃ r : ZMod 12, r * 3 = x) ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9) x

theorem kernelsProjectionsFalseCosetUnion :
    let N := AddSubgroup.zmultiples (4 : ℤ)
    let U : Set ℤ := (N : Set ℤ) ∪ ((1 : ℤ) +ᵥ (N : Set ℤ))
    0 ∈ U ∧ 1 ∈ U ∧ (1 : ℤ) + 1 ∉ U ∧
    U = (kpIntReduction 4) ⁻¹' ({0, 1} : Set (ZMod 4)) ∧
    (1 : ZMod 4) + 1 ∉ ({0, 1} : Set (ZMod 4)) := by
  have fibres : ((AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ∪
      ((1 : ℤ) +ᵥ (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ))) =
      (kpIntReduction 4) ⁻¹' ({0, 1} : Set (ZMod 4)) := by
    ext x
    change (x ∈ AddSubgroup.zmultiples (4 : ℤ) ∨
      x ∈ (1 : ℤ) +ᵥ (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ)) ↔ _
    have one : x ∈ (1 : ℤ) +ᵥ (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ↔ kpIntReduction 4 x = 1 :=
      (kpIntegerFibre 4 1 x).symm
    rw [one]
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    have zero : x ∈ AddSubgroup.zmultiples (4 : ℤ) ↔ kpIntReduction 4 x = 0 := by
      exact Iff.symm ((ZMod.intCast_zmod_eq_zero_iff_dvd x 4).trans Int.mem_zmultiples_iff.symm)
    rw [zero]
  change _ ∈ _ ∧ _ ∈ _ ∧ _ ∉ _ ∧ _ = _ ∧ _
  rw [fibres]
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, true_and, eq_self]
  change _ ∧ _ ∧ ¬ (((2 : ZMod 4) = 0) ∨ ((2 : ZMod 4) = 1)) ∧ _
  exact ⟨Or.inl rfl, Or.inr rfl, by decide, by decide⟩

end IntegerExamples
section SignAndNormalityExamples

private def kpFiniteSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : (1 : G) ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (inv : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' {a b} ha hb := mul a ha b hb
  inv_mem' {a} ha := inv a ha

private abbrev KPS3 := Equiv.Perm (Fin 3)
private def kpTransposition : KPS3 := Equiv.swap 0 1
private def kpConjugator : KPS3 := Equiv.swap 0 2
private def kpOtherTransposition : KPS3 := Equiv.swap 1 2
private def kpCycle : KPS3 := kpTransposition * kpOtherTransposition
private def kpTwoPerms : Finset KPS3 := {1, kpTransposition}
private def kpThreePerms : Finset KPS3 := {1, kpCycle, kpCycle⁻¹}
private def kpT : Subgroup KPS3 := kpFiniteSubgroup kpTwoPerms (by decide) (by decide) (by decide)
private def kpS3Sign : KPS3 →* ℤˣ := Equiv.Perm.sign

private theorem kpSignNeg : kpS3Sign kpTransposition = -1 :=
  Equiv.Perm.sign_swap (by decide)

private theorem kpUnitChoices (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

private theorem kpSignOnto : Function.Surjective kpS3Sign := by
  intro u
  rcases kpUnitChoices u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨kpTransposition, kpSignNeg⟩

private theorem kpSignKernelCarrier : (kpS3Sign.ker : Set KPS3) = kpThreePerms := by
  ext x
  change kpS3Sign x = 1 ↔ x ∈ kpThreePerms
  exact (by decide : ∀ x : KPS3, kpS3Sign x = 1 ↔ x ∈ kpThreePerms) x

private theorem kpImageTTop : kpT.map kpS3Sign = ⊤ := by
  apply top_unique
  intro u _
  rcases kpUnitChoices u with rfl | rfl
  · exact ⟨1, kpT.one_mem, map_one _⟩
  · exact ⟨kpTransposition, (by decide : kpTransposition ∈ kpTwoPerms), kpSignNeg⟩

private theorem kpTtimesKerIsAll : (kpT : Set KPS3) * (kpS3Sign.ker : Set KPS3) = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul]
  have existsSign : ∃ t ∈ kpT, kpS3Sign t = kpS3Sign g := by
    exact kpImageTTop.ge (Subgroup.mem_top (kpS3Sign g))
  obtain ⟨t, ht, eq⟩ := existsSign
  have kin : t⁻¹ * g ∈ kpS3Sign.ker := by
    change kpS3Sign (t⁻¹ * g) = 1
    rw [map_mul, map_inv, eq, inv_mul_cancel]
  exact ⟨t, ht, t⁻¹ * g, kin, mul_inv_cancel_left _ _⟩

theorem kernelsProjectionsSignOnS3 :
    Function.Surjective kpS3Sign ∧
    (kpS3Sign.ker : Set KPS3) = kpThreePerms ∧ kpS3Sign.ker.Normal ∧
    (∀ U : Subgroup ℤˣ, U = ⊥ ∨ U = ⊤) ∧
    (⊥ : Subgroup ℤˣ).comap kpS3Sign = kpS3Sign.ker ∧
    (⊤ : Subgroup ℤˣ).comap kpS3Sign = ⊤ ∧ kpT.map kpS3Sign = ⊤ ∧
    (kpT.map kpS3Sign).comap kpS3Sign = ⊤ ∧
    (kpT : Set KPS3) * (kpS3Sign.ker : Set KPS3) = Set.univ := by
  refine ⟨kpSignOnto, kpSignKernelCarrier, inferInstance, ?_, rfl, ?_, kpImageTTop, ?_, kpTtimesKerIsAll⟩
  · intro U
    by_cases h : (-1 : ℤˣ) ∈ U
    · right
      apply top_unique
      intro u _
      rcases kpUnitChoices u with rfl | rfl
      · exact U.one_mem
      · exact h
    · left
      apply le_bot_iff.mp
      intro u hu
      rcases kpUnitChoices u with rfl | rfl
      · exact (⊥ : Subgroup ℤˣ).one_mem
      · exact (h hu).elim
  · exact Subgroup.comap_top _
  · rw [kpImageTTop, Subgroup.comap_top]

private theorem kpConjugation :
    kpConjugator * kpTransposition * kpConjugator⁻¹ = kpOtherTransposition ∧
      kpOtherTransposition ∉ kpT :=
  ⟨by decide, by change kpOtherTransposition ∉ kpTwoPerms; decide⟩

private theorem kpTNotNormal : ¬ kpT.Normal := by
  intro h
  have member : kpTransposition ∈ kpT := (by decide : kpTransposition ∈ kpTwoPerms)
  have impossible := h.conj_mem _ member kpConjugator
  rw [kpConjugation.1] at impossible
  exact kpConjugation.2 impossible

theorem kernelsProjectionsFalseEverySubgroupKernel :
    kpConjugator * kpTransposition * kpConjugator⁻¹ = kpOtherTransposition ∧
    kpOtherTransposition ∉ kpT ∧ ¬ kpT.Normal ∧
    (∀ (H : Type*) [Group H] (f : KPS3 →* H), f.ker ≠ kpT) ∧
    ((1 : KPS3) : KPS3 ⧸ kpT) = (kpTransposition : KPS3 ⧸ kpT) ∧
    ((1 : KPS3) * kpConjugator : KPS3 ⧸ kpT) ≠
      (kpTransposition * kpConjugator : KPS3 ⧸ kpT) := by
  refine ⟨kpConjugation.1, kpConjugation.2, kpTNotNormal, ?_, ?_, ?_⟩
  · intro H _ f eq
    exact kpTNotNormal (eq ▸ (inferInstance : f.ker.Normal))
  · rw [QuotientGroup.eq, inv_one, one_mul]
    exact (by decide : kpTransposition ∈ kpTwoPerms)
  · intro equality
    exact (by decide : ((1 : KPS3) * kpConjugator)⁻¹ * (kpTransposition * kpConjugator) ∉ kpTwoPerms)
      (QuotientGroup.eq.mp equality)

private theorem kpTRange : kpT.subtype.range = kpT := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

theorem kernelsProjectionsFalseNormalImage :
    (⊤ : Subgroup kpT).Normal ∧ (⊤ : Subgroup kpT).map kpT.subtype = kpT ∧
    ¬ ((⊤ : Subgroup kpT).map kpT.subtype).Normal ∧
    kpConjugator ∉ kpT.subtype.range := by
  have mapAll : (⊤ : Subgroup kpT).map kpT.subtype = kpT := by
    rw [← MonoidHom.range_eq_map, kpTRange]
  refine ⟨inferInstance, mapAll, ?_, ?_⟩
  · rw [mapAll]
    exact kpTNotNormal
  · rw [kpTRange]
    exact (by decide : kpConjugator ∉ kpTwoPerms)

theorem kernelsProjectionsFalseNormalImageConverse :
    (kpT.map kpS3Sign).Normal ∧ ¬ kpT.Normal ∧
    (kpT.map kpS3Sign).comap kpS3Sign = ⊤ ∧
    (kpT : Set KPS3) * (kpS3Sign.ker : Set KPS3) = Set.univ := by
  refine ⟨?_, kpTNotNormal, ?_, kpTtimesKerIsAll⟩
  · rw [kpImageTTop]
    infer_instance
  · rw [kpImageTTop, Subgroup.comap_top]

theorem kernelsProjectionsFalseNormalPreimageConverse :
    kpT.comap kpT.subtype = ⊤ ∧ (kpT.comap kpT.subtype).Normal ∧ ¬ kpT.Normal ∧
    (kpT.comap kpT.subtype).map kpT.subtype = kpT ⊓ kpT.subtype.range := by
  have pre : kpT.comap kpT.subtype = ⊤ := by
    apply top_unique
    exact fun x _ => x.property
  refine ⟨pre, ?_, kpTNotNormal, ?_⟩
  · rw [pre]
    infer_instance
  · rw [Subgroup.map_comap_eq, inf_comm]

end SignAndNormalityExamples
section SquareOpening

private abbrev KPD4 := DihedralGroup 4
private abbrev KPVertices := Fin 4
private def kpR : KPD4 := DihedralGroup.r 1
private def kpS : KPD4 := DihedralGroup.sr 0
private def kpSquareR : Equiv.Perm KPVertices := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def kpSquareS : Equiv.Perm KPVertices := Equiv.swap 1 3
private def kpSquareActionValue : KPD4 → Equiv.Perm KPVertices
  | .r i => kpSquareR ^ i.val
  | .sr i => kpSquareS * kpSquareR ^ i.val

private def kpSquareAction : KPD4 →* Equiv.Perm KPVertices where
  toFun := kpSquareActionValue
  map_one' := by decide
  map_mul' x y := (by decide : ∀ a b, kpSquareActionValue (a * b) =
    kpSquareActionValue a * kpSquareActionValue b) x y

private def kpD4Rotations : Finset KPD4 := {1, kpR, kpR ^ 2, kpR ^ 3}
private def kpD4HalfTurns : Finset KPD4 := {1, kpR ^ 2}
private def kpD4CosetR : Finset KPD4 := {kpR, kpR ^ 3}
private def kpD4CosetS : Finset KPD4 := {kpS, kpR ^ 2 * kpS}
private def kpD4CosetRS : Finset KPD4 := {kpR * kpS, kpR ^ 3 * kpS}
private def kpD4N : Subgroup KPD4 := kpFiniteSubgroup kpD4HalfTurns (by decide) (by decide) (by decide)
private def kpD4RotationGroup : Subgroup KPD4 := kpFiniteSubgroup kpD4Rotations (by decide) (by decide) (by decide)

private theorem kpRotationsGenerated : kpD4RotationGroup = Subgroup.zpowers kpR := by
  ext x
  change x ∈ kpD4Rotations ↔ x ∈ Subgroup.zpowers kpR
  have ord : orderOf kpR = 4 := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · decide
    · intro p prime d
      have hp : p = 2 := by
        have hle : p ≤ 4 := Nat.le_of_dvd (by decide) d
        have hlo := prime.two_le
        interval_cases p
        · rfl
        · exact ((by decide : ¬ (3 : ℕ) ∣ 4) d).elim
        · exact ((by decide : ¬ Nat.Prime 4) prime).elim
      subst p
      decide
  have finite : ∀ x : KPD4, x ∈ kpD4Rotations ↔ ∃ k : Fin 4, kpR ^ k.val = x := by decide
  rw [finite, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, e⟩
    exact ⟨k.val, by exact_mod_cast e⟩
  · rintro ⟨k, e⟩
    rw [← zpow_mod_orderOf kpR, ord] at e
    have low : 0 ≤ k % (4 : ℤ) := Int.emod_nonneg _ (by decide)
    have high : k % (4 : ℤ) < 4 := Int.emod_lt_of_pos _ (by decide)
    let j : Fin 4 := ⟨(k % 4).toNat, by omega⟩
    refine ⟨j, ?_⟩
    have jVal : (j.val : ℤ) = k % 4 := Int.toNat_of_nonneg low
    rw [← zpow_natCast, jVal]
    exact e

instance kpD4NNormal : kpD4N.Normal where
  conj_mem n hn g := (by decide : ∀ n : KPD4, n ∈ kpD4HalfTurns → ∀ g : KPD4,
    g * n * g⁻¹ ∈ kpD4HalfTurns) n hn g

private abbrev KPD4Q := KPD4 ⧸ kpD4N
private def kpD4Projection : KPD4 →* KPD4Q := QuotientGroup.mk' kpD4N
private def kpD4QuotientReps : Fin 4 → KPD4 := ![1, kpR, kpS, kpR * kpS]

private theorem kpD4CosetTable (g : KPD4) (S : Finset KPD4)
    (h : ∀ x : KPD4, g⁻¹ * x ∈ kpD4HalfTurns ↔ x ∈ S) :
    g • (kpD4N : Set KPD4) = S := by
  ext x
  rw [mem_leftCoset_iff]
  exact h x

theorem kernelsProjectionsDihedralSquareOpening :
    Function.Injective kpSquareAction ∧
    kpSquareAction kpR = kpSquareR ∧ kpSquareAction kpS = kpSquareS ∧
    kpS * kpR * kpS⁻¹ = kpR⁻¹ ∧ (∀ g : KPD4, kpR^2 * g = g * kpR^2) ∧
    (kpD4N : Set KPD4) = kpD4HalfTurns ∧
    kpR • (kpD4N : Set KPD4) = kpD4CosetR ∧
    kpS • (kpD4N : Set KPD4) = kpD4CosetS ∧
    (kpR * kpS) • (kpD4N : Set KPD4) = kpD4CosetRS ∧
    Nat.card KPD4Q = 4 ∧ kpD4Projection.ker = kpD4N := by
  have injective : Function.Injective kpSquareAction := fun a b eq =>
    (by decide : ∀ a b : KPD4, kpSquareActionValue a = kpSquareActionValue b → a = b) a b eq
  refine ⟨injective, by decide, by decide, by decide, by decide, rfl,
    kpD4CosetTable _ _ (by decide), kpD4CosetTable _ _ (by decide),
    kpD4CosetTable _ _ (by decide), ?_, QuotientGroup.ker_mk' _⟩
  let eval (i : Fin 4) := kpD4Projection (kpD4QuotientReps i)
  have he : Function.Injective eval := by
    intro a b e
    have he := QuotientGroup.eq_iff_div_mem.mp e
    exact (by decide : ∀ a b : Fin 4, kpD4QuotientReps a / kpD4QuotientReps b ∈ kpD4HalfTurns → a = b)
      a b he
  have hs : Function.Surjective eval := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective kpD4N q
    obtain ⟨i, hi⟩ := (by decide : ∀ x : KPD4, ∃ i : Fin 4, kpD4QuotientReps i / x ∈ kpD4HalfTurns) x
    exact ⟨i, QuotientGroup.eq_iff_div_mem.mpr hi⟩
  exact (Nat.card_congr (Equiv.ofBijective eval ⟨he, hs⟩).symm).trans (Nat.card_fin 4)

theorem kernelsProjectionsDihedralRotationPullback :
    kpD4Projection kpR * kpD4Projection kpR = 1 ∧
    (kpD4RotationGroup.map kpD4Projection : Set KPD4Q) = {1, kpD4Projection kpR} ∧
    (kpD4RotationGroup.map kpD4Projection).comap kpD4Projection = Subgroup.zpowers kpR ∧
    (Subgroup.zpowers kpR : Set KPD4) = (kpD4N : Set KPD4) ∪ kpR • (kpD4N : Set KPD4) := by
  have square : kpD4Projection kpR * kpD4Projection kpR = 1 := by
    rw [← map_mul, ← pow_two]
    exact (QuotientGroup.eq_one_iff _).mpr (by change kpR ^ 2 ∈ kpD4HalfTurns; decide)
  refine ⟨square, ?_, ?_, ?_⟩
  · ext q
    change (∃ x ∈ kpD4RotationGroup, kpD4Projection x = q) ↔ q ∈ ({1, kpD4Projection kpR} : Set KPD4Q)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have reps : ∀ x : KPD4, x ∈ kpD4Rotations → x / 1 ∈ kpD4HalfTurns ∨ x / kpR ∈ kpD4HalfTurns := by decide
      rcases reps x hx with h | h
      · exact Or.inl (by rw [← map_one kpD4Projection]; exact QuotientGroup.eq_iff_div_mem.mpr h)
      · exact Or.inr (QuotientGroup.eq_iff_div_mem.mpr h)
    · rintro (rfl | rfl)
      · exact ⟨1, kpD4RotationGroup.one_mem, map_one _⟩
      · exact ⟨kpR, (by decide : kpR ∈ kpD4Rotations), rfl⟩
  · have le : kpD4Projection.ker ≤ kpD4RotationGroup := by
      rw [show kpD4Projection.ker = kpD4N from QuotientGroup.ker_mk' _]
      exact (by decide : ∀ x : KPD4, x ∈ kpD4HalfTurns → x ∈ kpD4Rotations)
    rw [Subgroup.comap_map_eq_self le, kpRotationsGenerated]
  · rw [← kpRotationsGenerated, kpD4CosetTable kpR kpD4CosetR (by decide)]
    ext x
    change x ∈ kpD4Rotations ↔ x ∈ kpD4HalfTurns ∨ x ∈ kpD4CosetR
    exact (by decide : ∀ x : KPD4, x ∈ kpD4Rotations ↔ x ∈ kpD4HalfTurns ∨ x ∈ kpD4CosetR) x

end SquareOpening
section KleinFourWitnesses

private abbrev KPV4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev KPC2 := Multiplicative (ZMod 2)
private def kpA : KPV4 := Multiplicative.ofAdd (1, 0)
private def kpB : KPV4 := Multiplicative.ofAdd (0, 1)
private def kpDiag : KPV4 := kpA * kpB
private def kpC : KPC2 := Multiplicative.ofAdd 1

private def kpKleinF : KPV4 →* KPC2 where
  toFun x := Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2)
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd ((x.toAdd.1 + y.toAdd.1) + (x.toAdd.2 + y.toAdd.2)) =
      Multiplicative.ofAdd ((x.toAdd.1 + x.toAdd.2) + (y.toAdd.1 + y.toAdd.2))
    rw [add_add_add_comm]

private def kpKleinASet : Finset KPV4 := {1, kpA}
private def kpKleinBSet : Finset KPV4 := {1, kpB}
private def kpKleinABSet : Finset KPV4 := {1, kpDiag}
private def kpKleinA : Subgroup KPV4 := kpFiniteSubgroup kpKleinASet (by decide) (by decide) (by decide)
private def kpKleinB : Subgroup KPV4 := kpFiniteSubgroup kpKleinBSet (by decide) (by decide) (by decide)

private theorem kpKleinGenerated (x : KPV4) (hx : x ≠ 1) (hx2 : x ^ 2 = 1) (y : KPV4) :
    y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
  have two : orderOf x = 2 := orderOf_eq_prime (p := 2) hx2 hx
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf x, two]
    have r : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases r with r | r <;> simp [r]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem kpKleinAIsCyclic : kpKleinA = Subgroup.zpowers kpA := by
  ext x
  change x ∈ kpKleinASet ↔ x ∈ Subgroup.zpowers kpA
  rw [kpKleinGenerated kpA (by decide) (by decide)]
  exact (by decide : ∀ x : KPV4, x ∈ kpKleinASet ↔ x = 1 ∨ x = kpA) x

private theorem kpKleinBIsCyclic : kpKleinB = Subgroup.zpowers kpB := by
  ext x
  change x ∈ kpKleinBSet ↔ x ∈ Subgroup.zpowers kpB
  rw [kpKleinGenerated kpB (by decide) (by decide)]
  exact (by decide : ∀ x : KPV4, x ∈ kpKleinBSet ↔ x = 1 ∨ x = kpB) x

private theorem kpKleinKernel : kpKleinF.ker = Subgroup.zpowers kpDiag := by
  ext x
  change kpKleinF x = 1 ↔ x ∈ Subgroup.zpowers kpDiag
  rw [kpKleinGenerated kpDiag (by decide) (by decide)]
  exact (by decide : ∀ x : KPV4, kpKleinF x = 1 ↔ x = 1 ∨ x = kpDiag) x

private theorem kpKleinOnto : Function.Surjective kpKleinF :=
  (by decide : ∀ x : KPC2, ∃ a : KPV4, kpKleinF a = x)

noncomputable def kernelsProjectionsKleinQuotientIdentified :
    KPV4 ⧸ kpKleinF.ker ≃* KPC2 :=
  QuotientGroup.quotientKerEquivOfSurjective kpKleinF kpKleinOnto

theorem kernelsProjectionsKleinQuotientFormula :
    (kernelsProjectionsKleinQuotientIdentified.toMonoidHom.comp
      (QuotientGroup.mk' kpKleinF.ker)) = kpKleinF ∧
    kpKleinF.ker = Subgroup.zpowers kpDiag ∧
    kpKleinF 1 = 1 ∧ kpKleinF kpDiag = 1 ∧ kpKleinF kpA = kpC ∧ kpKleinF kpB = kpC := by
  refine ⟨?_, kpKleinKernel, by decide, by decide, by decide, by decide⟩
  apply MonoidHom.ext
  intro x
  rfl

private theorem kpKleinIntersection : kpKleinA ⊓ kpKleinB = ⊥ := by
  ext x
  change (x ∈ kpKleinASet ∧ x ∈ kpKleinBSet) ↔ x = 1
  exact (by decide : ∀ x : KPV4, (x ∈ kpKleinASet ∧ x ∈ kpKleinBSet) ↔ x = 1) x

private theorem kpKleinAImage : kpKleinA.map kpKleinF = ⊤ := by
  apply top_unique
  intro x _
  exact (by decide : ∀ x : KPC2, ∃ a ∈ kpKleinASet, kpKleinF a = x) x

private theorem kpKleinBImage : kpKleinB.map kpKleinF = ⊤ := by
  apply top_unique
  intro x _
  exact (by decide : ∀ x : KPC2, ∃ a ∈ kpKleinBSet, kpKleinF a = x) x

theorem kernelsProjectionsFalseImageIntersection :
    kpKleinA = Subgroup.zpowers kpA ∧ kpKleinB = Subgroup.zpowers kpB ∧
    kpKleinA ⊓ kpKleinB = ⊥ ∧ (kpKleinA ⊓ kpKleinB).map kpKleinF = ⊥ ∧
    kpKleinA.map kpKleinF = ⊤ ∧ kpKleinB.map kpKleinF = ⊤ ∧
    kpC ∈ kpKleinA.map kpKleinF ⊓ kpKleinB.map kpKleinF ∧
    kpC ∉ (kpKleinA ⊓ kpKleinB).map kpKleinF ∧
    kpA ∈ kpKleinA ∧ kpB ∈ kpKleinB ∧ kpA ≠ kpB ∧
    kpKleinF kpA = kpC ∧ kpKleinF kpB = kpC ∧ ¬ kpKleinF.ker ≤ kpKleinA ∧
    Function.Surjective kpKleinF := by
  have image : (kpKleinA ⊓ kpKleinB).map kpKleinF = ⊥ := by rw [kpKleinIntersection, Subgroup.map_bot]
  refine ⟨kpKleinAIsCyclic, kpKleinBIsCyclic, kpKleinIntersection, image, kpKleinAImage, kpKleinBImage,
    ?_, ?_, (by decide : kpA ∈ kpKleinASet), (by decide : kpB ∈ kpKleinBSet),
    by decide, by decide, by decide, ?_, kpKleinOnto⟩
  · rw [kpKleinAImage, kpKleinBImage, inf_idem]
    exact Subgroup.mem_top _
  · rw [image]
    exact (by decide : kpC ≠ 1)
  · intro inclusion
    exact (by decide : kpDiag ∉ kpKleinASet) (inclusion (by change kpKleinF kpDiag = 1; decide))

theorem kernelsProjectionsFalsePreimageImage :
    kpKleinA.map kpKleinF = ⊤ ∧ (kpKleinA.map kpKleinF).comap kpKleinF = ⊤ ∧
    Nat.card KPV4 = 4 ∧ Nat.card kpKleinA = 2 ∧
    kpKleinF kpDiag = kpKleinF 1 ∧ kpDiag ∉ kpKleinA := by
  refine ⟨kpKleinAImage, ?_, Nat.card_eq_fintype_card.trans (by decide), ?_,
    by decide, (by decide : kpDiag ∉ kpKleinASet)⟩
  · rw [kpKleinAImage, Subgroup.comap_top]
  · change Nat.card {x : KPV4 // x ∈ kpKleinASet} = 2
    exact (Nat.card_eq_finsetCard kpKleinASet).trans (by decide)

end KleinFourWitnesses

end

section

section KernelsProjectionsExercise01

open AddSubgroup

private abbrev KernelsExC18 := ZMod 18
private abbrev kernelsExMod18 := Int.castAddHom KernelsExC18
private def kernelsEx18Divisors : Finset ℕ := {1, 2, 3, 6, 9, 18}

private theorem kernelsEx01ResidueCast (x : ℤ) :
    (((x % 18 : ℤ) : KernelsExC18)) = x := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
  change (x % 18) % 18 = x % 18
  exact Int.emod_emod _ _

private theorem kernelsEx01RemainderMultiple (d : ℕ) (hd : d ∣ 18) (x : ℤ) :
    (d : ℤ) ∣ x % 18 ↔ (d : ℤ) ∣ x := by
  have intDvd : (d : ℤ) ∣ (18 : ℤ) := by exact_mod_cast hd
  have divided := Int.emod_add_mul_ediv x 18
  have second : (d : ℤ) ∣ 18 * (x / 18) := dvd_mul_of_dvd_left intDvd _
  constructor
  · intro residue
    rw [← divided]
    exact dvd_add residue second
  · intro full
    have eq : x % 18 = x - 18 * (x / 18) := by omega
    rw [eq]
    exact dvd_sub full second

theorem kernelsEx01CyclicSubgroups (A : AddSubgroup KernelsExC18) :
    ∃! d : ℕ, d ∈ kernelsEx18Divisors ∧ A = zmultiples (d : KernelsExC18) := by
  have allDivisors : ∀ k : Fin 19, (k.val ∣ 18) ↔ k.val ∈ kernelsEx18Divisors := by decide
  have card : Nat.card KernelsExC18 = 18 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have dvd := AddSubgroup.card_addSubgroup_dvd_card A
  rw [card] at dvd
  let d := 18 / Nat.card A
  have dMul : d * Nat.card A = 18 := Nat.div_mul_cancel dvd
  have dDvd : d ∣ 18 := ⟨Nat.card A, dMul.symm⟩
  have dBound : d < 19 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dDvd)
  have genCard (e : ℕ) (he : e ∣ 18) :
      Nat.card (zmultiples (e : KernelsExC18)) = 18 / e := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe e (by decide), Nat.gcd_eq_right he]
  have dPos : 0 < d := Nat.pos_of_dvd_of_pos dDvd (by decide)
  have ACard : Nat.card A = 18 / d := by
    calc
      Nat.card A = (Nat.card A * d) / d := (Nat.mul_div_cancel _ dPos).symm
      _ = 18 / d := congrArg (· / d) ((mul_comm _ _).trans dMul)
  refine ⟨d, ⟨(allDivisors ⟨d, dBound⟩).mp dDvd,
    IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr (ACard.trans (genCard d dDvd).symm)⟩, ?_⟩
  rintro e ⟨he, eq⟩
  have eBound : e < 19 := by
    have : ∀ k ∈ kernelsEx18Divisors, k < 19 := by decide
    exact this e he
  have eDvd := (allDivisors ⟨e, eBound⟩).mpr he
  have eMul : (18 / e) * e = 18 := Nat.div_mul_cancel eDvd
  have eCount : 18 / e = Nat.card A := (genCard e eDvd).symm.trans (congrArg (fun B : AddSubgroup KernelsExC18 => Nat.card B) eq.symm)
  rw [eCount, mul_comm] at eMul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (eMul.trans dMul.symm)

theorem kernelsEx01PreimageOfDivisor (d : ℕ) (hd : d ∣ 18) :
    kernelsExMod18 ⁻¹' (zmultiples (d : KernelsExC18) : Set KernelsExC18) =
      {x : ℤ | (d : ℤ) ∣ x} := by
  ext x
  change ((x : KernelsExC18) ∈ zmultiples (d : KernelsExC18)) ↔ (d : ℤ) ∣ x
  rw [← kernelsEx01RemainderMultiple d hd x]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp hx
    have same : (((d : ℤ) * k : ℤ) : KernelsExC18) = (x : KernelsExC18) := by
      simpa only [Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm] using hk
    have rem := (ZMod.intCast_eq_intCast_iff' _ _ _).mp same
    have multiple : (d : ℤ) ∣ (d : ℤ) * k := dvd_mul_right _ _
    change (d : ℤ) * k % 18 = x % 18 at rem
    exact rem ▸ (kernelsEx01RemainderMultiple d hd ((d : ℤ) * k)).mpr multiple
  · intro hx
    obtain ⟨k, hk⟩ := hx
    apply mem_zmultiples_iff.mpr
    refine ⟨k, ?_⟩
    rw [← kernelsEx01ResidueCast x, hk, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm]

private def kernelsEx01Residues (m : ℕ) : Finset KernelsExC18 :=
  (Finset.range 18).image fun k : ℕ => (m : KernelsExC18) * (k : KernelsExC18)

private theorem kernelsEx01ResiduesAreMultiples (m : ℕ) :
    (zmultiples (m : KernelsExC18) : Set KernelsExC18) = kernelsEx01Residues m := by
  ext t
  change t ∈ zmultiples (m : KernelsExC18) ↔ t ∈ kernelsEx01Residues m
  rw [mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    let j := (k % 18).toNat
    have jEq : (j : ℤ) = k % 18 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have small : j < 18 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 18)
      omega
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_range.mpr small, ?_⟩
    have jC : (j : KernelsExC18) = (k : KernelsExC18) := by
      rw [← Int.cast_natCast, jEq, kernelsEx01ResidueCast]
    rw [jC, zsmul_eq_mul, mul_comm]
  · intro h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨k, by rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]⟩

private def kernelsEx01Even : Finset KernelsExC18 := {0, 2, 4, 6, 8, 10, 12, 14, 16}
private def kernelsEx01Thirds : Finset KernelsExC18 := {0, 3, 6, 9, 12, 15}
private def kernelsEx01Sixths : Finset KernelsExC18 := {0, 6, 12}

theorem kernelsEx01AllSixCarriers :
    (zmultiples (18 : KernelsExC18) : Set KernelsExC18) = ({0} : Finset KernelsExC18) ∧
    (zmultiples (9 : KernelsExC18) : Set KernelsExC18) = ({0, 9} : Finset KernelsExC18) ∧
    (zmultiples (6 : KernelsExC18) : Set KernelsExC18) = kernelsEx01Sixths ∧
    (zmultiples (3 : KernelsExC18) : Set KernelsExC18) = kernelsEx01Thirds ∧
    (zmultiples (2 : KernelsExC18) : Set KernelsExC18) = kernelsEx01Even ∧
    (zmultiples (1 : KernelsExC18) : Set KernelsExC18) = Set.univ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (kernelsEx01ResiduesAreMultiples 18).trans (congrArg _ (by decide : kernelsEx01Residues 18 = {0}))
  · exact (kernelsEx01ResiduesAreMultiples 9).trans (congrArg _ (by decide : kernelsEx01Residues 9 = {0,9}))
  · exact (kernelsEx01ResiduesAreMultiples 6).trans (congrArg _ (by decide : kernelsEx01Residues 6 = kernelsEx01Sixths))
  · exact (kernelsEx01ResiduesAreMultiples 3).trans (congrArg _ (by decide : kernelsEx01Residues 3 = kernelsEx01Thirds))
  · exact (kernelsEx01ResiduesAreMultiples 2).trans (congrArg _ (by decide : kernelsEx01Residues 2 = kernelsEx01Even))
  · exact (kernelsEx01ResiduesAreMultiples 1).trans
      ((congrArg (fun E : Finset KernelsExC18 => (E : Set KernelsExC18))
        (by decide : kernelsEx01Residues 1 = Finset.univ)).trans Finset.coe_univ)

private def kernelsEx01FirstMultiples (m count : ℕ) : List KernelsExC18 :=
  (List.range count).map fun k => (m : KernelsExC18) * (k + 1)

theorem kernelsEx01ReadOffResidues :
    kernelsEx01FirstMultiples 8 9 = [8, 16, 6, 14, 4, 12, 2, 10, 0] ∧
    kernelsEx01FirstMultiples 12 3 = [12, 6, 0] ∧
    kernelsEx01FirstMultiples 15 6 = [15, 12, 9, 6, 3, 0] ∧
    (kernelsEx01FirstMultiples 8 9).toFinset = kernelsEx01Residues 8 ∧
    (kernelsEx01FirstMultiples 12 3).toFinset = kernelsEx01Residues 12 ∧
    (kernelsEx01FirstMultiples 15 6).toFinset = kernelsEx01Residues 15 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem kernelsEx01WholeImage (m : ℕ) :
    kernelsExMod18 '' ({x : ℤ | (m : ℤ) ∣ x}) =
      (zmultiples (m : KernelsExC18) : Set KernelsExC18) := by
  ext t
  constructor
  · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
    apply mem_zmultiples_iff.mpr
    exact ⟨k, by change k • (m : KernelsExC18) = ((m * k : ℤ) : KernelsExC18)
                 rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
  · intro ht
    obtain ⟨k, rfl⟩ := mem_zmultiples_iff.mp ht
    refine ⟨(m : ℤ) * k, ⟨k, rfl⟩, ?_⟩
    change ((m * k : ℤ) : KernelsExC18) = k • (m : KernelsExC18)
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_comm]

theorem kernelsEx01ImagesAndPreimages :
    (kernelsExMod18 '' {x : ℤ | (8 : ℤ) ∣ x} = (kernelsEx01Even : Set KernelsExC18) ∧
      kernelsExMod18 ⁻¹' (kernelsEx01Even : Set KernelsExC18) = {x : ℤ | (2 : ℤ) ∣ x}) ∧
    (kernelsExMod18 '' {x : ℤ | (12 : ℤ) ∣ x} = (kernelsEx01Sixths : Set KernelsExC18) ∧
      kernelsExMod18 ⁻¹' (kernelsEx01Sixths : Set KernelsExC18) = {x : ℤ | (6 : ℤ) ∣ x}) ∧
    (kernelsExMod18 '' {x : ℤ | (15 : ℤ) ∣ x} = (kernelsEx01Thirds : Set KernelsExC18) ∧
      kernelsExMod18 ⁻¹' (kernelsEx01Thirds : Set KernelsExC18) = {x : ℤ | (3 : ℤ) ∣ x}) := by
  have ⟨_, _, six, three, two, _⟩ := kernelsEx01AllSixCarriers
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (kernelsEx01WholeImage 8).trans ((kernelsEx01ResiduesAreMultiples 8).trans
      (congrArg _ (by decide : kernelsEx01Residues 8 = kernelsEx01Even)))
  · rw [← two]
    exact kernelsEx01PreimageOfDivisor 2 (by decide)
  · exact (kernelsEx01WholeImage 12).trans ((kernelsEx01ResiduesAreMultiples 12).trans
      (congrArg _ (by decide : kernelsEx01Residues 12 = kernelsEx01Sixths)))
  · rw [← six]
    exact kernelsEx01PreimageOfDivisor 6 (by decide)
  · exact (kernelsEx01WholeImage 15).trans ((kernelsEx01ResiduesAreMultiples 15).trans
      (congrArg _ (by decide : kernelsEx01Residues 15 = kernelsEx01Thirds)))
  · rw [← three]
    exact kernelsEx01PreimageOfDivisor 3 (by decide)

theorem kernelsEx01SaturationByKernelAndBezout (m : ℕ) :
    let M := {x : ℤ | (m : ℤ) ∣ x}
    kernelsExMod18 ⁻¹' (kernelsExMod18 '' M) =
      {x : ℤ | ∃ a b : ℤ, x = (m : ℤ) * a + 18 * b} ∧
    {x : ℤ | ∃ a b : ℤ, x = (m : ℤ) * a + 18 * b} =
      {x : ℤ | (m.gcd 18 : ℤ) ∣ x} := by
  dsimp only
  constructor
  · ext x
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, same⟩
      change ((m * a : ℤ) : KernelsExC18) = (x : KernelsExC18) at same
      obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 18).mp same
      change x - (m : ℤ) * a = 18 * b at hb
      exact ⟨a, b, by linarith⟩
    · rintro ⟨a, b, eq⟩
      refine ⟨(m : ℤ) * a, ⟨a, rfl⟩, ?_⟩
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 18).mpr
      exact ⟨b, by change x - (m : ℤ) * a = 18 * b; linarith⟩
  · ext x
    constructor
    · rintro ⟨a, b, rfl⟩
      have left : (m.gcd 18 : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_left m 18
      have right : (m.gcd 18 : ℤ) ∣ (18 : ℤ) := by exact_mod_cast Nat.gcd_dvd_right m 18
      exact dvd_add (dvd_mul_of_dvd_left left _) (dvd_mul_of_dvd_left right _)
    · rintro ⟨c, rfl⟩
      refine ⟨m.gcdA 18 * c, m.gcdB 18 * c, ?_⟩
      rw [Nat.gcd_eq_gcd_ab m 18]
      push_cast
      ring

end KernelsProjectionsExercise01
section KernelsProjectionsExercises02And03

open Subgroup
open scoped Pointwise

private def kernelsExCoset {G : Type*} [Group G] [DecidableEq G] (Z : Finset G) (a : G) : Finset G :=
  Z.image (a * ·)

private theorem kernelsExCosetCarrier {G : Type*} [Group G] [DecidableEq G]
    (Z : Finset G) {N : Subgroup G} (carrier : (N : Set G) = Z) (a : G) :
    (kernelsExCoset Z a : Set G) = a • (N : Set G) := by
  rw [kernelsExCoset, Finset.coe_image, ← carrier]
  rfl

private theorem kernelsExCosetEquals {G : Type*} [Group G] [DecidableEq G]
    (Z : Finset G) {N : Subgroup G} [N.Normal] (carrier : (N : Set G) = Z) (a b : G) :
    QuotientGroup.mk' N a = QuotientGroup.mk' N b ↔ kernelsExCoset Z a = kernelsExCoset Z b := by
  change ((a : G ⧸ N) = (b : G ⧸ N)) ↔ _
  rw [QuotientGroup.eq, ← leftCoset_eq_iff, ← kernelsExCosetCarrier Z carrier a,
    ← kernelsExCosetCarrier Z carrier b]
  exact ⟨fun h => Finset.coe_injective h, congrArg (fun S : Finset G => (S : Set G))⟩

private noncomputable def kernelsExQuotientRepresentatives
    {G : Type*} [Group G] [DecidableEq G] {m : ℕ} (rep : Fin m → G)
    (Z : Finset G) {N : Subgroup G} [N.Normal] (carrier : (N : Set G) = Z)
    (different : Function.Injective (kernelsExCoset Z ∘ rep))
    (cover : ∀ a : G, ∃ i, kernelsExCoset Z (rep i) = kernelsExCoset Z a) :
    Fin m ≃ (G ⧸ N) :=
  Equiv.ofBijective (QuotientGroup.mk' N ∘ rep) ⟨
    fun _ _ eq => different ((kernelsExCosetEquals Z carrier _ _).mp eq),
    fun q => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨i, hi⟩ := cover a
      exact ⟨i, (kernelsExCosetEquals Z carrier _ _).mpr hi⟩⟩

private theorem kernelsExLiftedCosetCell {G : Type*} [Group G] [DecidableEq G]
    (Z : Finset G) {N : Subgroup G} [N.Normal] (carrier : (N : Set G) = Z) (a : G) :
    (QuotientGroup.mk' N) ⁻¹' ({QuotientGroup.mk' N a} : Set (G ⧸ N)) =
      (kernelsExCoset Z a : Set G) := by
  ext x
  rw [kernelsExCosetCarrier Z carrier, mem_leftCoset_iff]
  change ((x : G ⧸ N) = (a : G ⧸ N)) ↔ _
  rw [eq_comm, QuotientGroup.eq]
  rfl

private theorem kernelsEx02SaturationProduct {G : Type*} [Group G] (N A : Subgroup G) [N.Normal] :
    ((A.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) : Set G) =
      (A : Set G) * (N : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, same⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx)
    have h : a⁻¹ * x ∈ N := QuotientGroup.eq.mp same
    exact ⟨a, ha, a⁻¹ * x, h, by simp⟩
  · rintro ⟨a, ha, n, hn, rfl⟩
    exact Subgroup.mem_map.mpr ⟨a, ha, QuotientGroup.eq.mpr (by simpa using hn)⟩

theorem kernelsEx02GreatestSubgroupWithSameImage {G : Type*} [Group G]
    (N A : Subgroup G) [N.Normal] :
    IsGreatest {B : Subgroup G | B.map (QuotientGroup.mk' N) = A.map (QuotientGroup.mk' N)}
      ((A.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N)) := by
  let π := QuotientGroup.mk' N
  refine ⟨Subgroup.map_comap_eq_self ?_, ?_⟩
  · exact (MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)).symm ▸ le_top
  · intro B same x hx
    change B.map π = A.map π at same
    change π x ∈ A.map π
    rw [← same]
    exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

theorem kernelsEx02ContainingKernelIsGreatest {G : Type*} [Group G]
    (N A : Subgroup G) [N.Normal] :
    N ≤ A ↔ (A.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = A := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left]

private abbrev KernelsExD4 := DihedralGroup 4
private def kernelsExD4R : KernelsExD4 := DihedralGroup.r 1
private def kernelsExD4S : KernelsExD4 := DihedralGroup.sr 0
private def kernelsExD4ZSet : Finset KernelsExD4 := {1, kernelsExD4R ^ 2}
private abbrev kernelsExD4N := center KernelsExD4

private theorem kernelsExD4NCarrier : (kernelsExD4N : Set KernelsExD4) = kernelsExD4ZSet := by
  ext x
  have calcCenter : ∀ a : KernelsExD4, (∀ b : KernelsExD4, b * a = a * b) ↔ a ∈ kernelsExD4ZSet := by decide
  exact mem_center_iff.trans (calcCenter x)

private def kernelsExD4Rep : Fin 4 → KernelsExD4 :=
  ![1, kernelsExD4R, kernelsExD4S, kernelsExD4R * kernelsExD4S]

theorem kernelsEx02D4Cosets :
    kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep 0) = {1, kernelsExD4R ^ 2} ∧
    kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep 1) = {kernelsExD4R, kernelsExD4R ^ 3} ∧
    kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep 2) = {kernelsExD4S, kernelsExD4R ^ 2 * kernelsExD4S} ∧
    kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep 3) =
      {kernelsExD4R * kernelsExD4S, kernelsExD4R ^ 3 * kernelsExD4S} := by
  exact ⟨by decide, by decide, by decide, by decide⟩

private noncomputable def kernelsEx02D4QuotientEnum : Fin 4 ≃ (KernelsExD4 ⧸ kernelsExD4N) :=
  kernelsExQuotientRepresentatives kernelsExD4Rep kernelsExD4ZSet kernelsExD4NCarrier
    (by
      have inj : ∀ i j : Fin 4, kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep i) =
        kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep j) → i = j := by decide
      exact fun _ _ => inj _ _)
    (by decide)

private def kernelsEx02D4Table : Fin 10 → Finset KernelsExD4 :=
  ![{1}, kernelsExD4ZSet, {1, kernelsExD4S}, {1, kernelsExD4R ^ 2 * kernelsExD4S},
    {1, kernelsExD4R * kernelsExD4S}, {1, kernelsExD4R ^ 3 * kernelsExD4S},
    {1, kernelsExD4R, kernelsExD4R ^ 2, kernelsExD4R ^ 3},
    {1, kernelsExD4R ^ 2, kernelsExD4S, kernelsExD4R ^ 2 * kernelsExD4S},
    {1, kernelsExD4R ^ 2, kernelsExD4R * kernelsExD4S, kernelsExD4R ^ 3 * kernelsExD4S}, Finset.univ]

private def kernelsExIsSubgroup {G : Type*} [Group G] (S : Finset G) : Prop :=
  1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S)

private instance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    Decidable (kernelsExIsSubgroup S) := by unfold kernelsExIsSubgroup; infer_instance

private def kernelsEx02D4Subgroup (i : Fin 10) : Subgroup KernelsExD4 := by
  have tab : ∀ j, kernelsExIsSubgroup (kernelsEx02D4Table j) := by decide
  exact
    { carrier := kernelsEx02D4Table i
      one_mem' := (tab i).1
      mul_mem' := fun {a b} ha hb => (tab i).2.1 a ha b hb
      inv_mem' := fun {a} ha => (tab i).2.2 a ha }

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Exercise 2 starts with these ten subgroup carriers. -/
theorem kernelsEx02AllTenD4Subgroups (A : Subgroup KernelsExD4) :
    ∃! i : Fin 10, A = kernelsEx02D4Subgroup i := by
  have listing : ∀ S ∈ (Finset.univ : Finset KernelsExD4).powerset,
      kernelsExIsSubgroup S → ∃ j, S = kernelsEx02D4Table j := by decide
  classical
  let S := (A : Set KernelsExD4).toFinset
  have adapted : kernelsExIsSubgroup S :=
    ⟨Set.mem_toFinset.mpr A.one_mem,
      fun a ha b hb => Set.mem_toFinset.mpr (A.mul_mem (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)),
      fun a ha => Set.mem_toFinset.mpr (A.inv_mem (Set.mem_toFinset.mp ha))⟩
  obtain ⟨i, hi⟩ := listing S (Finset.mem_powerset.mpr (Finset.subset_univ _)) adapted
  have eq : A = kernelsEx02D4Subgroup i := by
    ext x
    change (x ∈ (A : Set KernelsExD4)) ↔ x ∈ kernelsEx02D4Table i
    rw [← hi, Set.mem_toFinset]
  have different : ∀ i j : Fin 10, kernelsEx02D4Table i = kernelsEx02D4Table j → i = j := by decide
  refine ⟨i, eq, ?_⟩
  intro j hj
  apply different
  apply Finset.coe_injective
  exact congrArg (fun B : Subgroup KernelsExD4 => (B : Set KernelsExD4)) (hj.symm.trans eq)

private def kernelsEx02Row : Fin 10 → Fin 5 := ![0, 0, 2, 2, 3, 3, 1, 2, 3, 4]
private def kernelsEx02D4ImageLabels : Fin 5 → Finset (Fin 4) :=
  ![{0}, {0, 1}, {0, 2}, {0, 3}, Finset.univ]
private def kernelsEx02D4Largest : Fin 5 → Fin 10 := ![1, 6, 7, 8, 9]
private abbrev kernelsEx02D4π := QuotientGroup.mk' kernelsExD4N

/-- The image in each row is exactly the set of cosets that subgroup meets. -/
theorem kernelsEx02D4ImageTable (i : Fin 10) :
    ((kernelsEx02D4Subgroup i).map kernelsEx02D4π : Set (KernelsExD4 ⧸ kernelsExD4N)) =
      kernelsEx02D4QuotientEnum '' (kernelsEx02D4ImageLabels (kernelsEx02Row i) : Set (Fin 4)) := by
  have tab : ∀ i : Fin 10, ∀ j : Fin 4,
      (∃ x ∈ kernelsEx02D4Table i,
        kernelsExCoset kernelsExD4ZSet x = kernelsExCoset kernelsExD4ZSet (kernelsExD4Rep j)) ↔
      j ∈ kernelsEx02D4ImageLabels (kernelsEx02Row i) := by decide
  apply Set.ext
  intro q
  obtain ⟨j, rfl⟩ := kernelsEx02D4QuotientEnum.surjective q
  change kernelsEx02D4QuotientEnum j ∈ (kernelsEx02D4Subgroup i).map kernelsEx02D4π ↔
    kernelsEx02D4QuotientEnum j ∈ kernelsEx02D4QuotientEnum ''
      (kernelsEx02D4ImageLabels (kernelsEx02Row i) : Set (Fin 4))
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply, Subgroup.mem_map]
  change (∃ x ∈ kernelsEx02D4Table i, kernelsEx02D4π x = kernelsEx02D4π (kernelsExD4Rep j)) ↔
    j ∈ kernelsEx02D4ImageLabels (kernelsEx02Row i)
  simpa only [kernelsExCosetEquals kernelsExD4ZSet kernelsExD4NCarrier] using tab i j

theorem kernelsEx02D4SaturationTable (i : Fin 10) :
    ((kernelsEx02D4Subgroup i).map kernelsEx02D4π).comap kernelsEx02D4π =
      kernelsEx02D4Subgroup (kernelsEx02D4Largest (kernelsEx02Row i)) := by
  have tab : ∀ i : Fin 10, ∀ x : KernelsExD4,
      (∃ a ∈ kernelsEx02D4Table i, ∃ n ∈ kernelsExD4ZSet, a * n = x) ↔
      x ∈ kernelsEx02D4Table (kernelsEx02D4Largest (kernelsEx02Row i)) := by decide
  apply SetLike.coe_injective
  rw [kernelsEx02SaturationProduct]
  apply Set.ext
  intro x
  rw [kernelsExD4NCarrier]
  exact tab i x

theorem kernelsEx02D4GreatestAndSizes (i : Fin 10) :
    let A := kernelsEx02D4Subgroup i
    let B := kernelsEx02D4Subgroup (kernelsEx02D4Largest (kernelsEx02Row i))
    IsGreatest {V : Subgroup KernelsExD4 | V.map kernelsEx02D4π = A.map kernelsEx02D4π} B ∧
    Nat.card (A.map kernelsEx02D4π) = Nat.card B / 2 := by
  dsimp only
  constructor
  · rw [← kernelsEx02D4SaturationTable]
    exact kernelsEx02GreatestSubgroupWithSameImage _ _
  · let Q := kernelsEx02D4ImageLabels (kernelsEx02Row i)
    let L := kernelsEx02D4Table (kernelsEx02D4Largest (kernelsEx02Row i))
    have labelCount : Nat.card (kernelsEx02D4Subgroup i |>.map kernelsEx02D4π) = Q.card := by
      change Nat.card (↑(((kernelsEx02D4Subgroup i).map kernelsEx02D4π :
        Subgroup (KernelsExD4 ⧸ kernelsExD4N)) : Set (KernelsExD4 ⧸ kernelsExD4N))) = Q.card
      rw [kernelsEx02D4ImageTable]
      change Nat.card (kernelsEx02D4QuotientEnum '' (Q : Set (Fin 4))) = Q.card
      rw [← Nat.card_congr (Set.BijOn.equiv kernelsEx02D4QuotientEnum
        ⟨Set.mapsTo_image _ _, kernelsEx02D4QuotientEnum.injective.injOn, Set.surjOn_image _ _⟩)]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe Q
    have bigCount : Nat.card (kernelsEx02D4Subgroup (kernelsEx02D4Largest (kernelsEx02Row i))) = L.card := by
      change Nat.card (↑(L : Set KernelsExD4)) = L.card
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe L
    have sizes : ∀ i : Fin 10,
        (kernelsEx02D4ImageLabels (kernelsEx02Row i)).card =
          (kernelsEx02D4Table (kernelsEx02D4Largest (kernelsEx02Row i))).card / 2 := by decide
    rw [labelCount, bigCount]
    exact sizes i

theorem kernelsEx02D4SameImageIffSameRow (i j : Fin 10) :
    (kernelsEx02D4Subgroup i).map kernelsEx02D4π =
      (kernelsEx02D4Subgroup j).map kernelsEx02D4π ↔ kernelsEx02Row i = kernelsEx02Row j := by
  have different : ∀ a b : Fin 5, kernelsEx02D4ImageLabels a = kernelsEx02D4ImageLabels b → a = b := by decide
  rw [← SetLike.coe_set_eq, kernelsEx02D4ImageTable, kernelsEx02D4ImageTable]
  constructor
  · intro eq
    exact different _ _ (Finset.coe_injective (Set.image_injective.mpr kernelsEx02D4QuotientEnum.injective eq))
  · intro eq
    rw [eq]

theorem kernelsEx02D4AllQuotientSubgroups (L : Subgroup (KernelsExD4 ⧸ kernelsExD4N)) :
    ∃ r : Fin 5, L = (kernelsEx02D4Subgroup (kernelsEx02D4Largest r)).map kernelsEx02D4π := by
  let A := L.comap kernelsEx02D4π
  have onto := QuotientGroup.mk'_surjective kernelsExD4N
  have liftedImage : A.map kernelsEx02D4π = L :=
    Subgroup.map_comap_eq_self ((MonoidHom.range_eq_top.mpr onto).symm ▸ le_top)
  obtain ⟨i, hi, _⟩ := kernelsEx02AllTenD4Subgroups A
  refine ⟨kernelsEx02Row i, ?_⟩
  have sat : ((kernelsEx02D4Subgroup i).map kernelsEx02D4π).comap kernelsEx02D4π = A := by
    rw [← hi, liftedImage]
  rw [← kernelsEx02D4SaturationTable, sat, liftedImage]

theorem kernelsEx02D4QuotientIsKleinFour : IsKleinFour (KernelsExD4 ⧸ kernelsExD4N) := by
  refine ⟨?_, ?_⟩
  · exact (Nat.card_congr kernelsEx02D4QuotientEnum.symm).trans (Nat.card_fin 4)
  have square (q : KernelsExD4 ⧸ kernelsExD4N) : q ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective kernelsExD4N q
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    change a ^ 2 ∈ (kernelsExD4N : Set KernelsExD4)
    rw [kernelsExD4NCarrier]
    have tab : ∀ a : KernelsExD4, a ^ 2 ∈ kernelsExD4ZSet := by decide
    exact tab a
  have ne : kernelsEx02D4QuotientEnum 1 ≠ 1 := by
    intro eq
    apply (by decide : (1 : Fin 4) ≠ 0)
    apply kernelsEx02D4QuotientEnum.injective
    exact eq.trans (map_one kernelsEx02D4π).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ord : orderOf (kernelsEx02D4QuotientEnum 1) = 2 := orderOf_eq_prime (square _) ne
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr square)
    (ord ▸ Monoid.order_dvd_exponent (kernelsEx02D4QuotientEnum 1))

private abbrev KernelsExQ8 := QuaternionGroup 2
private def kernelsExQ8I : KernelsExQ8 := QuaternionGroup.a 1
private def kernelsExQ8J : KernelsExQ8 := QuaternionGroup.xa 0
private def kernelsExQ8K : KernelsExQ8 := kernelsExQ8I * kernelsExQ8J
private def kernelsExQ8Minus : KernelsExQ8 := QuaternionGroup.a 2
private def kernelsExQ8ZSet : Finset KernelsExQ8 := {1, kernelsExQ8Minus}
private abbrev kernelsExQ8Z := center KernelsExQ8
private def kernelsExQ8Rep : Fin 4 → KernelsExQ8 :=
  ![1, kernelsExQ8I, kernelsExQ8J, kernelsExQ8K]
private abbrev kernelsEx03π := QuotientGroup.mk' kernelsExQ8Z
private abbrev KernelsExQ8Quot := KernelsExQ8 ⧸ kernelsExQ8Z

private theorem kernelsExQ8ZCarrier : (kernelsExQ8Z : Set KernelsExQ8) = kernelsExQ8ZSet := by
  ext x
  have calcCenter : ∀ a : KernelsExQ8, (∀ b : KernelsExQ8, b * a = a * b) ↔ a ∈ kernelsExQ8ZSet := by decide
  exact mem_center_iff.trans (calcCenter x)

private noncomputable def kernelsEx03Q8QuotientEnum : Fin 4 ≃ KernelsExQ8Quot :=
  kernelsExQuotientRepresentatives kernelsExQ8Rep kernelsExQ8ZSet kernelsExQ8ZCarrier
    (by
      have inj : ∀ i j : Fin 4, kernelsExCoset kernelsExQ8ZSet (kernelsExQ8Rep i) =
        kernelsExCoset kernelsExQ8ZSet (kernelsExQ8Rep j) → i = j := by decide
      exact fun _ _ => inj _ _)
    (by decide)

theorem kernelsEx03Q8FourCosetsAndSquares :
    (∀ x : KernelsExQ8, kernelsExCoset kernelsExQ8ZSet x = {x, kernelsExQ8Minus * x}) ∧
    Nat.card KernelsExQ8Quot = 8 / 2 ∧
    (∀ q : KernelsExQ8Quot, q ^ 2 = 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [← Nat.card_congr kernelsEx03Q8QuotientEnum, Nat.card_fin]
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective kernelsExQ8Z q
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    have squares : ∀ x : KernelsExQ8, x ^ 2 ∈ kernelsExQ8ZSet := by decide
    change x ^ 2 ∈ (kernelsExQ8Z : Set KernelsExQ8)
    rw [kernelsExQ8ZCarrier]
    exact squares x

private abbrev kernelsEx03Q8Cyclic (i : Fin 4) :=
  zpowers (kernelsEx03π (kernelsExQ8Rep i))

/-- The list of order-two subgroups follows from Lagrange and choosing the nonidentity
    element of a subgroup of order two. -/
theorem kernelsEx03Q8QuotientSubgroups (L : Subgroup KernelsExQ8Quot) :
    L = ⊥ ∨ (∃ i : Fin 4, i ≠ 0 ∧ L = kernelsEx03Q8Cyclic i) ∨ L = ⊤ := by
  have total : Nat.card KernelsExQ8Quot = 4 := kernelsEx03Q8FourCosetsAndSquares.2.1
  have sizes : ∀ i : Fin 5, i.val ∣ 4 → i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by decide
  have divides := L.card_subgroup_dvd_card
  rw [total] at divides
  have bound : Nat.card L < 5 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) divides)
  rcases sizes ⟨Nat.card L, bound⟩ divides with one | two | four
  · exact Or.inl (L.eq_bot_iff_card.mpr one)
  · change Nat.card L = 2 at two
    have nt : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, aNe⟩ := exists_ne (1 : L)
    have nonid : (a : KernelsExQ8Quot) ≠ 1 := fun eq => aNe (Subtype.ext eq)
    obtain ⟨i, hi⟩ := kernelsEx03Q8QuotientEnum.surjective a.val
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have horder : orderOf (a : KernelsExQ8Quot) = 2 :=
      orderOf_eq_prime (kernelsEx03Q8FourCosetsAndSquares.2.2 _) nonid
    have subEq : zpowers (a : KernelsExQ8Quot) = L := by
      apply eq_of_le_of_card_ge (zpowers_le_of_mem a.property)
      rw [Nat.card_zpowers, horder, two]
    have proofI : i ≠ 0 := by
      rintro rfl
      exact nonid (hi.symm.trans (map_one kernelsEx03π))
    exact Or.inr (Or.inl ⟨i, proofI, subEq.symm.trans (congrArg zpowers hi.symm)⟩)
  · change Nat.card L = 4 at four
    exact Or.inr (Or.inr ((Subgroup.card_eq_iff_eq_top L).mp (four.trans total.symm)))

theorem kernelsEx03Q8QuotientOrderTwoCarrier (i : Fin 4) (hi : i ≠ 0) :
    (kernelsEx03Q8Cyclic i : Set KernelsExQ8Quot) =
      {1, kernelsEx03π (kernelsExQ8Rep i)} := by
  have nonid : kernelsEx03π (kernelsExQ8Rep i) ≠ 1 := by
    intro eq
    apply hi
    apply kernelsEx03Q8QuotientEnum.injective
    exact eq.trans (map_one kernelsEx03π).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ord : orderOf (kernelsEx03π (kernelsExQ8Rep i)) = 2 :=
    orderOf_eq_prime (kernelsEx03Q8FourCosetsAndSquares.2.2 _) nonid
  classical
  ext y
  rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, ord]
  constructor
  · intro hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have small : j < 2 := Finset.mem_range.mp hj
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, by decide, by simp⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, by simp⟩

theorem kernelsEx03Q8PreimageUnion (i : Fin 4) (hi : i ≠ 0) :
    ((kernelsEx03Q8Cyclic i).comap kernelsEx03π : Set KernelsExQ8) =
      (kernelsExQ8Z : Set KernelsExQ8) ∪ kernelsExCoset kernelsExQ8ZSet (kernelsExQ8Rep i) := by
  change kernelsEx03π ⁻¹' (kernelsEx03Q8Cyclic i : Set KernelsExQ8Quot) = _
  rw [kernelsEx03Q8QuotientOrderTwoCarrier i hi]
  ext x
  change (kernelsEx03π x = 1 ∨ kernelsEx03π x = kernelsEx03π (kernelsExQ8Rep i)) ↔ _
  have cell : kernelsEx03π x = kernelsEx03π (kernelsExQ8Rep i) ↔
      x ∈ (kernelsExCoset kernelsExQ8ZSet (kernelsExQ8Rep i) : Set KernelsExQ8) :=
    Set.ext_iff.mp
      (kernelsExLiftedCosetCell kernelsExQ8ZSet kernelsExQ8ZCarrier (kernelsExQ8Rep i)) x
  exact or_congr (QuotientGroup.eq_one_iff _) cell

theorem kernelsEx03Q8PreimageOfPair (i : Fin 4) (hi : i ≠ 0) :
    (kernelsEx03Q8Cyclic i).comap kernelsEx03π = zpowers (kernelsExQ8Rep i) := by
  apply SetLike.coe_injective
  rw [kernelsEx03Q8PreimageUnion i hi, kernelsExQ8ZCarrier]
  have fourth : ∀ i : Fin 4, i ≠ 0 → (kernelsExQ8Rep i) ^ 4 = 1 := by decide
  have isMinus : ∀ i : Fin 4, i ≠ 0 → (kernelsExQ8Rep i) ^ 2 = kernelsExQ8Minus := by decide
  have minusNe : kernelsExQ8Minus ≠ (1 : KernelsExQ8) := by decide
  have divides : orderOf (kernelsExQ8Rep i) ∣ 4 := orderOf_dvd_of_pow_eq_one (fourth i hi)
  have noTwo : ¬ orderOf (kernelsExQ8Rep i) ∣ 2 := by
    intro dvd
    exact minusNe ((isMinus i hi).symm.trans (orderOf_dvd_iff_pow_eq_one.mp dvd))
  have options : ∀ j : Fin 5, j.val ∣ 4 → ¬ j.val ∣ 2 → j.val = 4 := by decide
  have size : orderOf (kernelsExQ8Rep i) = 4 :=
    options ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) divides)⟩ divides noTwo
  have table : ∀ i : Fin 4, i ≠ 0 →
      kernelsExQ8ZSet ∪ kernelsExCoset kernelsExQ8ZSet (kernelsExQ8Rep i) =
        (Finset.range 4).image ((kernelsExQ8Rep i) ^ ·) := by decide
  ext x
  rw [← Finset.coe_union, table i hi]
  change x ∈ (Finset.range 4).image ((kernelsExQ8Rep i) ^ ·) ↔ x ∈ zpowers (kernelsExQ8Rep i)
  rw [mem_zpowers_iff_mem_range_orderOf, size]

theorem kernelsEx03Q8AbelianBySignOfProducts (x y : KernelsExQ8Quot) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective kernelsExQ8Z x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective kernelsExQ8Z y
  have sign : ∀ a b : KernelsExQ8, b * a = a * b ∨ b * a = kernelsExQ8Minus * (a * b) := by decide
  rw [← map_mul, ← map_mul]
  rcases sign a b with equal | negative
  · rw [equal]
  · have minusMem : kernelsExQ8Minus ∈ kernelsExQ8Z := by
      change kernelsExQ8Minus ∈ (kernelsExQ8Z : Set KernelsExQ8)
      rw [kernelsExQ8ZCarrier]
      decide
    have zero := (QuotientGroup.eq_one_iff (G := KernelsExQ8) kernelsExQ8Minus).mpr minusMem
    rw [negative]
    calc
      kernelsEx03π (a * b) = 1 * kernelsEx03π (a * b) := (one_mul _).symm
      _ = kernelsEx03π kernelsExQ8Minus * kernelsEx03π (a * b) :=
        congrArg (· * kernelsEx03π (a * b)) zero.symm
      _ = kernelsEx03π (kernelsExQ8Minus * (a * b)) := (map_mul kernelsEx03π _ _).symm

theorem kernelsEx03Q8AllPulledBackNormal (L : Subgroup KernelsExQ8Quot) :
    (L.comap kernelsEx03π).Normal := by
  have abelianNormal : L.Normal := ⟨fun x hx g => by
    rwa [kernelsEx03Q8AbelianBySignOfProducts g x, mul_assoc, mul_inv_cancel, mul_one]⟩
  exact abelianNormal.comap _

theorem kernelsEx03Q8AllSixSubgroups (A : Subgroup KernelsExQ8) :
    (A = ⊥ ∨ A = kernelsExQ8Z ∨ A = zpowers kernelsExQ8I ∨
      A = zpowers kernelsExQ8J ∨ A = zpowers kernelsExQ8K ∨ A = ⊤) ∧ A.Normal := by
  by_cases bottom : A = ⊥
  · exact ⟨Or.inl bottom, bottom.symm ▸ inferInstanceAs ((⊥ : Subgroup KernelsExQ8).Normal)⟩
  have eight : Nat.card KernelsExQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have dvd := A.card_subgroup_dvd_card
  rw [eight] at dvd
  have big : Nat.card A < 9 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)
  have evenCases : ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 1 → 2 ∣ i.val := by decide
  have even := evenCases ⟨Nat.card A, big⟩ dvd (fun one => bottom (A.eq_bot_iff_card.mpr one))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ord⟩ := exists_prime_orderOf_dvd_card' 2 even
  have orderA : orderOf (a.val : KernelsExQ8) = 2 := (Subgroup.orderOf_coe a).trans ord
  have square := orderOf_dvd_iff_pow_eq_one.mp (show orderOf a.val ∣ 2 by rw [orderA])
  have nonId : a.val ≠ 1 := by
    intro eq
    rw [eq, orderOf_one] at orderA
    contradiction
  have unique : ∀ x : KernelsExQ8, x ^ 2 = 1 → x ≠ 1 → x = kernelsExQ8Minus := by decide
  have minus : kernelsExQ8Minus ∈ A := unique a.val square nonId ▸ a.property
  have included : kernelsExQ8Z ≤ A := by
    intro x hx
    change x ∈ (kernelsExQ8Z : Set KernelsExQ8) at hx
    rw [kernelsExQ8ZCarrier] at hx
    have oneOr : x = 1 ∨ x = kernelsExQ8Minus := by simpa [kernelsExQ8ZSet] using hx
    rcases oneOr with rfl | rfl
    · exact A.one_mem
    · exact minus
  let L := A.map kernelsEx03π
  have liftEq : L.comap kernelsEx03π = A := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr included]
  refine ⟨?_, liftEq ▸ kernelsEx03Q8AllPulledBackNormal L⟩
  rcases kernelsEx03Q8QuotientSubgroups L with bot | pair | top
  · right; left
    rw [← liftEq, bot, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · obtain ⟨i, hi, pairEq⟩ := pair
    rw [pairEq, kernelsEx03Q8PreimageOfPair i hi] at liftEq
    fin_cases i
    · exact False.elim (hi rfl)
    · exact Or.inr (Or.inr (Or.inl liftEq.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl liftEq.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl liftEq.symm))))
  · right; right; right; right; right
    rw [← liftEq, top, Subgroup.comap_top]

theorem kernelsEx03Q8PullbackBottomTop :
    (⊥ : Subgroup KernelsExQ8Quot).comap kernelsEx03π = kernelsExQ8Z ∧
    (⊤ : Subgroup KernelsExQ8Quot).comap kernelsEx03π = ⊤ := by
  exact ⟨(MonoidHom.comap_bot _).trans (QuotientGroup.ker_mk' _), Subgroup.comap_top _⟩

private def kernelsEx03Q8SubgroupTable : Fin 6 → Subgroup KernelsExQ8 :=
  ![⊥, kernelsExQ8Z, zpowers kernelsExQ8I, zpowers kernelsExQ8J, zpowers kernelsExQ8K, ⊤]

private def kernelsEx03Q8CarrierTable : Fin 6 → Finset KernelsExQ8 :=
  ![{1}, kernelsExQ8ZSet, {1, kernelsExQ8Minus, kernelsExQ8I, kernelsExQ8Minus * kernelsExQ8I},
    {1, kernelsExQ8Minus, kernelsExQ8J, kernelsExQ8Minus * kernelsExQ8J},
    {1, kernelsExQ8Minus, kernelsExQ8K, kernelsExQ8Minus * kernelsExQ8K}, Finset.univ]

theorem kernelsEx03Q8SubgroupCarriers (i : Fin 6) :
    (kernelsEx03Q8SubgroupTable i : Set KernelsExQ8) = kernelsEx03Q8CarrierTable i := by
  have pairs (i : Fin 4) (hi : i ≠ 0) :
      (zpowers (kernelsExQ8Rep i) : Set KernelsExQ8) =
        (kernelsExQ8ZSet ∪ {kernelsExQ8Rep i, kernelsExQ8Minus * kernelsExQ8Rep i} :
          Finset KernelsExQ8) := by
    rw [← kernelsEx03Q8PreimageOfPair i hi, kernelsEx03Q8PreimageUnion i hi,
      kernelsExQ8ZCarrier, kernelsEx03Q8FourCosetsAndSquares.1, Finset.coe_union]
  have iTable : kernelsExQ8ZSet ∪ {kernelsExQ8I, kernelsExQ8Minus * kernelsExQ8I} =
      kernelsEx03Q8CarrierTable 2 := by decide
  have jTable : kernelsExQ8ZSet ∪ {kernelsExQ8J, kernelsExQ8Minus * kernelsExQ8J} =
      kernelsEx03Q8CarrierTable 3 := by decide
  have kTable : kernelsExQ8ZSet ∪ {kernelsExQ8K, kernelsExQ8Minus * kernelsExQ8K} =
      kernelsEx03Q8CarrierTable 4 := by decide
  fin_cases i
  · change (↑(⊥ : Subgroup KernelsExQ8) : Set KernelsExQ8) = ↑({1} : Finset KernelsExQ8)
    simp
  · exact kernelsExQ8ZCarrier
  · exact (pairs 1 (by decide)).trans (congrArg (fun S : Finset KernelsExQ8 => (S : Set KernelsExQ8)) iTable)
  · exact (pairs 2 (by decide)).trans (congrArg (fun S : Finset KernelsExQ8 => (S : Set KernelsExQ8)) jTable)
  · exact (pairs 3 (by decide)).trans (congrArg (fun S : Finset KernelsExQ8 => (S : Set KernelsExQ8)) kTable)
  · exact Subgroup.coe_top.trans Finset.coe_univ.symm

theorem kernelsEx03Q8ExactlySix : Nat.card (Subgroup KernelsExQ8) = 6 := by
  have different : ∀ i j : Fin 6, kernelsEx03Q8CarrierTable i = kernelsEx03Q8CarrierTable j → i = j := by decide
  have injective : Function.Injective kernelsEx03Q8SubgroupTable := by
    intro i j eq
    apply different
    apply Finset.coe_injective
    rw [← kernelsEx03Q8SubgroupCarriers, ← kernelsEx03Q8SubgroupCarriers, eq]
  have onto : Function.Surjective kernelsEx03Q8SubgroupTable := by
    intro A
    rcases (kernelsEx03Q8AllSixSubgroups A).1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  calc
    Nat.card (Subgroup KernelsExQ8) = Nat.card (Fin 6) :=
      Nat.card_congr (Equiv.ofBijective _ ⟨injective, onto⟩).symm
    _ = 6 := Nat.card_fin 6

end KernelsProjectionsExercises02And03
section KernelsProjectionsExercises04To07

open scoped Pointwise
open MulOpposite

variable {G H : Type*} [Group G] [Group H]

/-- Exercise 4 proves the omitted inverse formula and then gives both coset inclusions. -/
theorem kernelsEx04InverseByCancellation (f : G → H)
    (mulPreserved : ∀ a b, f (a * b) = f a * f b) :
    f 1 = 1 ∧ ∀ g, f g⁻¹ = (f g)⁻¹ := by
  have square : f 1 = f 1 * f 1 := by simpa only [one_mul] using mulPreserved 1 1
  have one : f 1 = 1 := by
    have canceled := congrArg (fun x => (f 1)⁻¹ * x) square
    simpa only [inv_mul_cancel, ← mul_assoc, one_mul] using canceled.symm
  refine ⟨one, fun g => ?_⟩
  have inverse : f g * f g⁻¹ = 1 := by
    rw [← mulPreserved, mul_inv_cancel, one]
  have canceled := congrArg (fun x => (f g)⁻¹ * x) inverse
  simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one] using canceled

theorem kernelsEx04KernelCosetsByInverse (f : G →* H) :
    ∀ g : G, g • (f.ker : Set G) = op g • (f.ker : Set G) := by
  have inverse := (kernelsEx04InverseByCancellation f f.map_mul).2
  have conjugate (g k : G) (hk : k ∈ f.ker) : g * k * g⁻¹ ∈ f.ker := by
    change f (g * k * g⁻¹) = 1
    change f k = 1 at hk
    calc
      f (g * k * g⁻¹) = f g * f k * f g⁻¹ := by rw [map_mul, map_mul]
      _ = f g * f g⁻¹ := by rw [hk, mul_one]
      _ = f g * (f g)⁻¹ := by rw [inverse]
      _ = 1 := mul_inv_cancel _
  intro g
  ext x
  rw [mem_leftCoset_iff, mem_rightCoset_iff]
  change g⁻¹ * x ∈ f.ker ↔ x * g⁻¹ ∈ f.ker
  constructor
  · intro hx
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using conjugate g (g⁻¹ * x) hx
  · intro hx
    simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
      conjugate g⁻¹ (x * g⁻¹) hx

theorem kernelsEx04KernelNormalByBothCosets (f : G →* H) : f.ker.Normal :=
  (normal_iff_eq_cosets f.ker).mpr (kernelsEx04KernelCosetsByInverse f)

/-- Exercise 5 uses lines F, A, B, C, D, E in that order. -/
def kernelsEx05PreimageBySubgroupTest (f : G →* H) (L : Subgroup H) :
    {P : Subgroup G // (P : Set G) = f ⁻¹' (L : Set H) ∧ f.ker ≤ P} := by
  have F : (f.ker : Set G) ⊆ f ⁻¹' (L : Set H) := by
    intro k hk
    change f k = 1 at hk
    change f k ∈ L
    rw [hk]
    exact L.one_mem
  have A : (1 : G) ∈ f ⁻¹' (L : Set H) := F f.ker.one_mem
  have C : ∀ x y : G, x ∈ f ⁻¹' (L : Set H) → y ∈ f ⁻¹' (L : Set H) → x * y ∈ f ⁻¹' (L : Set H) := by
    intro x y hx hy
    change f (x * y) ∈ L
    rw [map_mul]
    exact L.mul_mem hx hy
  have D : ∀ x ∈ f ⁻¹' (L : Set H), x⁻¹ ∈ f ⁻¹' (L : Set H) := by
    intro x hx
    change f x⁻¹ ∈ L
    rw [map_inv]
    exact L.inv_mem hx
  let P : Subgroup G :=
    { carrier := f ⁻¹' (L : Set H)
      one_mem' := A
      mul_mem' := fun {x y} hx hy => C x y hx hy
      inv_mem' := fun {x} hx => D x hx }
  exact ⟨P, ⟨rfl, F⟩⟩

private abbrev KernelsExS3 := Equiv.Perm (Fin 3)
private def kernelsExS3Transposition : KernelsExS3 := Equiv.swap 0 1
private def kernelsExS3OtherTransposition : KernelsExS3 := Equiv.swap 0 2
private def kernelsExS3Cycle : KernelsExS3 := kernelsExS3Transposition * Equiv.swap 1 2

/-- Exercise 6 tests the sign of the indicated 3-cycle and transposition. -/
theorem kernelsEx06SignComplementWitness :
    let sign := (Equiv.Perm.sign : KernelsExS3 → ℤˣ)
    sign '' ({1} : Set KernelsExS3)ᶜ = {1, -1} ∧
      (sign '' ({1} : Set KernelsExS3))ᶜ = {-1} := by
  dsimp only
  have threeSign : Equiv.Perm.sign kernelsExS3Cycle = 1 := by
    rw [kernelsExS3Cycle, Equiv.Perm.sign_mul, kernelsExS3Transposition,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), neg_mul_neg, one_mul]
  have twoSign : Equiv.Perm.sign kernelsExS3Transposition = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have both (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u
  constructor
  · ext u
    constructor
    · intro _
      exact both u
    · rintro (eq | eq)
      · exact ⟨kernelsExS3Cycle, by decide, threeSign.trans eq.symm⟩
      · exact ⟨kernelsExS3Transposition, by decide, twoSign.trans eq.symm⟩
  · ext u
    have onlyOne : (Equiv.Perm.sign : KernelsExS3 → ℤˣ) '' ({1} : Set KernelsExS3) = {1} := by simp
    rw [onlyOne]
    rcases both u with rfl | rfl <;> decide

theorem kernelsEx06ComplementImageSubsetIffInjective {S T : Type*} (f : S → T) :
    (∀ X : Set S, f '' Xᶜ ⊆ (f '' X)ᶜ) ↔ Function.Injective f := by
  constructor
  · intro incl s t same
    by_contra diff
    have tOutside : t ∈ ({s} : Set S)ᶜ := Ne.symm diff
    have out := incl {s} (show f t ∈ f '' ({s} : Set S)ᶜ from ⟨t, tOutside, rfl⟩)
    exact out ⟨s, rfl, same⟩
  · intro inj X z
    rintro ⟨s, hs, rfl⟩ ⟨x, hx, same⟩
    exact hs (inj same ▸ hx)

theorem kernelsEx06ComplementImageSupersetIffSurjective {S T : Type*} (f : S → T) :
    (∀ X : Set S, (f '' X)ᶜ ⊆ f '' Xᶜ) ↔ Function.Surjective f := by
  constructor
  · intro incl t
    by_contra noPreimage
    have out : t ∈ (f '' (Set.univ : Set S))ᶜ := fun ⟨s, _, same⟩ => noPreimage ⟨s, same⟩
    obtain ⟨s, hs, _⟩ := incl Set.univ out
    exact hs (Set.mem_univ s)
  · intro onto X t ht
    obtain ⟨s, rfl⟩ := onto t
    exact ⟨s, fun inX => ht ⟨s, inX, rfl⟩, rfl⟩

theorem kernelsEx06ComplementEqualityIffBijective {S T : Type*} (f : S → T) :
    (∀ X : Set S, f '' Xᶜ = (f '' X)ᶜ) ↔ Function.Bijective f := by
  constructor
  · intro eq
    exact ⟨(kernelsEx06ComplementImageSubsetIffInjective f).mp fun X => (eq X).subset,
      (kernelsEx06ComplementImageSupersetIffSurjective f).mp fun X => (eq X).symm.subset⟩
  · rintro ⟨inj, onto⟩ X
    exact Set.Subset.antisymm ((kernelsEx06ComplementImageSubsetIffInjective f).mpr inj X)
      ((kernelsEx06ComplementImageSupersetIffSurjective f).mpr onto X)

theorem kernelsEx06PreimageComplement {S T : Type*} (f : S → T) (Y : Set T) :
    f ⁻¹' Yᶜ = (f ⁻¹' Y)ᶜ := rfl

/-- Exercise 7 uses the inclusion of the subgroup generated by (1 2) and the target
    subgroup generated by (1 3). The two generators have order two. -/
private theorem kernelsEx07OrderTwoCarrier {T : Type*} [Group T] {a : T}
    (square : a ^ 2 = 1) (diff : a ≠ 1) :
    (Subgroup.zpowers a : Set T) = {1, a} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf a = 2 := orderOf_eq_prime square diff
  have finite : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, square⟩
  ext x
  rw [SetLike.mem_coe, finite.mem_zpowers_iff_mem_range_orderOf, order]
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have small : k < 2 := Finset.mem_range.mp hk
    have values : k = 0 ∨ k = 1 := by omega
    rcases values with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, by decide, by simp⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, by simp⟩

theorem kernelsEx07InclusionWitness :
    let A := Subgroup.zpowers kernelsExS3Transposition
    let L := Subgroup.zpowers kernelsExS3OtherTransposition
    (A.subtype ⁻¹' (L : Set KernelsExS3)) = ({1} : Set A) ∧
    A.subtype '' (A.subtype ⁻¹' (L : Set KernelsExS3)) = {1} ∧
    A.subtype '' (A.subtype ⁻¹' (L : Set KernelsExS3)) ≠ (L : Set KernelsExS3) := by
  dsimp only
  let A := Subgroup.zpowers kernelsExS3Transposition
  let L := Subgroup.zpowers kernelsExS3OtherTransposition
  have ac : (A : Set KernelsExS3) = {1, kernelsExS3Transposition} :=
    kernelsEx07OrderTwoCarrier (by decide) (by decide)
  have lc : (L : Set KernelsExS3) = {1, kernelsExS3OtherTransposition} :=
    kernelsEx07OrderTwoCarrier (by decide) (by decide)
  have pre : (A.subtype ⁻¹' (L : Set KernelsExS3)) = ({1} : Set A) := by
    ext x
    change x.val ∈ (L : Set KernelsExS3) ↔ x = 1
    rw [lc]
    have xa := x.property
    change x.val ∈ (A : Set KernelsExS3) at xa
    rw [ac] at xa
    constructor
    · rintro (one | other)
      · exact Subtype.ext one
      · rw [other] at xa
        exact False.elim ((by decide : kernelsExS3OtherTransposition ∉
          ({1, kernelsExS3Transposition} : Set KernelsExS3)) xa)
    · rintro rfl
      exact Or.inl rfl
  change _ ∧ ((A.subtype : A → KernelsExS3) '' _) = _ ∧ _
  refine ⟨pre, ?_, ?_⟩
  · rw [pre, Set.image_singleton, map_one]
  · rw [pre, Set.image_singleton, map_one, lc]
    intro eq
    have mem : kernelsExS3OtherTransposition ∈ ({1, kernelsExS3OtherTransposition} : Set KernelsExS3) :=
      Or.inr rfl
    rw [← eq] at mem
    exact (by decide : kernelsExS3OtherTransposition ≠ 1) mem

theorem kernelsEx07CorrectedFormula {S T : Type*} (f : S → T) (L : Set T) :
    f '' (f ⁻¹' L) = L ∩ Set.range f := by
  ext y
  constructor
  · rintro ⟨x, mx, rfl⟩
    exact ⟨mx, ⟨x, rfl⟩⟩
  · rintro ⟨hy, ⟨x, rfl⟩⟩
    exact ⟨x, hy, rfl⟩

theorem kernelsEx07SurjectiveCase {S T : Type*} (f : S → T) (L : Set T)
    (onto : Function.Surjective f) : f '' (f ⁻¹' L) = L := by
  rw [kernelsEx07CorrectedFormula, Set.range_eq_univ.mpr onto, Set.inter_univ]

end KernelsProjectionsExercises04To07

end

section

open Subgroup

private abbrev KernelsS3 := Equiv.Perm (Fin 3)
private abbrev kernelsS3t : KernelsS3 := Equiv.swap 0 1
private abbrev kernelsS3u : KernelsS3 := Equiv.swap 0 2
private abbrev kernelsS3v : KernelsS3 := Equiv.swap 1 2
private abbrev KernelsD4 := DihedralGroup 4
private abbrev kernelsD4r : KernelsD4 := DihedralGroup.r 1
private abbrev kernelsD4s : KernelsD4 := DihedralGroup.sr 0

private def kernelsByFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (u : 1 ∈ S) (s : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S) : Subgroup G :=
  ofDiv S ⟨1,u⟩ s

private def kernelsS3SmallSet : Finset KernelsS3 := {1,kernelsS3t}
private def kernelsS3Small : Subgroup KernelsS3 := kernelsByFinset kernelsS3SmallSet (by decide) (by decide)

private def kernelsSignIntoS3 : ℤˣ →* KernelsS3 where
  toFun x := if x=1 then 1 else kernelsS3t
  map_one' := by simp
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;> decide

private def kernelsS3SignEndo : KernelsS3 →* KernelsS3 :=
  kernelsSignIntoS3.comp Equiv.Perm.sign

private theorem kernelsS3SmallNotNormal : ¬ kernelsS3Small.Normal := by
  intro normal
  have move := normal.conj_mem kernelsS3t (by decide : kernelsS3t ∈ kernelsS3SmallSet) kernelsS3u
  have eq : kernelsS3u*kernelsS3t*kernelsS3u⁻¹ = kernelsS3v := by decide
  rw [eq] at move
  exact (by decide : kernelsS3v ∉ kernelsS3SmallSet) move

theorem kernelsExercise08SignEndomorphism :
    (⊤ : Subgroup KernelsS3).Normal ∧ (⊤ : Subgroup KernelsS3).map kernelsS3SignEndo = kernelsS3Small ∧
    ¬ kernelsS3Small.Normal ∧ kernelsS3u ∉ kernelsS3SignEndo.range := by
  have image : kernelsS3SignEndo.range = kernelsS3Small := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change ((if Equiv.Perm.sign y = 1 then 1 else kernelsS3t) : KernelsS3) ∈ kernelsS3SmallSet
      split <;> decide
    · intro hx
      change x ∈ kernelsS3SmallSet at hx
      simp only [kernelsS3SmallSet,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨1,map_one _⟩
      · exact ⟨kernelsS3t,by decide⟩
  refine ⟨inferInstance,(Subgroup.map_top _).trans image,kernelsS3SmallNotNormal,?_⟩
  rw [image]
  exact (by decide : kernelsS3u ∉ kernelsS3SmallSet)

private def kernelsD4KleinSet : Finset KernelsD4 := {1,kernelsD4r^2,kernelsD4s,kernelsD4r^2*kernelsD4s}
private def kernelsD4ReflectionSet : Finset KernelsD4 := {1,kernelsD4s}
private def kernelsD4Klein : Subgroup KernelsD4 := kernelsByFinset kernelsD4KleinSet (by decide) (by decide)
private def kernelsD4Reflection : Subgroup KernelsD4 := kernelsByFinset kernelsD4ReflectionSet (by decide) (by decide)

private theorem kernelsD4ReflectionInKlein : kernelsD4Reflection ≤ kernelsD4Klein :=
  (by decide : kernelsD4ReflectionSet ⊆ kernelsD4KleinSet)

theorem kernelsExercise08D4Inclusion :
    let V := kernelsD4Klein
    let N := kernelsD4Reflection.subgroupOf V
    let f := V.subtype
    V.index = 2 ∧ N.Normal ∧ f.range.Normal ∧ N.map f = kernelsD4Reflection ∧
      ¬ (N.map f).Normal ∧ kernelsD4r ∉ f.range := by
  dsimp only
  have c : Nat.card kernelsD4Klein = 4 := (Nat.card_eq_finsetCard kernelsD4KleinSet).trans (by decide)
  have size : Nat.card KernelsD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have idx := kernelsD4Klein.index_mul_card
  rw [size,c] at idx
  have two : kernelsD4Klein.index = 2 := by omega
  have normalV := normal_of_index_eq_two two
  have commV (x y : kernelsD4Klein) : x*y=y*x := Subtype.ext
    ((by decide : ∀ x ∈ kernelsD4KleinSet, ∀ y ∈ kernelsD4KleinSet, x*y=y*x) x.val x.property y.val y.property)
  have normalN : (kernelsD4Reflection.subgroupOf kernelsD4Klein).Normal := by
    constructor
    intro x h g
    rwa [commV g x,mul_assoc,mul_inv_cancel,mul_one]
  have range : kernelsD4Klein.subtype.range = kernelsD4Klein := kernelsD4Klein.range_subtype
  have image : (kernelsD4Reflection.subgroupOf kernelsD4Klein).map kernelsD4Klein.subtype = kernelsD4Reflection := by
    ext x
    exact ⟨fun ⟨y,hy,h⟩ => h ▸ hy,
      fun hx => ⟨⟨x,kernelsD4ReflectionInKlein hx⟩,hx,rfl⟩⟩
  have notNormal : ¬ kernelsD4Reflection.Normal := by
    intro normal
    have move := normal.conj_mem kernelsD4s (by decide : kernelsD4s ∈ kernelsD4ReflectionSet) kernelsD4r
    have eq : kernelsD4r*kernelsD4s*kernelsD4r⁻¹ = kernelsD4r^2*kernelsD4s := by decide
    rw [eq] at move
    exact (by decide : kernelsD4r^2*kernelsD4s ∉ kernelsD4ReflectionSet) move
  rw [range,image]
  exact ⟨two,normalN,normalV,rfl,notNormal,(by decide : kernelsD4r ∉ kernelsD4KleinSet)⟩

theorem kernelsExercise08SurjectionPreservesNormality {G H : Type*} [Group G] [Group H]
    (f : G →* H) (N : Subgroup G) (normal : N.Normal) (onto : Function.Surjective f) :
    (N.map f).Normal :=
  normalImageUnderSurjection f N normal onto

theorem kernelsExercise10SignCounterexample :
    Equiv.Perm.sign.ker = alternatingGroup (Fin 3) ∧
    kernelsS3Small.map Equiv.Perm.sign = ⊤ ∧ (kernelsS3Small.map Equiv.Perm.sign).Normal ∧
    ¬ (Equiv.Perm.sign.ker ≤ kernelsS3Small) ∧ ¬ kernelsS3Small.Normal := by
  have signTop : kernelsS3Small.map Equiv.Perm.sign = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact ⟨1,kernelsS3Small.one_mem,map_one _⟩
    · exact ⟨kernelsS3t,(by decide : kernelsS3t ∈ kernelsS3SmallSet),by decide⟩
  refine ⟨rfl,signTop,signTop ▸ (inferInstance : (⊤ : Subgroup ℤˣ).Normal),?_,kernelsS3SmallNotNormal⟩
  intro h
  let rho : KernelsS3 := kernelsS3t*kernelsS3u
  have even : rho ∈ Equiv.Perm.sign.ker := by
    change Equiv.Perm.sign rho = 1
    decide
  exact (by decide : rho ∉ kernelsS3SmallSet) (h even)

end

section

open Subgroup

section NormalizerExercise

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.kernels-and-projections.09
theorem normalizerPullbackInclusion (f : G →* H) (L : Subgroup H) :
    (normalizer L).comap f ≤ normalizer (L.comap f) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg x hx
  change f g ∈ normalizer L at hg
  change f x ∈ L at hx
  change f (g*x*g⁻¹) ∈ L
  rw [map_mul, map_mul, map_inv]
  exact (Subgroup.mem_set_normalizer_iff.mp hg (f x)).mp hx

theorem normalityOfPullbackByNormalizers (f : G →* H) (L : Subgroup H) (hL : L.Normal) :
    (L.comap f).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  have nL : normalizer (L : Set H) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hL
  simpa only [nL, Subgroup.comap_top] using normalizerPullbackInclusion f L

theorem normalizerPullbackEquality (f : G →* H) (L : Subgroup H)
    (surj : Function.Surjective f) :
    (normalizer L).comap f = normalizer (L.comap f) := by
  apply le_antisymm (normalizerPullbackInclusion f L)
  intro g hg
  change f g ∈ normalizer L
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  have liftImage : f '' ((L.comap f : Subgroup G) : Set G) = L := by
    change f '' (f ⁻¹' (L : Set H)) = L
    rw [imagePreimageByElements, Set.range_eq_univ.mpr surj, Set.inter_univ]
  have liftConj := Subgroup.mem_normalizer_iff_conj_image_eq.mp hg
  calc
    MulAut.conj (f g) '' (L : Set H) =
        f '' (MulAut.conj g '' ((L.comap f : Subgroup G) : Set G)) := by
      rw [← liftImage, Set.image_image, Set.image_image]
      apply congrArg (fun fn : G → H => fn '' ((L.comap f : Subgroup G) : Set G))
      funext x
      simp only [MulAut.conj_apply, map_mul, map_inv]
    _ = L := by rw [liftConj, liftImage]

private abbrev ThreePermutations := Equiv.Perm (Fin 3)

private def swapGroup (t : ThreePermutations) (square : t * t = 1) :
    Subgroup ThreePermutations where
  carrier := {x | x = 1 ∨ x = t}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl square
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right square)

private theorem swapGroupSize (t : ThreePermutations) (square : t * t = 1) (neq : t ≠ 1) :
    Nat.card (swapGroup t square) = 2 := by
  let e : Bool ≃ swapGroup t square := Equiv.ofBijective
    (fun b => if b then ⟨t,Or.inr rfl⟩ else ⟨1,Or.inl rfl⟩) (by
      constructor
      · intro a b eq
        cases a <;> cases b <;> try rfl
        · exact (neq (congrArg Subtype.val eq).symm).elim
        · exact (neq (congrArg Subtype.val eq)).elim
      · rintro ⟨x, (rfl | rfl)⟩
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private def inclSwap := swapGroup (Equiv.swap 0 1) (by decide)
private def otherSwap := swapGroup (Equiv.swap 0 2) (by decide)

theorem exerciseNineOtherSwapNormalizer : normalizer (otherSwap : Set ThreePermutations) = otherSwap := by
  have subset : otherSwap ≤ normalizer (otherSwap : Set ThreePermutations) := Subgroup.le_normalizer
  have notAll : normalizer (otherSwap : Set ThreePermutations) ≠ ⊤ := by
    intro eq
    have hg : Equiv.swap (0 : Fin 3) 1 ∈ normalizer (otherSwap : Set ThreePermutations) := by rw [eq]; trivial
    have ht : Equiv.swap (0 : Fin 3) 2 ∈ otherSwap := Or.inr rfl
    have moves := (Subgroup.mem_set_normalizer_iff.mp hg _).mp ht
    change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ = 1 ∨
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ = Equiv.swap 0 2 at moves
    exact (by decide : ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ = 1 ∨
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ = Equiv.swap 0 2)) moves
  have total : Nat.card ThreePermutations = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have subgroupCard : Nat.card otherSwap = 2 := swapGroupSize _ _ (by decide)
  have dvd₁ : 2 ∣ Nat.card (normalizer (otherSwap : Set ThreePermutations)) := by
    rw [← subgroupCard]
    exact Subgroup.card_dvd_of_le subset
  have dvd₂ : Nat.card (normalizer (otherSwap : Set ThreePermutations)) ∣ 6 := by
    rw [← total]
    exact (normalizer (otherSwap : Set ThreePermutations)).card_subgroup_dvd_card
  have size : Nat.card (normalizer (otherSwap : Set ThreePermutations)) = 2 := by
    have notSix : Nat.card (normalizer (otherSwap : Set ThreePermutations)) ≠ 6 :=
      fun h => notAll (Subgroup.eq_top_of_card_eq _ (h.trans total.symm))
    have range : Nat.card (normalizer (otherSwap : Set ThreePermutations)) ≤ 6 :=
      Nat.le_of_dvd (by decide) dvd₂
    interval_cases n : Nat.card (normalizer (otherSwap : Set ThreePermutations)) <;>
      first | rfl | contradiction
  exact (Subgroup.eq_of_le_of_card_ge subset (by rw [size, subgroupCard])).symm

theorem exerciseNineStrictNormalizerPullback :
    (normalizer (otherSwap : Set ThreePermutations)).comap inclSwap.subtype < normalizer (otherSwap.comap inclSwap.subtype) := by
  have bot : otherSwap.comap inclSwap.subtype = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro ⟨x, hx⟩ hy
    change x = 1 ∨ x = Equiv.swap (0 : Fin 3) 1 at hx
    change x = 1 ∨ x = Equiv.swap (0 : Fin 3) 2 at hy
    apply Subtype.ext
    rcases hx with e | e
    · exact e
    · rcases hy with e' | e'
      · exact e'
      · exact ((by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2) (e.symm.trans e')).elim
  rw [exerciseNineOtherSwapNormalizer, bot]
  have top : normalizer ((⊥ : Subgroup inclSwap) : Set inclSwap) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  rw [top]
  apply lt_of_le_of_ne le_top
  intro hz
  have mem : (⟨Equiv.swap 0 1,Or.inr rfl⟩ : inclSwap) ∈ (⊥ : Subgroup inclSwap) := by rw [hz]; trivial
  have val := congrArg Subtype.val (Subgroup.mem_bot.mp mem)
  exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) val

end NormalizerExercise

section IntersectionExercise

variable {G : Type*} [Group G]

-- x.grp.homs.kernels-and-projections.12
theorem intersectionNormalByProductProjection (M N : Subgroup G) [M.Normal] [N.Normal] :
    (M ⊓ N).Normal := by
  let product := (canonicalProjection M).prod (canonicalProjection N)
  have eq : product.ker = M ⊓ N := by
    ext x
    change ((canonicalProjection M) x,(canonicalProjection N) x) = (1,1) ↔ x ∈ M ∧ x ∈ N
    rw [Prod.mk.injEq]
    change x ∈ (canonicalProjection M).ker ∧ x ∈ (canonicalProjection N).ker ↔ _
    rw [canonicalProjection_kernel, canonicalProjection_kernel]
  rw [← eq]
  exact kernelNormalByConjugation product

theorem intersectionNormalByRestrictedProjection (N A : Subgroup G) [N.Normal] :
    (N.comap A.subtype).Normal := by
  let restriction := (canonicalProjection N).comp A.subtype
  have eq : restriction.ker = N.comap A.subtype := by
    ext a
    change (canonicalProjection N) (a : G) = 1 ↔ (a : G) ∈ N
    change (a : G) ∈ (canonicalProjection N).ker ↔ (a : G) ∈ N
    rw [canonicalProjection_kernel]
  rw [← eq]
  exact kernelNormalByConjugation restriction
end IntersectionExercise

end

section

section Exercises10And11

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.kernels-and-projections.10
theorem normalImagePullsBackToOriginal (f : G →* H) (A : Subgroup G)
    (contains : f.ker ≤ A) (normal : (subgroupImageByTest f A).Normal) : A.Normal := by
  have asSets : (A : Set G) = f ⁻¹' (f '' (A : Set G)) :=
    (subgroupPreimageContainmentCycle f A).2.1 contains
  have eq : A = subgroupPreimageByTest f (subgroupImageByTest f A) :=
    SetLike.coe_injective asSets
  rw [eq]
  exact preimageNormalByConjugation f _ normal

theorem normalImageInRangePullsBackToOriginal (f : G →* H) (A : Subgroup G)
    (contains : f.ker ≤ A) (normal : ((subgroupImageByTest f A).comap f.range.subtype).Normal) :
    A.Normal := by
  have kernels : f.rangeRestrict.ker = f.ker := by
    ext x
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have images : subgroupImageByTest f.rangeRestrict A =
      (subgroupImageByTest f A).comap f.range.subtype := by
    ext y
    constructor
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,congrArg Subtype.val e⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,Subtype.ext e⟩
  apply normalImagePullsBackToOriginal f.rangeRestrict A
  · rw [kernels]
    exact contains
  · rw [images]
    exact normal

-- x.grp.homs.kernels-and-projections.11
theorem containingKernelOfMapToAbelianNormal {M : Type*} [CommGroup M] (f : G →* M)
    (A : Subgroup G) (contains : f.ker ≤ A) : A.Normal := by
  let L := subgroupImageByTest f A
  let normal : L.Normal := ⟨fun x hx m => by rw [mul_comm m x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
  let composite := (canonicalProjection L).comp f
  have identifies : composite.ker = A := by
    ext x
    change (canonicalProjection L) (f x) = 1 ↔ x ∈ A
    change f x ∈ (canonicalProjection L).ker ↔ x ∈ A
    rw [canonicalProjection_kernel]
    have eq := (subgroupPreimageContainmentCycle f A).2.1 contains
    change x ∈ f ⁻¹' (f '' (A : Set G)) ↔ x ∈ (A : Set G)
    rw [← eq]
  rw [← identifies]
  exact kernelNormalByConjugation composite

end Exercises10And11

end

section

private abbrev KernelsGL2 := Matrix.GeneralLinearGroup (Fin 2) ℝ
private abbrev kernelsDet : KernelsGL2 →* ℝˣ := Matrix.GeneralLinearGroup.det

private def kernelsPositiveUnits : Subgroup ℝˣ where
  carrier := {u | 0 < (u : ℝ)}
  one_mem' := by change 0 < (1 : ℝ); exact zero_lt_one
  mul_mem' {x y} hx hy := by
    change 0 < (x : ℝ) at hx
    change 0 < (y : ℝ) at hy
    change 0 < (x : ℝ)*(y : ℝ)
    exact mul_pos hx hy
  inv_mem' {x} hx := by
    change 0 < ((x⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

private noncomputable def kernelsAbsUnits : ℝˣ →* ℝˣ where
  toFun x := Units.mk0 |(x : ℝ)| (abs_ne_zero.mpr x.ne_zero)
  map_one' := Units.ext (by change |(1 : ℝ)| = 1; exact abs_one)
  map_mul' x y := Units.ext (abs_mul (x : ℝ) (y : ℝ))

private noncomputable def kernelsAbsPositive : ℝˣ →* kernelsPositiveUnits where
  toFun x := ⟨kernelsAbsUnits x, abs_pos.mpr x.ne_zero⟩
  map_one' := Subtype.ext (map_one kernelsAbsUnits)
  map_mul' x y := Subtype.ext (map_mul kernelsAbsUnits x y)

private noncomputable def kernelsSignReal : ℝˣ →* ℝˣ where
  toFun u := u / kernelsAbsUnits u
  map_one' := by rw [map_one,div_one]
  map_mul' x y := by rw [map_mul,div_mul_div_comm]

private theorem kernelsAbsUnitOne (u : ℝˣ) : kernelsAbsUnits u = 1 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    have hu : |(u : ℝ)| = 1 := congrArg (fun x : ℝˣ => (x : ℝ)) h
    by_cases nonneg : 0 ≤ (u : ℝ)
    · exact Or.inl (Units.ext ((abs_of_nonneg nonneg).symm.trans hu))
    · rw [abs_of_neg (lt_of_not_ge nonneg)] at hu
      exact Or.inr (Units.ext (show (u : ℝ) = -1 by linarith))
  · rintro (rfl | rfl) <;> apply Units.ext <;> change |(1 : ℝ)| = 1 <;> exact abs_one

private theorem kernelsSignRealOne (u : ℝˣ) :
    kernelsSignReal u = 1 ↔ 0 < (u : ℝ) := by
  change u / kernelsAbsUnits u = 1 ↔ _
  rw [div_eq_one]
  constructor
  · intro h
    have e : (u : ℝ) = |(u : ℝ)| := congrArg (fun x : ℝˣ => (x : ℝ)) h
    exact e ▸ abs_pos.mpr u.ne_zero
  · intro h
    exact Units.ext (abs_of_pos h).symm

private theorem kernelsSignRealSquare (u : ℝˣ) :
    kernelsSignReal u = 1 ∨ kernelsSignReal u = -1 := by
  by_cases h : 0 < (u : ℝ)
  · exact Or.inl ((kernelsSignRealOne u).mpr h)
  · right
    apply Units.ext
    change (u : ℝ) / |(u : ℝ)| = -1
    rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt h) u.ne_zero)]
    field_simp [u.ne_zero]

private noncomputable def kernelsSignToSigns : ℝˣ →* kernelsAbsUnits.ker where
  toFun u := ⟨kernelsSignReal u,(kernelsAbsUnitOne _).mpr (kernelsSignRealSquare u)⟩
  map_one' := Subtype.ext (map_one kernelsSignReal)
  map_mul' x y := Subtype.ext (map_mul kernelsSignReal x y)

private noncomputable def kernelsPositiveDeterminant : Subgroup KernelsGL2 :=
  kernelsPositiveUnits.comap kernelsDet
private noncomputable def kernelsSignedDeterminant : Subgroup KernelsGL2 :=
  kernelsAbsUnits.ker.comap kernelsDet

theorem kernelsExercise11DeterminantPreimages :
    (kernelsDet.ker : Set KernelsGL2) = {X | (kernelsDet X : ℝ) = 1} ∧
    (kernelsPositiveDeterminant : Set KernelsGL2) = {X | 0 < (kernelsDet X : ℝ)} ∧
    (kernelsSignedDeterminant : Set KernelsGL2) = {X | (kernelsDet X : ℝ) = 1 ∨ (kernelsDet X : ℝ) = -1} ∧
    kernelsDet.ker ≤ kernelsPositiveDeterminant ∧ kernelsDet.ker ≤ kernelsSignedDeterminant := by
  refine ⟨?_,rfl,?_,?_,?_⟩
  · ext X
    exact ⟨fun h => congrArg (fun u : ℝˣ => (u : ℝ)) h, fun h => Units.ext h⟩
  · ext X
    change kernelsAbsUnits (kernelsDet X) = 1 ↔ (kernelsDet X : ℝ) = 1 ∨ (kernelsDet X : ℝ) = -1
    rw [kernelsAbsUnitOne]
    exact or_congr ⟨fun h => congrArg (fun u : ℝˣ => (u : ℝ)) h, fun h => Units.ext h⟩
      ⟨fun h => congrArg (fun u : ℝˣ => (u : ℝ)) h, fun h => Units.ext h⟩
  · intro X h
    change kernelsDet X = 1 at h
    change 0 < (kernelsDet X : ℝ)
    rw [h]
    exact zero_lt_one
  · intro X h
    change kernelsDet X = 1 at h
    change kernelsAbsUnits (kernelsDet X) = 1
    rw [h,map_one]

theorem kernelsExercise11DeterminantsAsKernels :
    (kernelsSignToSigns.comp kernelsDet).ker = kernelsPositiveDeterminant ∧
    (kernelsAbsPositive.comp kernelsDet).ker = kernelsSignedDeterminant ∧
    Function.Surjective (kernelsSignToSigns.comp kernelsDet) := by
  refine ⟨?_,?_,?_⟩
  · ext X
    change kernelsSignToSigns (kernelsDet X) = 1 ↔ 0 < (kernelsDet X : ℝ)
    rw [← Subtype.val_inj]
    exact kernelsSignRealOne _
  · ext X
    change kernelsAbsPositive (kernelsDet X) = 1 ↔ kernelsAbsUnits (kernelsDet X) = 1
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  · intro u
    obtain ⟨X,hX⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) u.val
    refine ⟨X,Subtype.ext ?_⟩
    change kernelsSignReal (kernelsDet X) = u.val
    have mem : kernelsAbsUnits u.val = 1 := u.property
    change (kernelsDet X / kernelsAbsUnits (kernelsDet X)) = u.val
    rw [hX,mem,div_one]

theorem kernelsExercise11LiteralMatrixDeterminants (X : KernelsGL2) :
    (kernelsDet X : ℝ) = X.val.det ∧
    ((kernelsSignToSigns.comp kernelsDet X).val : ℝ) = X.val.det / |X.val.det| ∧
    ((kernelsAbsPositive.comp kernelsDet X).val : ℝ) = |X.val.det| := by
  have det : (kernelsDet X : ℝ) = X.val.det := Matrix.GeneralLinearGroup.val_det_apply X
  refine ⟨det, ?_, ?_⟩
  · change (kernelsDet X : ℝ) / |(kernelsDet X : ℝ)| = _
    rw [det]
  · change |(kernelsDet X : ℝ)| = _
    rw [det]

theorem kernelsExercise11DeterminantSubgroupsNormal :
    kernelsPositiveDeterminant.Normal ∧ kernelsSignedDeterminant.Normal := by
  obtain ⟨pos,signed,_⟩ := kernelsExercise11DeterminantsAsKernels
  rw [← pos,← signed]
  exact ⟨kernelNormalByConjugation _,kernelNormalByConjugation _⟩

end

section

open AddSubgroup

theorem kernelsExercise14DistributivePrimeExponents (a b n : ℕ)
    (an : a ≠ 0) (bn : b ≠ 0) (nn : n ≠ 0) :
    (a.lcm b).gcd n = (a.gcd n).lcm (b.gcd n) := by
  have ag : a.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero an)).ne'
  have bg : b.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero bn)).ne'
  have ab : a.lcm b ≠ 0 := Nat.lcm_ne_zero an bn
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ab)).ne'
    (Nat.lcm_ne_zero ag bg)
  rw [Nat.factorization_gcd ab nn,Nat.factorization_lcm an bn,Nat.factorization_lcm ag bg,
    Nat.factorization_gcd an nn,Nat.factorization_gcd bn nn]
  ext p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply]
  change min (max (a.factorization p) (b.factorization p)) (n.factorization p) =
    max (min (a.factorization p) (n.factorization p)) (min (b.factorization p) (n.factorization p))
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [max_eq_right h,max_eq_right (min_le_min_right _ h)]
  · rw [max_eq_left h,max_eq_left (min_le_min_right _ h)]

abbrev kernelsIntReduction (n : ℕ) : ℤ →+ ZMod n := Int.castAddHom _

private theorem kernelsIntReductionKernel (n : ℕ) :
    (kernelsIntReduction n).ker = zmultiples (n : ℤ) := by
  ext x
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x n).trans Int.mem_zmultiples_iff.symm

private theorem kernelsIntegerSubgroupGenerator (H : AddSubgroup ℤ) :
    ∃ a : ℕ, H = zmultiples (a : ℤ) := by
  have : IsAddCyclic ℤ := isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    ⟨1,eq_top_iff.mpr (fun x _ => Int.mem_zmultiples_iff.mpr (one_dvd x))⟩
  let : IsAddCyclic H := inferInstance
  obtain ⟨g,hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (show IsAddCyclic H from inferInstance)
  refine ⟨g.val.natAbs,?_⟩
  rw [Int.zmultiples_natAbs]
  ext x
  constructor
  · intro hx
    have mem : (⟨x,hx⟩ : H) ∈ zmultiples g := by rw [hg]; trivial
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp mem
    exact mem_zmultiples_iff.mpr ⟨k,congrArg Subtype.val hk⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp hx
    rw [← hk]
    exact H.zsmul_mem g.property _

theorem kernelsExercise14IntegerReductionPreservesIntersection (n : ℕ) (nn : n ≠ 0)
    (A B : AddSubgroup ℤ) :
    (A ⊓ B).map (kernelsIntReduction n) = A.map (kernelsIntReduction n) ⊓ B.map (kernelsIntReduction n) := by
  obtain ⟨a,rfl⟩ := kernelsIntegerSubgroupGenerator A
  obtain ⟨b,rfl⟩ := kernelsIntegerSubgroupGenerator B
  by_cases an : a = 0
  · subst a
    simp
  by_cases bn : b = 0
  · subst b
    simp
  apply AddSubgroup.comap_injective (f := kernelsIntReduction n) (ZMod.intCast_surjective (n := n))
  rw [AddSubgroup.comap_inf,AddSubgroup.comap_map_eq,AddSubgroup.comap_map_eq,AddSubgroup.comap_map_eq,
    kernelsIntReductionKernel,Int.zmultiples_inf,Int.zmultiples_sup,Int.zmultiples_sup,Int.zmultiples_sup,
    Int.zmultiples_inf]
  simp only [Int.gcd_natCast_natCast,Int.lcm_natCast_natCast]
  rw [kernelsExercise14DistributivePrimeExponents a b n an bn nn]

abbrev kernelsCyclicReduction {m n : ℕ} (dvd : n ∣ m) : ZMod m →+ ZMod n :=
  (ZMod.castHom dvd (ZMod n)).toAddMonoidHom

theorem kernelsCyclicReductionPreservesIntersection {m n : ℕ} (nn : n ≠ 0) (dvd : n ∣ m)
    (A B : AddSubgroup (ZMod m)) :
    (A ⊓ B).map (kernelsCyclicReduction dvd) =
      A.map (kernelsCyclicReduction dvd) ⊓ B.map (kernelsCyclicReduction dvd) := by
  let q := kernelsIntReduction m
  let f := kernelsCyclicReduction dvd
  have surjective : Function.Surjective q := ZMod.intCast_surjective (n := m)
  have inverse (S : AddSubgroup (ZMod m)) : (S.comap q).map q = S := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      obtain ⟨z,rfl⟩ := surjective x
      exact ⟨z,hx,rfl⟩
  have composition : f.comp q = kernelsIntReduction n := by
    apply AddMonoidHom.ext
    intro x
    change (ZMod.castHom dvd (ZMod n)) (x : ZMod m) = (x : ZMod n)
    exact map_intCast _ _
  have changeImage (S : AddSubgroup (ZMod m)) : S.map f = (S.comap q).map (kernelsIntReduction n) := by
    rw [← composition,← AddSubgroup.map_map,inverse]
  change (A ⊓ B).map f = A.map f ⊓ B.map f
  rw [changeImage,changeImage,changeImage,AddSubgroup.comap_inf]
  exact kernelsExercise14IntegerReductionPreservesIntersection n nn _ _

end

section

open scoped Pointwise

section Exercise15
variable {G H : Type*} [Group G] [Group H]

private theorem preimagesDetermineSubsetsOfRange (f : G →* H) {Y Z : Set H}
    (hy : Y ⊆ Set.range f) (hz : Z ⊆ Set.range f) :
    f ⁻¹' Y = f ⁻¹' Z ↔ Y = Z := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have iy : f '' (f ⁻¹' Y) = Y := by rw [imagePreimageByElements, Set.inter_eq_left.mpr hy]
  have iz : f '' (f ⁻¹' Z) = Z := by rw [imagePreimageByElements, Set.inter_eq_left.mpr hz]
  rw [← iy, ← iz, h]

def intersectionPreserving (f : G →* H) : Prop :=
  ∀ A B : Subgroup G, f '' ((A : Set G) ∩ B) = (f '' (A : Set G)) ∩ (f '' (B : Set G))

-- x.grp.homs.kernels-and-projections.15(a)
theorem intersectionPreservationByKernel (f : G →* H) :
    intersectionPreserving f ↔ ∀ A B : Subgroup G,
      ((A : Set G) ∩ B) * (f.ker : Set G) =
        ((A : Set G) * (f.ker : Set G)) ∩ ((B : Set G) * (f.ker : Set G)) := by
  have rangeContainsImage (X : Set G) : f '' X ⊆ Set.range f :=
    fun _ ⟨x,_,e⟩ => ⟨x,e⟩
  change (∀ A B : Subgroup G, _) ↔ _
  refine forall_congr' (fun A => forall_congr' fun B => ?_)
  rw [← preimagesDetermineSubsetsOfRange f (rangeContainsImage _) (Set.inter_subset_left.trans
    (rangeContainsImage _)), Set.preimage_inter, preimageImageRightKernel, preimageImageRightKernel,
      preimageImageRightKernel]

-- x.grp.homs.kernels-and-projections.15(c)
theorem comparableKernelSuffices (f : G →* H) (comparable : ∀ A : Subgroup G, f.ker ≤ A ∨ A ≤ f.ker) :
    intersectionPreserving f := by
  intro A B
  by_cases a : f.ker ≤ A
  · exact imageIntersectionWhenSaturated f A B ((subgroupPreimageContainmentCycle f A).2.1 a).symm
  by_cases b : f.ker ≤ B
  · rw [Set.inter_comm, imageIntersectionWhenSaturated f B A
      ((subgroupPreimageContainmentCycle f B).2.1 b).symm, Set.inter_comm]
  have hinA := (comparable A).resolve_left a
  have hinB := (comparable B).resolve_left b
  have trivialImage (C : Subgroup G) (hC : C ≤ f.ker) : f '' (C : Set G) = {(1 : H)} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hC hx
    · intro hy
      change y = 1 at hy
      exact ⟨1,C.one_mem,(map_one f).trans hy.symm⟩
  change f '' ((A ⊓ B : Subgroup G) : Set G) = f '' (A : Set G) ∩ f '' (B : Set G)
  rw [trivialImage _ (inf_le_left.trans hinA), trivialImage A hinA, trivialImage B hinB, Set.inter_self]

theorem subgroupKernelProductEqualsJoin (f : G →* H) (A : Subgroup G) :
    (A : Set G) * (f.ker : Set G) = ((A ⊔ f.ker : Subgroup G) : Set G) := by
  obtain ⟨D,e,hA,hK,hleast⟩ := subgroupTimesKernelIsSmallest f A
  have eq : D = A ⊔ f.ker := le_antisymm (hleast _ le_sup_left le_sup_right) (sup_le hA hK)
  rw [← e, eq]

theorem distributiveLatticeSuffices (f : G →* H)
    (distrib : ∀ A B K : Subgroup G, A ⊓ B ⊔ K = (A ⊔ K) ⊓ (B ⊔ K)) :
    intersectionPreserving f := by
  apply (intersectionPreservationByKernel f).mpr
  intro A B
  change ((A ⊓ B : Subgroup G) : Set G) * (f.ker : Set G) = _
  rw [subgroupKernelProductEqualsJoin, subgroupKernelProductEqualsJoin, subgroupKernelProductEqualsJoin,
    distrib]
  rfl

theorem repeatedStrictKernelProductObstructs (f : G →* H) {A B : Subgroup G}
    (inter : A ⊓ B ≤ f.ker) (same : A ⊔ f.ker = B ⊔ f.ker) (greater : f.ker < A ⊔ f.ker) :
    ¬ intersectionPreserving f := by
  intro h
  have products := (intersectionPreservationByKernel f).mp h A B
  change ((A ⊓ B : Subgroup G) : Set G) * (f.ker : Set G) = _ at products
  rw [subgroupKernelProductEqualsJoin, subgroupKernelProductEqualsJoin,
    subgroupKernelProductEqualsJoin, sup_eq_right.mpr inter, ← same, Set.inter_self] at products
  exact greater.ne (SetLike.coe_injective products)

theorem preimageProductForSubsetsOfImage (f : G →* H) {L M : Set H} (hL : L ⊆ Set.range f)
    (hM : M ⊆ Set.range f) :
    f ⁻¹' (L * M) = (f ⁻¹' L) * (f ⁻¹' M) := by
  ext x
  constructor
  · intro hx
    change f x ∈ L * M at hx
    obtain ⟨l,hl,m,hm,e⟩ := hx
    obtain ⟨a,ha⟩ := hL hl
    obtain ⟨b,hb⟩ := hM hm
    have same : f x = f (a*b) := by rw [map_mul, ha, hb]; exact e.symm
    obtain ⟨k,hk,hprod⟩ := (kernelFibreByLeftCancellation f (a*b) x).mp same
    have hk' : f k = 1 := hk
    refine ⟨a, by change f a ∈ L; rwa [ha], b*k, ?_, ?_⟩
    · change f (b*k) ∈ M
      rw [map_mul, hb, hk', mul_one]
      exact hm
    · change a*(b*k) = x
      rw [← mul_assoc]
      exact hprod
  · rintro ⟨a,ha,b,hb,rfl⟩
    change f (a*b) ∈ L*M
    exact ⟨f a,ha,f b,hb,(map_mul f a b).symm⟩

end Exercise15

end

section

section NamedWitnessConsequences

theorem kernelsProjectionsFalseCosetHomWithAnyGroupLaw (law : Group (KPS3 ⧸ kpT)) :
    letI : Group (KPS3 ⧸ kpT) := law
    ∀ (f : KPS3 →* KPS3 ⧸ kpT)
      (_ : ∀ a : KPS3, f a = (a : KPS3 ⧸ kpT)), False :=
  letI : Group (KPS3 ⧸ kpT) := law
  fun f asCoset => kpTNotNormal (cosetMapToAnyGroupStructureForcesNormal kpT f asCoset)

theorem kernelsProjectionsInclusionImageNormalInRange :
    ((subgroupImageByTest kpT.subtype (⊤ : Subgroup kpT)).comap kpT.subtype.range.subtype).Normal :=
  normalImageInRange kpT.subtype ⊤ inferInstance

theorem kernelsProjectionsSignGroupOrder :
    Nat.card ℤˣ = 2 := by
  let value (b : Bool) : ℤˣ := if b then -1 else 1
  have one_ne : (1 : ℤˣ) ≠ -1 := by decide
  have injective : Function.Injective value := by
    intro b c e
    cases b <;> cases c <;> simp_all [value]
  have onto : Function.Surjective value := by
    intro x
    rcases kpUnitChoices x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective value ⟨injective, onto⟩).symm).trans
    (Nat.card_eq_fintype_card.trans (by decide))

theorem kernelsProjectionsIntSixProjectionRespectsCosetAddition (a b : ℤ) :
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (6 : ℤ))
    π (a + b) = π a + π b ∧
    (Int.quotientZMultiplesNatEquivZMod 6) (π a) = kpIntReduction 6 a := by
  intro π
  exact ⟨map_add π a b, DFunLike.congr_fun (kpReductionOnCanonicalCosets 6) a⟩

theorem kernelsProjectionsKleinFailureIsFailureOfSaturation :
    kpKleinF ⁻¹' (kpKleinF '' (kpKleinA : Set KPV4)) ≠ (kpKleinA : Set KPV4) ∧
    kpKleinF ⁻¹' (kpKleinF '' (kpKleinA : Set KPV4)) =
      (kpKleinA : Set KPV4) * (kpKleinF.ker : Set KPV4) := by
  refine ⟨?_, preimageImageRightKernel kpKleinF kpKleinA⟩
  intro eq
  have sameValue : kpKleinF kpDiag = kpKleinF 1 := by decide
  have near : kpDiag ∈ kpKleinF ⁻¹' (kpKleinF '' (kpKleinA : Set KPV4)) :=
    ⟨1, kpKleinA.one_mem, sameValue.symm⟩
  rw [eq] at near
  exact (by decide : kpDiag ∉ kpKleinASet) near

end NamedWitnessConsequences

end

section

theorem kernelsExercise11DeterminantSubgroupsNormalViaAbelianCodomain :
    kernelsPositiveDeterminant.Normal ∧ kernelsSignedDeterminant.Normal :=
  ⟨containingKernelOfMapToAbelianNormal kernelsDet _ kernelsExercise11DeterminantPreimages.2.2.2.1,
    containingKernelOfMapToAbelianNormal kernelsDet _ kernelsExercise11DeterminantPreimages.2.2.2.2⟩

end

section

open Subgroup
open scoped Pointwise

def kernelsCosetUnion {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (T : Set (G ⧸ N)) : Set G := ⋃ q ∈ T, (canonicalProjection N) ⁻¹' {q}

theorem kernelsExercise13CosetUnionPreimage {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (T : Set (G ⧸ N)) : kernelsCosetUnion N T = canonicalProjection N ⁻¹' T := by
  ext x
  simp [kernelsCosetUnion, Set.mem_preimage]

theorem kernelsExercise13CosetUnionSubgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (S : Subgroup (G ⧸ N)) :
    kernelsCosetUnion N S = (S.comap (canonicalProjection N) : Set G) ∧ N ≤ S.comap (canonicalProjection N) := by
  refine ⟨kernelsExercise13CosetUnionPreimage N _,?_⟩
  intro x hx
  have k := canonicalProjection_kernel N
  exact subgroupPreimageContainsKernel (canonicalProjection N) S (by rwa [k])

theorem kernelsExercise13CosetsContainedAreImage {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (U : Subgroup G) (T : Set (G ⧸ N)) (union : (U : Set G) = kernelsCosetUnion N T) :
    {q : G ⧸ N | (canonicalProjection N) ⁻¹' {q} ⊆ U} =
      (U.map (canonicalProjection N) : Set (G ⧸ N)) := by
  ext q
  constructor
  · intro h
    obtain ⟨x,hx⟩ := canonicalProjection_surjective N q
    exact ⟨x,h (show x ∈ (canonicalProjection N) ⁻¹' {q} from hx),hx⟩
  · rintro ⟨x,hx,rfl⟩ y hy
    change canonicalProjection N y = canonicalProjection N x at hy
    rw [union,kernelsExercise13CosetUnionPreimage] at hx ⊢
    change canonicalProjection N x ∈ T at hx
    change canonicalProjection N y ∈ T
    rwa [hy]

private def kernelsD4CentreSet : Finset KernelsD4 := {1,kernelsD4r^2}
private def kernelsD4Centre : Subgroup KernelsD4 := kernelsByFinset kernelsD4CentreSet (by decide) (by decide)

private theorem kernelsD4CentreIsCentre : kernelsD4Centre = center KernelsD4 := by
  ext x
  change x ∈ kernelsD4CentreSet ↔ x ∈ center KernelsD4
  rw [mem_center_iff]
  exact (by decide : ∀ x : KernelsD4, x ∈ kernelsD4CentreSet ↔ ∀ y : KernelsD4, y*x=x*y) x

private instance : kernelsD4Centre.Normal := kernelsD4CentreIsCentre.symm ▸ inferInstanceAs (center KernelsD4).Normal

private abbrev KernelsD4Quotient := KernelsD4 ⧸ kernelsD4Centre
private abbrev KernelsV4 := Multiplicative (ZMod 2 × ZMod 2)

private def kernels13Label (x : KernelsD4) : KernelsV4 :=
  match x with
  | .r i => Multiplicative.ofAdd ((i.val : ZMod 2),0)
  | .sr i => Multiplicative.ofAdd ((i.val : ZMod 2),1)

private def kernels13LabelHom : KernelsD4 →* KernelsV4 where
  toFun := kernels13Label
  map_one' := by decide
  map_mul' := by decide

private noncomputable def kernels13QuotientEquiv : KernelsD4Quotient ≃* KernelsV4 := by
  have ker : kernelsD4Centre = kernels13LabelHom.ker := by
    ext x
    exact (by decide : ∀ x : KernelsD4, x ∈ kernelsD4CentreSet ↔ kernels13Label x = 1) x
  have surj : Function.Surjective kernels13LabelHom :=
    (by decide : ∀ y : KernelsV4, ∃ x : KernelsD4, kernels13LabelHom x = y)
  exact (QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivOfSurjective kernels13LabelHom surj)

private def kernels13ThreeCosetSet : Finset KernelsD4 :=
  {1,kernelsD4r^2,kernelsD4r,kernelsD4r^3,kernelsD4s,kernelsD4r^2*kernelsD4s}

private theorem kernels13ThreeRepresentatives :
    kernelsCosetUnion kernelsD4Centre
      {canonicalProjection kernelsD4Centre 1,canonicalProjection kernelsD4Centre kernelsD4r,
        canonicalProjection kernelsD4Centre kernelsD4s} = kernels13ThreeCosetSet := by
  ext x
  rw [kernelsExercise13CosetUnionPreimage]
  change ((x : KernelsD4Quotient) = ((1 : KernelsD4) : KernelsD4Quotient) ∨
    (x : KernelsD4Quotient) = (kernelsD4r : KernelsD4Quotient) ∨
    (x : KernelsD4Quotient) = (kernelsD4s : KernelsD4Quotient)) ↔ x ∈ kernels13ThreeCosetSet
  simp only [QuotientGroup.eq]
  exact (by decide : ∀ x : KernelsD4,
    (x⁻¹*1 ∈ kernelsD4CentreSet ∨ x⁻¹*kernelsD4r ∈ kernelsD4CentreSet ∨
      x⁻¹*kernelsD4s ∈ kernelsD4CentreSet) ↔ x ∈ kernels13ThreeCosetSet) x

theorem kernelsExercise13ThreeCosetsFail (A : Subgroup KernelsD4)
    (carrier : (A : Set KernelsD4) = kernelsCosetUnion kernelsD4Centre
      {canonicalProjection kernelsD4Centre 1,canonicalProjection kernelsD4Centre kernelsD4r,
        canonicalProjection kernelsD4Centre kernelsD4s}) : False := by
  rw [kernels13ThreeRepresentatives] at carrier
  have memr : kernelsD4r ∈ A := by
    change kernelsD4r ∈ (A : Set KernelsD4)
    rw [carrier]
    decide
  have mems : kernelsD4s ∈ A := by
    change kernelsD4s ∈ (A : Set KernelsD4)
    rw [carrier]
    decide
  have memProd := SetLike.mem_coe.mpr (A.mul_mem memr mems)
  rw [carrier] at memProd
  exact (by decide : kernelsD4r*kernelsD4s ∉ kernels13ThreeCosetSet) memProd

private theorem kernels13ThreeCosetsFailByCardinality (A : Subgroup KernelsD4)
    (carrier : (A : Set KernelsD4) = kernels13ThreeCosetSet) : False := by
  have c : Nat.card A = 6 := (congrArg Set.ncard carrier).trans ((Set.ncard_coe_finset _).trans (by decide))
  have d : Nat.card KernelsD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have dvd := A.card_subgroup_dvd_card
  rw [c,d] at dvd
  exact (by decide : ¬ 6 ∣ 8) dvd

private noncomputable def kernels13AllCosetUnions {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Set (G ⧸ N) ≃ {U : Set G // ∃ T : Set (G ⧸ N), U = kernelsCosetUnion N T} where
  toFun T := ⟨kernelsCosetUnion N T,T,rfl⟩
  invFun U := canonicalProjection N '' U.val
  left_inv T := by
    change (canonicalProjection N) '' kernelsCosetUnion N T = T
    rw [kernelsExercise13CosetUnionPreimage]
    exact Set.image_preimage_eq _ (canonicalProjection_surjective N)
  right_inv U := by
    obtain ⟨T,eq⟩ := U.property
    apply Subtype.ext
    change kernelsCosetUnion N (canonicalProjection N '' U.val) = U.val
    rw [eq,kernelsExercise13CosetUnionPreimage N T,Set.image_preimage_eq _ (canonicalProjection_surjective N)]
    exact (kernelsExercise13CosetUnionPreimage N T)

private noncomputable def kernels13SubgroupUnions {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Subgroup (G ⧸ N) ≃ {U : Subgroup G // ∃ T : Set (G ⧸ N), (U : Set G) = kernelsCosetUnion N T} where
  toFun S := ⟨S.comap (canonicalProjection N), S,(kernelsExercise13CosetUnionPreimage N S).symm⟩
  invFun U := U.val.map (canonicalProjection N)
  left_inv S := map_comap_eq_self_of_surjective (canonicalProjection_surjective N) S
  right_inv U := by
    apply Subtype.ext
    apply comap_map_eq_self
    rw [canonicalProjection_kernel]
    obtain ⟨T,eq⟩ := U.property
    rw [kernelsExercise13CosetUnionPreimage] at eq
    intro x hx
    have k : x ∈ (canonicalProjection N).ker := by rwa [canonicalProjection_kernel]
    have qone : canonicalProjection N x = 1 := k
    have one : (1 : G ⧸ N) ∈ T := by
      have h := SetLike.mem_coe.mpr U.val.one_mem
      rw [eq] at h
      rwa [Set.mem_preimage,map_one] at h
    change x ∈ (U.val : Set G)
    rw [eq]
    change canonicalProjection N x ∈ T
    rwa [qone]

private def kernels13KleinSubgroups : Finset (Finset KernelsV4) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S

private abbrev kernels13a : KernelsV4 := Multiplicative.ofAdd (1,0)
private abbrev kernels13b : KernelsV4 := Multiplicative.ofAdd (0,1)
private abbrev kernels13c : KernelsV4 := Multiplicative.ofAdd (1,1)

theorem kernelsExercise13ExactKleinSubgroups :
    kernels13KleinSubgroups = {{1},{1,kernels13a},{1,kernels13b},{1,kernels13c},Finset.univ} ∧
    kernels13KleinSubgroups.card = 5 ∧ (∀ x : KernelsD4, x^2 ∈ kernelsD4CentreSet) := by decide

private def kernels13SubgroupCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S

private theorem kernels13CarrierTest {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    S ∈ kernels13SubgroupCarriers G ↔ 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S := by
  simp [kernels13SubgroupCarriers]

private noncomputable def kernels13SubgroupCarrierEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Subgroup G ≃ kernels13SubgroupCarriers G := by
  classical
  let f (H : Subgroup G) : kernels13SubgroupCarriers G := by
    let S := (Set.toFinite (H : Set G)).toFinset
    have rep : (H : Set G) = S := by simp [S]
    refine ⟨S, (kernels13CarrierTest S).mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.mem_coe.mp (rep ▸ H.one_mem)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_mul, ← rep] at ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp ha
      exact Finset.mem_coe.mp (rep ▸ H.mul_mem hx hy)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_inv, ← rep] at ha
      exact Finset.mem_coe.mp (rep ▸ (inv_inv a ▸ H.inv_mem ha))
  apply Equiv.ofBijective f
  constructor
  · intro H K eq
    have vals := congrArg Subtype.val eq
    apply Subgroup.ext
    intro x
    have ha : (x ∈ H) ↔ x ∈ (f H).val := by simp [f]
    have hb : (x ∈ K) ↔ x ∈ (f K).val := by simp [f]
    exact ha.trans (vals ▸ hb.symm)
  · rintro ⟨S,hs⟩
    obtain ⟨unit,mul,inv⟩ := (kernels13CarrierTest S).mp hs
    let H : Subgroup G :=
      { carrier := S
        one_mem' := unit
        mul_mem' := fun hx hy => mul (Finset.mul_mem_mul hx hy)
        inv_mem' := fun hx => inv (Finset.mem_inv.mpr ⟨_, hx, rfl⟩) }
    refine ⟨H, Subtype.ext (Finset.ext fun x => ?_)⟩
    change x ∈ (Set.toFinite (H : Set G)).toFinset ↔ x ∈ S
    exact (Set.toFinite (H : Set G)).mem_toFinset

theorem kernelsExercise13FiveSubgroupUnions :
    Nat.card {U : Subgroup KernelsD4 // ∃ T : Set KernelsD4Quotient,
      (U : Set KernelsD4) = kernelsCosetUnion kernelsD4Centre T} = 5 := by
  rw [← Nat.card_congr (kernels13SubgroupUnions kernelsD4Centre),
    Nat.card_congr kernels13QuotientEquiv.mapSubgroup.toEquiv,
    Nat.card_congr (kernels13SubgroupCarrierEquiv KernelsV4),Nat.card_eq_finsetCard]
  exact kernelsExercise13ExactKleinSubgroups.2.1

private def kernels13AmbientCarrier (i : Fin 5) : Finset KernelsD4 :=
  ![kernelsD4CentreSet,{1,kernelsD4r^2,kernelsD4r,kernelsD4r^3},kernelsD4KleinSet,
    {1,kernelsD4r^2,kernelsD4r*kernelsD4s,kernelsD4r^3*kernelsD4s},Finset.univ] i

private def kernels13QuotientCarrier (i : Fin 5) : Finset KernelsV4 :=
  ![{1},{1,kernels13a},{1,kernels13b},{1,kernels13c},Finset.univ] i

theorem kernelsExercise13NamedFiveSubgroupUnions (U : Subgroup KernelsD4)
    (T : Set KernelsD4Quotient) (isUnion : (U : Set KernelsD4) = kernelsCosetUnion kernelsD4Centre T) :
    ∃ i : Fin 5, (U : Set KernelsD4) = kernels13AmbientCarrier i := by
  let f := kernels13LabelHom
  have ker : f.ker = kernelsD4Centre := by
    ext x
    exact (by decide : ∀ x : KernelsD4, x ∈ kernelsD4CentreSet ↔ kernels13Label x = 1) x |>.symm
  have kernelInU : f.ker ≤ U := by
    rw [ker]
    intro x hx
    have mkp : x ∈ (canonicalProjection kernelsD4Centre).ker := by rwa [canonicalProjection_kernel]
    have hxOne : canonicalProjection kernelsD4Centre x = 1 := mkp
    have one : (1 : KernelsD4Quotient) ∈ T := by
      have uOne : (1 : KernelsD4) ∈ (U : Set KernelsD4) := U.one_mem
      rw [isUnion,kernelsExercise13CosetUnionPreimage,Set.mem_preimage,map_one] at uOne
      exact uOne
    change x ∈ (U : Set KernelsD4)
    rw [isUnion,kernelsExercise13CosetUnionPreimage,Set.mem_preimage,hxOne]
    exact one
  let V := U.map f
  let C := (Set.toFinite (V : Set KernelsV4)).toFinset
  have hC : C ∈ kernels13KleinSubgroups :=
    (kernels13SubgroupCarrierEquiv KernelsV4 V).property
  have classify : ∀ C ∈ kernels13KleinSubgroups, ∃ i : Fin 5, C = kernels13QuotientCarrier i := by decide
  obtain ⟨i,hi⟩ := classify C hC
  refine ⟨i,?_⟩
  have eqU : V.comap f = U := comap_map_eq_self kernelInU
  have eqC : (V : Set KernelsV4) = C := by simp [C]
  ext x
  rw [← eqU]
  change f x ∈ (V : Set KernelsV4) ↔ x ∈ kernels13AmbientCarrier i
  rw [eqC,hi]
  exact (by decide : ∀ i : Fin 5, ∀ x : KernelsD4,
    kernels13Label x ∈ kernels13QuotientCarrier i ↔ x ∈ kernels13AmbientCarrier i) i x

theorem kernelsExercise13SixteenCosetUnions :
    Nat.card {U : Set KernelsD4 // ∃ T : Set KernelsD4Quotient, U = kernelsCosetUnion kernelsD4Centre T} = 16 := by
  classical
  rw [← Nat.card_congr (kernels13AllCosetUnions kernelsD4Centre)]
  let : Fintype KernelsD4Quotient := Fintype.ofEquiv _ kernels13QuotientEquiv.toEquiv.symm
  rw [Nat.card_eq_fintype_card,Fintype.card_set,Fintype.card_congr kernels13QuotientEquiv.toEquiv]
  decide

end

section

open Subgroup

private theorem kernels15CommonNontrivialImage {G H : Type*} [Group G] [Group H]
    (f : G →* H) (A B : Subgroup G) (a b : G)
    (am : a ∈ A) (bm : b ∈ B)
    (meet : ∀ x : G, x ∈ A → x ∈ B → x = 1) (same : f a = f b) (other : f a ≠ 1) :
    ¬ intersectionPreserving f := by
  intro preserve
  have membership : f a ∈ f '' (A : Set G) ∩ f '' (B : Set G) :=
    ⟨⟨a,am,rfl⟩,⟨b,bm,same.symm⟩⟩
  rw [← preserve A B] at membership
  obtain ⟨x,⟨xa,xb⟩,e⟩ := membership
  rw [meet x xa xb,map_one] at e
  exact other e.symm

theorem kernelsExercise15SignS3Fails : ¬ intersectionPreserving (Equiv.Perm.sign : KernelsS3 →* ℤˣ) := by
  let B : Subgroup KernelsS3 := kernelsByFinset {1,kernelsS3u} (by decide) (by decide)
  exact kernels15CommonNontrivialImage Equiv.Perm.sign kernelsS3Small B kernelsS3t kernelsS3u
    (by decide : kernelsS3t ∈ kernelsS3SmallSet) (by decide : kernelsS3u ∈ ({1,kernelsS3u} : Finset _))
    (by decide : ∀ x : KernelsS3, x ∈ kernelsS3SmallSet → x ∈ ({1,kernelsS3u} : Finset _) → x=1)
    (by decide) (by decide)

theorem kernelsExercise15SignS4Fails :
    ¬ intersectionPreserving (Equiv.Perm.sign : Equiv.Perm (Fin 4) →* ℤˣ) := by
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let u : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let T : Finset (Equiv.Perm (Fin 4)) := {1,t}
  let U : Finset (Equiv.Perm (Fin 4)) := {1,u}
  let A := kernelsByFinset T (by decide) (by decide)
  let B := kernelsByFinset U (by decide) (by decide)
  exact kernels15CommonNontrivialImage Equiv.Perm.sign A B t u (by decide : t ∈ T) (by decide : u ∈ U)
    (by decide : ∀ x : Equiv.Perm (Fin 4), x ∈ T → x ∈ U → x=1) (by decide) (by decide)

theorem kernelsExercise15D4CentreProjectionFails :
    ¬ intersectionPreserving (canonicalProjection (center KernelsD4)) := by
  let A := kernelsD4Reflection
  let b := kernelsD4r^2*kernelsD4s
  let T : Finset KernelsD4 := {1,b}
  let B := kernelsByFinset T (by decide) (by decide)
  apply kernels15CommonNontrivialImage (canonicalProjection (center KernelsD4)) A B kernelsD4s b
    (by decide : kernelsD4s ∈ kernelsD4ReflectionSet) (by decide : b ∈ T)
    (by decide : ∀ x : KernelsD4, x ∈ kernelsD4ReflectionSet → x ∈ T → x=1)
  · change ((kernelsD4s : KernelsD4) : KernelsD4 ⧸ center KernelsD4) = (b : KernelsD4 ⧸ center KernelsD4)
    apply QuotientGroup.eq.mpr
    rw [← kernelsD4CentreIsCentre]
    exact (by decide : kernelsD4s⁻¹*b ∈ kernelsD4CentreSet)
  · intro h
    have mem : kernelsD4s ∈ (canonicalProjection (center KernelsD4)).ker := h
    rw [canonicalProjection_kernel,← kernelsD4CentreIsCentre] at mem
    exact (by decide : kernelsD4s ∉ kernelsD4CentreSet) mem

private abbrev KernelsQ8 := QuaternionGroup 2
private abbrev kernelsQ8z : KernelsQ8 := QuaternionGroup.a 2

private theorem kernelsQ8CentreTwo (x : KernelsQ8) :
    x ∈ center KernelsQ8 ↔ x=1 ∨ x=kernelsQ8z := by
  rw [mem_center_iff]
  exact (by decide : ∀ x : KernelsQ8, (∀ y : KernelsQ8, y*x=x*y) ↔ x=1 ∨ x=kernelsQ8z) x

theorem kernelsExercise15Q8EveryNontrivialSubgroupContainsCentre (A : Subgroup KernelsQ8) :
    center KernelsQ8 ≤ A ∨ A ≤ center KernelsQ8 := by
  by_cases within : A ≤ center KernelsQ8
  · exact Or.inr within
  obtain ⟨x,hx,out⟩ := not_le_iff_exists_mem_notMem.mp within
  have sq : x^2 = kernelsQ8z :=
    (by decide : ∀ x : KernelsQ8, ¬ (x=1 ∨ x=kernelsQ8z) → x^2=kernelsQ8z) x
      (fun h => out ((kernelsQ8CentreTwo x).mpr h))
  have z : kernelsQ8z ∈ A := sq ▸ A.pow_mem hx 2
  left
  intro x hx
  rcases (kernelsQ8CentreTwo x).mp hx with rfl | rfl
  · exact A.one_mem
  · exact z

theorem kernelsExercise15Q8CentreProjectionPreserves :
    intersectionPreserving (canonicalProjection (center KernelsQ8)) := by
  apply comparableKernelSuffices
  intro A
  rw [canonicalProjection_kernel]
  exact kernelsExercise15Q8EveryNontrivialSubgroupContainsCentre A

private theorem kernels15MultiplicativeReductionPreserves {m n : ℕ} (nn : n ≠ 0) (dvd : n ∣ m) :
    intersectionPreserving (kernelsCyclicReduction dvd).toMultiplicative := by
  intro A B
  have eq := kernelsCyclicReductionPreservesIntersection nn dvd A.toAddSubgroup' B.toAddSubgroup'
  have translated := congrArg (fun S : AddSubgroup (ZMod n) => (S : Set (ZMod n))) eq
  exact translated

theorem kernelsExercise15ThreeCyclicReductionsPreserve :
    intersectionPreserving (kernelsCyclicReduction (by decide : 2 ∣ 4)).toMultiplicative ∧
    intersectionPreserving (kernelsCyclicReduction (by decide : 3 ∣ 6)).toMultiplicative ∧
    intersectionPreserving (kernelsCyclicReduction (by decide : 2 ∣ 6)).toMultiplicative :=
  ⟨kernels15MultiplicativeReductionPreserves (by decide) (by decide),
   kernels15MultiplicativeReductionPreserves (by decide) (by decide),
   kernels15MultiplicativeReductionPreserves (by decide) (by decide)⟩

private abbrev kernels15Reduction42 :=
  (kernelsCyclicReduction (by decide : 2 ∣ 4)).toMultiplicative

theorem kernelsExercise15C4ComparableKernel (A : Subgroup (Multiplicative (ZMod 4))) :
    kernels15Reduction42.ker ≤ A ∨ A ≤ kernels15Reduction42.ker := by
  by_cases i : A ≤ kernels15Reduction42.ker
  · exact Or.inr i
  obtain ⟨x,hx,out⟩ := not_le_iff_exists_mem_notMem.mp i
  let t := Multiplicative.ofAdd (2 : ZMod 4)
  have square : x^2=t :=
    (by decide : ∀ x : Multiplicative (ZMod 4), kernels15Reduction42 x ≠ 1 → x^2=t) x out
  have memt : t ∈ A := square ▸ A.pow_mem hx 2
  left
  intro y hy
  have pairs : y=1 ∨ y=t :=
    (by decide : ∀ y : Multiplicative (ZMod 4), kernels15Reduction42 y = 1 → y=1 ∨ y=t) y hy
  rcases pairs with rfl | rfl
  · exact A.one_mem
  · exact memt

theorem kernelsExercise15ComparableKernelInjectiveOrTrivial {G H : Type*} [Group G] [Group H]
    (f : G →* H) (inj : Function.Injective f) :
    intersectionPreserving f ∧ intersectionPreserving (1 : G →* H) := by
  constructor
  · apply comparableKernelSuffices
    intro A
    rw [MonoidHom.ker_eq_bot _ inj]
    exact Or.inl bot_le
  · apply comparableKernelSuffices
    exact fun _ => Or.inr (fun _ _ => rfl)

private abbrev kernels15Reduction63 :=
  (kernelsCyclicReduction (by decide : 3 ∣ 6)).toMultiplicative

private def kernels15OrderThree : Subgroup (Multiplicative (ZMod 6)) :=
  kernelsByFinset {1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 4} (by decide) (by decide)

theorem kernelsExercise15C63ComparableNotNecessary :
    intersectionPreserving kernels15Reduction63 ∧
    ¬ kernels15Reduction63.ker ≤ kernels15OrderThree ∧ ¬ kernels15OrderThree ≤ kernels15Reduction63.ker := by
  refine ⟨kernelsExercise15ThreeCyclicReductionsPreserve.2.1,?_,?_⟩
  · intro inc
    let x := Multiplicative.ofAdd (3 : ZMod 6)
    have h : kernels15Reduction63 x = 1 := by decide
    exact (by decide : x ∉ ({1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 4} : Finset _)) (inc h)
  · intro inc
    let x := Multiplicative.ofAdd (2 : ZMod 6)
    have h : x ∈ ({1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 4} : Finset _) := by decide
    exact (by decide : kernels15Reduction63 x ≠ 1) (inc h)

end

end Arche.Lessons.Homomorphisms.KernelsAndProjections
