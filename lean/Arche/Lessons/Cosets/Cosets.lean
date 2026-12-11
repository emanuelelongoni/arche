import Mathlib

namespace Arche.Lessons.Cosets.BasicCosets

open scoped Pointwise

variable {G : Type*} [Group G]

def leftTranslate (a : G) (S : Set G) : Set G := ({a} : Set G) * S
def rightTranslate (S : Set G) (a : G) : Set G := S * ({a} : Set G)
def leftCoset (H : Subgroup G) (a : G) : Set G := leftTranslate a H
def rightCoset (H : Subgroup G) (a : G) : Set G := rightTranslate H a

theorem memLeftTranslate {a x : G} {S : Set G} :
    x ∈ leftTranslate a S ↔ ∃ s ∈ S, a * s = x := by
  rw [leftTranslate, Set.singleton_mul]; rfl

theorem memRightTranslate {a x : G} {S : Set G} :
    x ∈ rightTranslate S a ↔ ∃ s ∈ S, s * a = x := by
  rw [rightTranslate, Set.mul_singleton]; rfl

-- grp.cosets.set-product-laws.proof-unwind-the-definitions
theorem setProductsAssociate (S T U : Set G) : (S * T) * U = S * (T * U) := by
  ext x
  constructor
  · intro hx
    obtain ⟨st, hst, u, hu, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hst
    exact Set.mem_mul.mpr ⟨s, hs, t * u, Set.mul_mem_mul ht hu, (mul_assoc _ _ _).symm⟩
  · intro hx
    obtain ⟨s, hs, tu, htu, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨t, ht, u, hu, rfl⟩ := Set.mem_mul.mp htu
    exact Set.mem_mul.mpr ⟨s * t, Set.mul_mem_mul hs ht, u, hu, mul_assoc _ _ _⟩

theorem leftTranslationsAssociate (a b : G) (S : Set G) :
    leftTranslate (a * b) S = leftTranslate a (leftTranslate b S) := by
  simp only [leftTranslate, ← setProductsAssociate, Set.singleton_mul_singleton]

theorem rightTranslationsAssociate (a b : G) (S : Set G) :
    rightTranslate (rightTranslate S a) b = rightTranslate S (a * b) := by
  simp only [rightTranslate, setProductsAssociate, Set.singleton_mul_singleton]

theorem oppositeTranslationsAssociate (a b : G) (S : Set G) :
    rightTranslate (leftTranslate a S) b = leftTranslate a (rightTranslate S b) := by
  exact setProductsAssociate _ _ _

theorem setTranslationIdentities (S : Set G) :
    leftTranslate (1 : G) S = S ∧ rightTranslate S (1 : G) = S := by
  constructor
  · ext x; simp [memLeftTranslate]
  · ext x; simp [memRightTranslate]

theorem inverseOfSetProduct (S T : Set G) : (S * T)⁻¹ = T⁻¹ * S⁻¹ := by
  ext x
  rw [Set.mem_inv, Set.mem_mul, Set.mem_mul]
  constructor
  · rintro ⟨s, hs, t, ht, he⟩
    refine ⟨t⁻¹, Set.inv_mem_inv.mpr ht, s⁻¹, Set.inv_mem_inv.mpr hs, ?_⟩
    rw [← mul_inv_rev, he, inv_inv]
  · rintro ⟨t, ht, s, hs, he⟩
    refine ⟨s⁻¹, Set.mem_inv.mp hs, t⁻¹, Set.mem_inv.mp ht, ?_⟩
    rw [← mul_inv_rev, he]

theorem doubleSetInverse (S : Set G) : S⁻¹⁻¹ = S := by
  ext x
  rw [Set.mem_inv, Set.mem_inv, inv_inv]

theorem undoLeftTranslation (a : G) (S : Set G) : leftTranslate a⁻¹ (leftTranslate a S) = S := by
  rw [← leftTranslationsAssociate, inv_mul_cancel]
  exact (setTranslationIdentities S).1

theorem undoRightTranslation (a : G) (S : Set G) : rightTranslate (rightTranslate S a) a⁻¹ = S := by
  rw [rightTranslationsAssociate, mul_inv_cancel]
  exact (setTranslationIdentities S).2

theorem leftTranslationPreservesInclusion (a : G) (S T : Set G) :
    leftTranslate a S ⊆ leftTranslate a T ↔ S ⊆ T := by
  have move (t : G) (U V : Set G) (h : U ⊆ V) : leftTranslate t U ⊆ leftTranslate t V := by
    intro x hx
    obtain ⟨u, hu, he⟩ := memLeftTranslate.mp hx
    exact memLeftTranslate.mpr ⟨u, h hu, he⟩
  constructor
  · intro h
    simpa only [undoLeftTranslation] using move a⁻¹ _ _ h
  · exact move a S T

theorem rightTranslationPreservesInclusion (a : G) (S T : Set G) :
    rightTranslate S a ⊆ rightTranslate T a ↔ S ⊆ T := by
  have move (t : G) (U V : Set G) (h : U ⊆ V) : rightTranslate U t ⊆ rightTranslate V t := by
    intro x hx
    obtain ⟨u, hu, he⟩ := memRightTranslate.mp hx
    exact memRightTranslate.mpr ⟨u, h hu, he⟩
  constructor
  · intro h
    simpa only [undoRightTranslation] using move a⁻¹ _ _ h
  · exact move a S T

theorem leftTranslationInjective (a : G) : Function.Injective (leftTranslate a) := by
  intro S T h
  have e := congrArg (leftTranslate a⁻¹) h
  rwa [undoLeftTranslation, undoLeftTranslation] at e

theorem rightTranslationInjective (a : G) : Function.Injective (fun S : Set G => rightTranslate S a) := by
  intro S T h
  have e := congrArg (fun S : Set G => rightTranslate S a⁻¹) h
  rwa [undoRightTranslation, undoRightTranslation] at e

theorem leftAbsorption {H : Subgroup G} {a : G} (ha : a ∈ H) : leftCoset H a = H := by
  ext x
  rw [leftCoset, memLeftTranslate]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact H.mul_mem ha hy
  · intro hx
    exact ⟨a⁻¹ * x, H.mul_mem (H.inv_mem ha) hx, by simp⟩

theorem rightAbsorption {H : Subgroup G} {a : G} (ha : a ∈ H) : rightCoset H a = H := by
  ext x
  rw [rightCoset, memRightTranslate]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact H.mul_mem hy ha
  · intro hx
    exact ⟨x * a⁻¹, H.mul_mem hx (H.inv_mem ha), by simp⟩

theorem subgroupProductAndInverse (H : Subgroup G) :
    (H : Set G) * (H : Set G) = H ∧ (H : Set G)⁻¹ = H := by
  constructor
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hx
      exact H.mul_mem hs ht
    · intro x hx
      simpa using Set.mul_mem_mul (show (1 : G) ∈ (H : Set G) from H.one_mem) hx
  · ext x
    rw [Set.mem_inv]
    exact ⟨fun h => by simpa using H.inv_mem h, H.inv_mem⟩

theorem leftCosetMembership (H : Subgroup G) (a x : G) :
    x ∈ leftCoset H a ↔ a⁻¹ * x ∈ H := by
  rw [leftCoset, memLeftTranslate]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro h
    exact ⟨a⁻¹ * x, h, by simp⟩

theorem rightCosetMembership (H : Subgroup G) (a x : G) :
    x ∈ rightCoset H a ↔ x * a⁻¹ ∈ H := by
  rw [rightCoset, memRightTranslate]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro h
    exact ⟨x * a⁻¹, h, by simp⟩

theorem leftCosetContainsRepresentative (H : Subgroup G) (a : G) : a ∈ leftCoset H a :=
  memLeftTranslate.mpr ⟨1, H.one_mem, mul_one _⟩

theorem rightCosetContainsRepresentative (H : Subgroup G) (a : G) : a ∈ rightCoset H a :=
  memRightTranslate.mpr ⟨1, H.one_mem, one_mul _⟩

-- grp.cosets.coset.proof-equivalence-relation
def leftCosetSetoid (H : Subgroup G) : Setoid G where
  r a b := a⁻¹ * b ∈ H
  iseqv :=
    ⟨fun a => by simp, fun hab => by simpa using H.inv_mem hab,
      fun hab hbc => by simpa [mul_assoc] using H.mul_mem hab hbc⟩

def rightCosetSetoid (H : Subgroup G) : Setoid G where
  r a b := b * a⁻¹ ∈ H
  iseqv :=
    ⟨fun a => by simp, fun hab => by simpa using H.inv_mem hab,
      fun hab hbc => by simpa [← mul_assoc] using H.mul_mem hbc hab⟩

theorem cosetsAreEquivalenceClasses (H : Subgroup G) (a : G) :
    leftCoset H a = {x | (leftCosetSetoid H).r a x} ∧
      rightCoset H a = {x | (rightCosetSetoid H).r a x} :=
  ⟨Set.ext (leftCosetMembership H a), Set.ext (rightCosetMembership H a)⟩

private theorem classesMeetThenEqual {X : Type*} (R : Setoid X) {a b x : X}
    (ha : R.r a x) (hb : R.r b x) : {y | R.r a y} = {y | R.r b y} := by
  have ab := R.trans ha (R.symm hb)
  ext y
  exact ⟨R.trans (R.symm ab), R.trans ab⟩

theorem cosetsPartitionByEquivalence (H : Subgroup G) (a b : G) :
    (a ∈ leftCoset H a ∧ (leftCoset H a = leftCoset H b ∨ Disjoint (leftCoset H a) (leftCoset H b))) ∧
      (a ∈ rightCoset H a ∧ (rightCoset H a = rightCoset H b ∨ Disjoint (rightCoset H a) (rightCoset H b))) := by
  classical
  refine ⟨⟨leftCosetContainsRepresentative H a, ?_⟩, ⟨rightCosetContainsRepresentative H a, ?_⟩⟩
  · rw [(cosetsAreEquivalenceClasses H a).1, (cosetsAreEquivalenceClasses H b).1]
    by_cases h : Disjoint {x | (leftCosetSetoid H).r a x} {x | (leftCosetSetoid H).r b x}
    · exact Or.inr h
    · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl (classesMeetThenEqual (leftCosetSetoid H) hx hy)
  · rw [(cosetsAreEquivalenceClasses H a).2, (cosetsAreEquivalenceClasses H b).2]
    by_cases h : Disjoint {x | (rightCosetSetoid H).r a x} {x | (rightCosetSetoid H).r b x}
    · exact Or.inr h
    · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl (classesMeetThenEqual (rightCosetSetoid H) hx hy)

-- grp.cosets.coset.proof-overlapping-cosets-coincide
theorem leftCosetsCoincideByOverlap {H : Subgroup G} {a b x : G}
    (ha : x ∈ leftCoset H a) (hb : x ∈ leftCoset H b) : leftCoset H a = leftCoset H b := by
  obtain ⟨h, hh, eh⟩ := memLeftTranslate.mp ha
  obtain ⟨k, hk, ek⟩ := memLeftTranslate.mp hb
  have e : a = b * (k * h⁻¹) := by rw [← mul_assoc, ek, ← eh]; simp
  change leftTranslate a H = leftTranslate b H
  rw [e, leftTranslationsAssociate]
  apply congrArg (leftTranslate b)
  exact leftAbsorption (H.mul_mem hk (H.inv_mem hh))

theorem rightCosetsCoincideByOverlap {H : Subgroup G} {a b x : G}
    (ha : x ∈ rightCoset H a) (hb : x ∈ rightCoset H b) : rightCoset H a = rightCoset H b := by
  obtain ⟨h, hh, eh⟩ := memRightTranslate.mp ha
  obtain ⟨k, hk, ek⟩ := memRightTranslate.mp hb
  have e : a = (h⁻¹ * k) * b := by rw [mul_assoc, ek, ← eh]; simp
  change rightTranslate H a = rightTranslate H b
  rw [e, ← rightTranslationsAssociate]
  apply congrArg (fun S : Set G => rightTranslate S b)
  exact rightAbsorption (H.mul_mem (H.inv_mem hh) hk)

-- grp.cosets.coset.proof-orbits-of-right-multiplication
@[instance_reducible]
def rightInverseMultiplication (H : Subgroup G) : MulAction H G where
  smul h g := g * (h : G)⁻¹
  one_smul g := by change g * (1 : G)⁻¹ = g; simp
  mul_smul h k g := by
    change g * ((h : G) * (k : G))⁻¹ = (g * (k : G)⁻¹) * (h : G)⁻¹
    rw [mul_inv_rev, mul_assoc]

@[instance_reducible]
def leftMultiplication (H : Subgroup G) : MulAction H G where
  smul h g := (h : G) * g
  one_smul g := one_mul g
  mul_smul _ _ _ := mul_assoc _ _ _

theorem leftCosetIsRightOrbit (H : Subgroup G) (a : G) :
    @MulAction.orbit H G (rightInverseMultiplication H).toSMul a = leftCoset H a := by
  let : MulAction H G := rightInverseMultiplication H
  ext x
  rw [MulAction.mem_orbit_iff, leftCoset, memLeftTranslate]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨(h : G)⁻¹, H.inv_mem h.property, he⟩
  · rintro ⟨h, hh, he⟩
    refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩
    change a * (h⁻¹)⁻¹ = x
    rwa [inv_inv]

theorem rightCosetIsLeftOrbit (H : Subgroup G) (a : G) :
    @MulAction.orbit H G (leftMultiplication H).toSMul a = rightCoset H a := by
  let : MulAction H G := leftMultiplication H
  ext x
  rw [MulAction.mem_orbit_iff, rightCoset, memRightTranslate]
  exact ⟨fun ⟨h, he⟩ => ⟨h.val, h.property, he⟩, fun ⟨h, hh, he⟩ => ⟨⟨h, hh⟩, he⟩⟩

private theorem orbitsMeetThenEqual {M X : Type*} [Group M] [MulAction M X] {a b x : X}
    (ha : x ∈ MulAction.orbit M a) (hb : x ∈ MulAction.orbit M b) :
    MulAction.orbit M a = MulAction.orbit M b :=
  ((MulAction.orbit_eq_iff).mpr ha).symm.trans ((MulAction.orbit_eq_iff).mpr hb)

theorem leftCosetPartitionByOrbits (H : Subgroup G) (a b : G) :
    a ∈ leftCoset H a ∧ (leftCoset H a = leftCoset H b ∨ Disjoint (leftCoset H a) (leftCoset H b)) := by
  classical
  let : MulAction H G := rightInverseMultiplication H
  rw [← leftCosetIsRightOrbit H a, ← leftCosetIsRightOrbit H b]
  refine ⟨MulAction.mem_orbit_self (M := H) a, ?_⟩
  by_cases h : Disjoint (MulAction.orbit H a) (MulAction.orbit H b)
  · exact Or.inr h
  · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
    exact Or.inl (orbitsMeetThenEqual (M := H) hx hy)

theorem rightCosetPartitionByOrbits (H : Subgroup G) (a b : G) :
    a ∈ rightCoset H a ∧ (rightCoset H a = rightCoset H b ∨ Disjoint (rightCoset H a) (rightCoset H b)) := by
  classical
  let : MulAction H G := leftMultiplication H
  rw [← rightCosetIsLeftOrbit H a, ← rightCosetIsLeftOrbit H b]
  refine ⟨MulAction.mem_orbit_self (M := H) a, ?_⟩
  by_cases h : Disjoint (MulAction.orbit H a) (MulAction.orbit H b)
  · exact Or.inr h
  · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
    exact Or.inl (orbitsMeetThenEqual (M := H) hx hy)

-- grp.cosets.coset-equality.proof-absorb-into-h
theorem leftCosetEquality (H : Subgroup G) (a b : G) :
    leftCoset H a = leftCoset H b ↔ a⁻¹ * b ∈ H := by
  constructor
  · intro e
    exact (leftCosetMembership H a b).mp (e.symm ▸ leftCosetContainsRepresentative H b)
  · intro h
    have e : b = a * (a⁻¹ * b) := by simp
    calc leftCoset H a = leftTranslate a (leftCoset H (a⁻¹ * b)) :=
          congrArg (leftTranslate a) (leftAbsorption h).symm
      _ = leftTranslate (a * (a⁻¹ * b)) H := (leftTranslationsAssociate _ _ _).symm
      _ = leftCoset H b := congrArg (fun t => leftCoset H t) e.symm

theorem rightCosetEquality (H : Subgroup G) (a b : G) :
    rightCoset H a = rightCoset H b ↔ a * b⁻¹ ∈ H := by
  constructor
  · intro e
    exact (rightCosetMembership H b a).mp (e ▸ rightCosetContainsRepresentative H a)
  · intro h
    have e : a = (a * b⁻¹) * b := by simp
    calc rightCoset H a = rightTranslate H ((a * b⁻¹) * b) :=
          congrArg (fun t => rightCoset H t) e
      _ = rightTranslate (rightCoset H (a * b⁻¹)) b := (rightTranslationsAssociate _ _ _).symm
      _ = rightCoset H b := congrArg (fun S : Set G => rightTranslate S b) (rightAbsorption h)

theorem leftCosetRepresentative (H : Subgroup G) (a b : G) :
    leftCoset H a = leftCoset H b ↔ b ∈ leftCoset H a :=
  (leftCosetEquality H a b).trans (leftCosetMembership H a b).symm

theorem rightCosetRepresentative (H : Subgroup G) (a b : G) :
    rightCoset H a = rightCoset H b ↔ b ∈ rightCoset H a :=
  ⟨fun h => (rightCosetMembership H a b).mpr ((rightCosetEquality H b a).mp h.symm),
    fun h => ((rightCosetEquality H b a).mpr ((rightCosetMembership H a b).mp h)).symm⟩

-- grp.cosets.cosets-same-size.proof-translation-is-a-bijection
def leftCosetFromTranslation (H : Subgroup G) (a : G) : H ≃ ↥(leftCoset H a) where
  toFun h := ⟨a * h.val, memLeftTranslate.mpr ⟨h.val, h.property, rfl⟩⟩
  invFun x := ⟨a⁻¹ * x.val, (leftCosetMembership H a x.val).mp x.property⟩
  left_inv h := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

def rightCosetFromTranslation (H : Subgroup G) (a : G) : H ≃ ↥(rightCoset H a) where
  toFun h := ⟨h.val * a, memRightTranslate.mpr ⟨h.val, h.property, rfl⟩⟩
  invFun x := ⟨x.val * a⁻¹, (rightCosetMembership H a x.val).mp x.property⟩
  left_inv h := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

theorem cosetSizesByTranslation (H : Subgroup G) (a : G) :
    Nat.card ↥(leftCoset H a) = Nat.card H ∧ Nat.card ↥(rightCoset H a) = Nat.card H :=
  ⟨Nat.card_congr (leftCosetFromTranslation H a).symm, Nat.card_congr (rightCosetFromTranslation H a).symm⟩

def LeftCosetSpace (H : Subgroup G) := {S : Set G // ∃ a : G, leftCoset H a = S}
def RightCosetSpace (H : Subgroup G) := {S : Set G // ∃ a : G, rightCoset H a = S}

-- grp.cosets.left-right-bijection.proof-inversion-swaps-sides
theorem inverseOfLeftCoset (H : Subgroup G) (a : G) : (leftCoset H a)⁻¹ = rightCoset H a⁻¹ := by
  rw [leftCoset, leftTranslate, inverseOfSetProduct, (subgroupProductAndInverse H).2, Set.inv_singleton]
  rfl

theorem inverseOfRightCoset (H : Subgroup G) (a : G) : (rightCoset H a)⁻¹ = leftCoset H a⁻¹ := by
  rw [rightCoset, rightTranslate, inverseOfSetProduct, (subgroupProductAndInverse H).2, Set.inv_singleton]
  rfl

def leftRightCosetsBySetInversion (H : Subgroup G) : LeftCosetSpace H ≃ RightCosetSpace H where
  toFun S := ⟨S.val⁻¹, by
    obtain ⟨a, ha⟩ := S.property
    exact ⟨a⁻¹, (inverseOfLeftCoset H a).symm.trans (congrArg Inv.inv ha)⟩⟩
  invFun S := ⟨S.val⁻¹, by
    obtain ⟨a, ha⟩ := S.property
    exact ⟨a⁻¹, (inverseOfRightCoset H a).symm.trans (congrArg Inv.inv ha)⟩⟩
  left_inv S := Subtype.ext (doubleSetInverse S.val)
  right_inv S := Subtype.ext (doubleSetInverse S.val)

-- grp.cosets.left-right-bijection.proof-check-representatives
theorem inversionRespectsRepresentatives (H : Subgroup G) (a b : G) :
    leftCoset H a = leftCoset H b ↔ rightCoset H a⁻¹ = rightCoset H b⁻¹ := by
  rw [leftCosetEquality, rightCosetEquality, inv_inv]

noncomputable def leftRightCosetsByRepresentatives (H : Subgroup G) : LeftCosetSpace H ≃ RightCosetSpace H := by
  let f (S : LeftCosetSpace H) : RightCosetSpace H :=
    ⟨rightCoset H (Classical.choose S.property)⁻¹, ⟨_, rfl⟩⟩
  have formula (S : LeftCosetSpace H) {a : G} (ha : leftCoset H a = S.val) :
      (f S).val = rightCoset H a⁻¹ := by
    exact (inversionRespectsRepresentatives H _ a).mp ((Classical.choose_spec S.property).trans ha.symm)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro S T he
    apply Subtype.ext
    obtain ⟨a, ha⟩ := S.property
    obtain ⟨b, hb⟩ := T.property
    have e := (formula S ha).symm.trans ((congrArg Subtype.val he).trans (formula T hb))
    exact ha.symm.trans (((inversionRespectsRepresentatives H a b).mpr e).trans hb)
  · intro S
    obtain ⟨a, ha⟩ := S.property
    let T : LeftCosetSpace H := ⟨leftCoset H a⁻¹, ⟨_, rfl⟩⟩
    refine ⟨T, Subtype.ext ?_⟩
    rw [formula T rfl, inv_inv, ha]

def IsLeftTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ a : G, ∃! t, t ∈ T ∧ t ∈ leftCoset H a

def IsRightTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ a : G, ∃! t, t ∈ T ∧ t ∈ rightCoset H a

-- grp.cosets.transversal.proof-one-representative-per-coset
theorem leftTransversalIffFactorisation (H : Subgroup G) (T : Set G) :
    IsLeftTransversal H T ↔ ∀ a : G, ∃! p : T × H, p.1.val * p.2.val = a := by
  constructor
  · intro h a
    obtain ⟨t, ⟨ht, ha⟩, unique⟩ := h a
    have rep := (leftCosetRepresentative H a t).mpr ha
    obtain ⟨k, hk, he⟩ := memLeftTranslate.mp (rep ▸ leftCosetContainsRepresentative H a)
    refine ⟨(⟨t, ht⟩, ⟨k, hk⟩), he, ?_⟩
    rintro ⟨t', k'⟩ he'
    have side : leftCoset H t'.val = leftCoset H a :=
      leftCosetsCoincideByOverlap (memLeftTranslate.mpr ⟨k'.val, k'.property, he'⟩)
        (leftCosetContainsRepresentative H a)
    have same := unique t'.val ⟨t'.property, side ▸ leftCosetContainsRepresentative H t'.val⟩
    have cancel : k'.val = k := by
      change t'.val * k'.val = a at he'
      rw [same] at he'
      exact mul_left_cancel (he'.trans he.symm)
    exact Prod.ext (Subtype.ext same) (Subtype.ext cancel)
  · intro h a
    obtain ⟨⟨t, k⟩, he, _⟩ := h a
    have ht : t.val ∈ leftCoset H a := by
      apply memLeftTranslate.mpr
      refine ⟨k.val⁻¹, H.inv_mem k.property, ?_⟩
      change t.val * k.val = a at he
      rw [← he]
      simp
    refine ⟨t.val, ⟨t.property, ht⟩, ?_⟩
    rintro s ⟨hs, hc⟩
    have rep := (leftCosetRepresentative H a t.val).mpr ht
    obtain ⟨l, hl, hsl⟩ := memLeftTranslate.mp (rep ▸ hc)
    obtain ⟨p, _, unique⟩ := h s
    have e₁ := unique (⟨s, hs⟩, (1 : H)) (mul_one s)
    have e₂ := unique (t, ⟨l, hl⟩) hsl
    exact congrArg (fun p : T × H => p.1.val) (e₁.trans e₂.symm)

theorem rightTransversalIffFactorisation (H : Subgroup G) (T : Set G) :
    IsRightTransversal H T ↔ ∀ a : G, ∃! p : H × T, p.1.val * p.2.val = a := by
  constructor
  · intro h a
    obtain ⟨t, ⟨ht, ha⟩, unique⟩ := h a
    have rep := (rightCosetRepresentative H a t).mpr ha
    obtain ⟨k, hk, he⟩ := memRightTranslate.mp (rep ▸ rightCosetContainsRepresentative H a)
    refine ⟨(⟨k, hk⟩, ⟨t, ht⟩), he, ?_⟩
    rintro ⟨k', t'⟩ he'
    have side : rightCoset H t'.val = rightCoset H a :=
      rightCosetsCoincideByOverlap (memRightTranslate.mpr ⟨k'.val, k'.property, he'⟩)
        (rightCosetContainsRepresentative H a)
    have same := unique t'.val ⟨t'.property, side ▸ rightCosetContainsRepresentative H t'.val⟩
    have cancel : k'.val = k := by
      change k'.val * t'.val = a at he'
      rw [same] at he'
      exact mul_right_cancel (he'.trans he.symm)
    exact Prod.ext (Subtype.ext cancel) (Subtype.ext same)
  · intro h a
    obtain ⟨⟨k, t⟩, he, _⟩ := h a
    have ht : t.val ∈ rightCoset H a := by
      apply memRightTranslate.mpr
      refine ⟨k.val⁻¹, H.inv_mem k.property, ?_⟩
      change k.val * t.val = a at he
      rw [← he]
      simp
    refine ⟨t.val, ⟨t.property, ht⟩, ?_⟩
    rintro s ⟨hs, hc⟩
    have rep := (rightCosetRepresentative H a t.val).mpr ht
    obtain ⟨l, hl, hsl⟩ := memRightTranslate.mp (rep ▸ hc)
    obtain ⟨p, _, unique⟩ := h s
    have e₁ := unique ((1 : H), ⟨s, hs⟩) (one_mul s)
    have e₂ := unique (⟨l, hl⟩, t) hsl
    exact congrArg (fun p : H × T => p.2.val) (e₁.trans e₂.symm)

noncomputable def transversalToLeftCosets (H : Subgroup G) {T : Set G} (h : IsLeftTransversal H T) :
    T ≃ LeftCosetSpace H := by
  let f (x : T) : LeftCosetSpace H := ⟨leftCoset H x.val, ⟨_, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    have he : leftCoset H a.val = leftCoset H b.val := congrArg Subtype.val e
    obtain ⟨t, _, ht⟩ := h a.val
    exact Subtype.ext ((ht a.val ⟨a.property, leftCosetContainsRepresentative H a.val⟩).trans
      (ht b.val ⟨b.property, he.symm ▸ leftCosetContainsRepresentative H b.val⟩).symm)
  · intro S
    obtain ⟨a, ha⟩ := S.property
    obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h a
    exact ⟨⟨t, ht⟩, Subtype.ext (((leftCosetRepresentative H a t).mpr ht').symm.trans ha)⟩

theorem leftTransversalExists (H : Subgroup G) : ∃ T : Set G, IsLeftTransversal H T := by
  classical
  have nonempty (S : LeftCosetSpace H) : S.val.Nonempty := by
    obtain ⟨a, ha⟩ := S.property
    exact ⟨a, ha ▸ leftCosetContainsRepresentative H a⟩
  let representatives (S : LeftCosetSpace H) : G := Classical.choose (nonempty S)
  have hits (S : LeftCosetSpace H) : representatives S ∈ S.val := Classical.choose_spec (nonempty S)
  refine ⟨Set.range representatives, fun a => ?_⟩
  let S : LeftCosetSpace H := ⟨leftCoset H a, ⟨a, rfl⟩⟩
  refine ⟨representatives S, ⟨⟨S, rfl⟩, hits S⟩, ?_⟩
  rintro t ⟨⟨U, rfl⟩, hu⟩
  obtain ⟨b, hb⟩ := U.property
  have eqs : U = S := Subtype.ext (hb.symm.trans (leftCosetsCoincideByOverlap
    (hb.symm ▸ hits U) hu))
  rw [eqs]

def TernaryClosed (S : Set G) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a * b⁻¹ * c ∈ S

-- grp.cosets.cosets-characterised.proof-translate-back-to-a-subgroup
theorem leftCosetIsSubgroupIff (H : Subgroup G) (a : G) :
    (∃ K : Subgroup G, leftCoset H a = (K : Set G)) ↔ a ∈ H := by
  constructor
  · rintro ⟨K, e⟩
    have he : (1 : G) ∈ leftCoset H a := e.symm ▸ K.one_mem
    have eq := (leftCosetRepresentative H a (1 : G)).mpr he
    rw [leftAbsorption (H := H) H.one_mem] at eq
    change a ∈ (H : Set G)
    rw [← eq]
    exact leftCosetContainsRepresentative H a
  · intro ha
    exact ⟨H, leftAbsorption ha⟩

theorem leftCosetTernaryClosed (H : Subgroup G) (g : G) : TernaryClosed (leftCoset H g) := by
  intro a ha b hb c hc
  obtain ⟨x, hx, rfl⟩ := memLeftTranslate.mp ha
  obtain ⟨y, hy, rfl⟩ := memLeftTranslate.mp hb
  obtain ⟨z, hz, rfl⟩ := memLeftTranslate.mp hc
  exact memLeftTranslate.mpr ⟨x * y⁻¹ * z, H.mul_mem (H.mul_mem hx (H.inv_mem hy)) hz, by
    simp [mul_inv_rev, mul_assoc]⟩

theorem rightCosetTernaryClosed (H : Subgroup G) (g : G) : TernaryClosed (rightCoset H g) := by
  intro a ha b hb c hc
  obtain ⟨x, hx, rfl⟩ := memRightTranslate.mp ha
  obtain ⟨y, hy, rfl⟩ := memRightTranslate.mp hb
  obtain ⟨z, hz, rfl⟩ := memRightTranslate.mp hc
  exact memRightTranslate.mpr ⟨x * y⁻¹ * z, H.mul_mem (H.mul_mem hx (H.inv_mem hy)) hz, by
    group⟩

def subgroupByLeftTranslation (S : Set G) (closed : TernaryClosed S) (s : G) (hs : s ∈ S) :
    Subgroup G :=
  Subgroup.ofDiv (leftTranslate s⁻¹ S) ⟨1, memLeftTranslate.mpr ⟨s, hs, inv_mul_cancel s⟩⟩ (by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := memLeftTranslate.mp hx
    obtain ⟨b, hb, rfl⟩ := memLeftTranslate.mp hy
    exact memLeftTranslate.mpr ⟨a * b⁻¹ * s, closed a ha b hb s hs, by group⟩)

def subgroupByRightTranslation (S : Set G) (closed : TernaryClosed S) (s : G) (hs : s ∈ S) :
    Subgroup G :=
  Subgroup.ofDiv (rightTranslate S s⁻¹) ⟨1, memRightTranslate.mpr ⟨s, hs, mul_inv_cancel s⟩⟩ (by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := memRightTranslate.mp hx
    obtain ⟨b, hb, rfl⟩ := memRightTranslate.mp hy
    exact memRightTranslate.mpr ⟨a * b⁻¹ * s, closed a ha b hb s hs, by group⟩)

theorem cosetsCharacterised (S : Set G) (hn : S.Nonempty) :
    (TernaryClosed S ↔ ∃ K : Subgroup G, ∃ g, leftCoset K g = S) ∧
      (TernaryClosed S ↔ ∃ K : Subgroup G, ∃ g, rightCoset K g = S) := by
  obtain ⟨s, hs⟩ := hn
  constructor
  · constructor
    · intro closed
      exact ⟨subgroupByLeftTranslation S closed s hs, s, by
        change leftTranslate s (leftTranslate s⁻¹ S) = S
        simpa only [inv_inv] using undoLeftTranslation s⁻¹ S⟩
    · rintro ⟨K, g, rfl⟩
      exact leftCosetTernaryClosed K g
  · constructor
    · intro closed
      exact ⟨subgroupByRightTranslation S closed s hs, s, by
        change rightTranslate (rightTranslate S s⁻¹) s = S
        simpa only [inv_inv] using undoRightTranslation s⁻¹ S⟩
    · rintro ⟨K, g, rfl⟩
      exact rightCosetTernaryClosed K g

theorem translatedSubgroupsAreConjugate (S : Set G) (s : G) :
    rightTranslate S s⁻¹ = rightTranslate (leftTranslate s (leftTranslate s⁻¹ S)) s⁻¹ := by
  rw [← leftTranslationsAssociate, mul_inv_cancel, (setTranslationIdentities S).1]

theorem leftSubgroupUniquelyRecovered {S : Set G} {s : G} (hs : s ∈ S)
    (K : Subgroup G) {g : G} (e : leftCoset K g = S) : (K : Set G) = leftTranslate s⁻¹ S := by
  have eq := (leftCosetRepresentative K g s).mpr (e.symm ▸ hs)
  rw [← e, eq]
  exact (undoLeftTranslation s K).symm

theorem rightSubgroupUniquelyRecovered {S : Set G} {s : G} (hs : s ∈ S)
    (K : Subgroup G) {g : G} (e : rightCoset K g = S) : (K : Set G) = rightTranslate S s⁻¹ := by
  have eq := (rightCosetRepresentative K g s).mpr (e.symm ▸ hs)
  rw [← e, eq]
  exact (undoRightTranslation s K).symm

-- grp.cosets.eg-residue-classes
theorem integerResidueClassEquality (n a b : ℤ) :
    {x : ℤ | n ∣ x - a} = {x : ℤ | n ∣ x - b} ↔ n ∣ b - a := by
  constructor
  · intro equality
    have mem : b ∈ {x : ℤ | n ∣ x - b} := by simp
    rw [← equality] at mem
    exact mem
  · intro h
    ext x
    change n ∣ x - a ↔ n ∣ x - b
    constructor
    · intro ha
      rw [show x - b = (x - a) - (b - a) by ring]
      exact dvd_sub ha h
    · intro hb
      rw [show x - a = (x - b) + (b - a) by ring]
      exact dvd_add hb h

theorem integerResidueRepresentatives {n : ℤ} (hn : 0 < n) (x : ℤ) :
    ∃! r : ℤ, 0 ≤ r ∧ r < n ∧ n ∣ x - r := by
  have div : n ∣ x - x % n := ⟨x / n, by have := Int.emod_add_mul_ediv x n; linarith⟩
  refine ⟨x % n, ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, div⟩, ?_⟩
  rintro r ⟨r0, rn, d⟩
  have hr : r ≡ x [ZMOD n] := Int.modEq_iff_dvd.mpr d
  change r % n = x % n at hr
  rwa [Int.emod_eq_of_lt r0 rn] at hr

theorem zeroIntegerResidueClasses (a : ℤ) : {x : ℤ | (0 : ℤ) ∣ x - a} = {a} := by
  ext x
  simp [sub_eq_zero]

private def cosetLeftList (a : G) (H : Finset G) [DecidableEq G] : Finset G :=
  H.image (fun h => a * h)

private def cosetRightList (H : Finset G) (a : G) [DecidableEq G] : Finset G :=
  H.image (fun h => h * a)

private abbrev CosetS3 := Equiv.Perm (Fin 3)
private def cosetSwap12 : CosetS3 := Equiv.swap 0 1
private def cosetSwap13 : CosetS3 := Equiv.swap 0 2
private def cosetSwap23 : CosetS3 := Equiv.swap 1 2
private def cosetCycle123 : CosetS3 := cosetSwap13 * cosetSwap12
private def cosetCycle132 : CosetS3 := cosetSwap12 * cosetSwap13

-- grp.cosets.eg-cosets-in-s3
-- grp.cosets.pair-residues-and-s3
theorem symmetricThreeCosetTables :
    let a := cosetSwap12
    let b := cosetSwap13
    let c := cosetSwap23
    let p := cosetCycle123
    let q := cosetCycle132
    let L (H : Finset CosetS3) := (Finset.univ : Finset CosetS3).image (fun x => cosetLeftList x H)
    let R (H : Finset CosetS3) := (Finset.univ : Finset CosetS3).image (fun x => cosetRightList H x)
    L {1, a} = {{1, a}, {b, p}, {c, q}} ∧ R {1, a} = {{1, a}, {b, q}, {c, p}} ∧
    L {1, b} = {{1, b}, {a, q}, {c, p}} ∧ R {1, b} = {{1, b}, {a, p}, {c, q}} ∧
    L {1, c} = {{1, c}, {a, p}, {b, q}} ∧ R {1, c} = {{1, c}, {a, q}, {b, p}} ∧
    L {1, p, q} = {{1, p, q}, {a, b, c}} ∧ R {1, p, q} = {{1, p, q}, {a, b, c}} := by
  decide

-- grp.cosets.eg-cosets-in-d4
theorem dihedralFourCosetTables :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    let L (H : Finset (DihedralGroup 4)) :=
      (Finset.univ : Finset (DihedralGroup 4)).image (fun x => cosetLeftList x H)
    let R (H : Finset (DihedralGroup 4)) :=
      (Finset.univ : Finset (DihedralGroup 4)).image (fun x => cosetRightList H x)
    let rotations : Finset (DihedralGroup 4) := {1, r, r ^ 2, r ^ 3}
    let reflections : Finset (DihedralGroup 4) := {s, r * s, r ^ 2 * s, r ^ 3 * s}
    L rotations = {rotations, reflections} ∧ R rotations = {rotations, reflections} ∧
    L {1, s} = {{1, s}, {r, r * s}, {r ^ 2, r ^ 2 * s}, {r ^ 3, r ^ 3 * s}} ∧
    R {1, s} = {{1, s}, {r, r ^ 3 * s}, {r ^ 2, r ^ 2 * s}, {r ^ 3, r * s}} := by
  decide

-- grp.cosets.eg-matrices-of-fixed-determinant
theorem fixedDeterminantCosets {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (A : Matrix.GeneralLinearGroup I F) :
    let d := (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup I F →* Fˣ)
    let H := (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup I F →* Matrix.GeneralLinearGroup I F).range
    leftCoset H A = {B | d B = d A} ∧ rightCoset H A = {B | d B = d A} := by
  intro d H
  have ker : H = d.ker := Matrix.SpecialLinearGroup.range_toGL_eq_ker_det
  constructor
  · ext B
    change B ∈ leftCoset H A ↔ d B = d A
    constructor
    · intro hb
      obtain ⟨M, hM, rfl⟩ := memLeftTranslate.mp hb
      have hm : d M = 1 := MonoidHom.mem_ker.mp (ker ▸ hM)
      rw [map_mul, hm, mul_one]
    · intro hb
      apply memLeftTranslate.mpr
      refine ⟨A⁻¹ * B, ?_, by simp⟩
      change A⁻¹ * B ∈ H
      rw [ker, MonoidHom.mem_ker, map_mul, map_inv, hb, inv_mul_cancel]
  · ext B
    change B ∈ rightCoset H A ↔ d B = d A
    constructor
    · intro hb
      obtain ⟨M, hM, rfl⟩ := memRightTranslate.mp hb
      have hm : d M = 1 := MonoidHom.mem_ker.mp (ker ▸ hM)
      rw [map_mul, hm, one_mul]
    · intro hb
      apply memRightTranslate.mpr
      refine ⟨B * A⁻¹, ?_, by simp⟩
      change B * A⁻¹ ∈ H
      rw [ker, MonoidHom.mem_ker, map_mul, map_inv, hb, mul_inv_cancel]

theorem determinantValuesByDiagonal {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Field F]
    (c : Fˣ) : ∃ A : Matrix.GeneralLinearGroup I F, Matrix.GeneralLinearGroup.det A = c := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let D := Matrix.diagonal fun j : I => if j = i then c.val else 1
  let E := Matrix.diagonal fun j : I => if j = i then c⁻¹.val else 1
  have mulDE : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    ext j
    by_cases h : j = i <;> simp [h]
  have mulED : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    ext j
    by_cases h : j = i <;> simp [h]
  refine ⟨⟨D, E, mulDE, mulED⟩, ?_⟩
  apply Units.ext
  change Matrix.det D = c.val
  simp [D]

-- grp.cosets.eg-odd-integers
theorem oddIntegerExample :
    {x : ℤ | ∃ k : ℤ, x = 1 + 2 * k} = {x : ℤ | Odd x} ∧
    (¬ Odd (0 : ℤ)) ∧ ∀ a b c : ℤ, Odd a → Odd b → Odd c → Odd (a - b + c) := by
  refine ⟨?_, by decide, ?_⟩
  · ext x
    change (∃ k : ℤ, x = 1 + 2 * k) ↔ ∃ k : ℤ, x = 2 * k + 1
    simp [add_comm]
  · rintro a b c ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨i - j + k, by rw [hi, hj, hk]; ring⟩

-- grp.cosets.false-left-coset-is-right-coset
-- grp.cosets.false-gh-to-hg-well-defined
-- grp.cosets.false-same-coset-same-square
-- x.grp.cosets.cosets.09
theorem symmetricThreeHandednessWitnesses :
    let a := cosetSwap13
    let b := cosetCycle123
    let H : Finset CosetS3 := {1, cosetSwap12}
    cosetLeftList a H ≠ cosetRightList H a ∧
    cosetLeftList a H = cosetLeftList b H ∧ cosetRightList H a ≠ cosetRightList H b ∧
    cosetLeftList (a ^ 2) H ≠ cosetLeftList (b ^ 2) H ∧
    a⁻¹ * b = cosetSwap12 ∧ a * b⁻¹ = cosetSwap23 ∧ a * cosetSwap12 * a⁻¹ = cosetSwap23 := by
  decide

-- grp.cosets.false-left-transversal-is-right-transversal
-- x.grp.cosets.cosets.07
theorem symmetricThreeLeftButNotRightTransversal :
    let T : Finset CosetS3 := {1, cosetSwap13, cosetCycle132}
    let H : Finset CosetS3 := {1, cosetSwap12}
    (∀ g : CosetS3, (T ∩ cosetLeftList g H).card = 1) ∧
    (T ∩ cosetRightList H cosetSwap13).card = 2 ∧
    (T ∩ cosetRightList H cosetSwap23).card = 0 := by
  decide

-- grp.cosets.false-squares-are-the-product-set
theorem productSetIncludesMixedProducts :
    let S : Finset CosetS3 := {cosetSwap12, cosetSwap13}
    S.image (fun g => g ^ 2) = {1} ∧ Finset.image₂ (· * ·) S S = {1, cosetCycle123, cosetCycle132} := by
  decide

theorem productSetIncludesMixedSums :
    let S : Finset ℤ := {1, 2}
    S.image (fun x => x + x) = {2, 4} ∧ Finset.image₂ (· + ·) S S = {2, 3, 4} := by
  decide

-- grp.cosets.false-translates-of-any-subset-partition
theorem integerSymmetricSubsetTranslate :
    let S : Finset ℤ := {-1, 0, 1}
    S.image (fun x => 1 + x) = {0, 1, 2} ∧ S ∩ S.image (fun x => 1 + x) = {0, 1} ∧
    S.image (fun x => 1 + x) ≠ S := by
  decide

theorem translatePartitionForcesSubgroup (S : Set G) (identity : (1 : G) ∈ S)
    (partition : ∀ a : G, leftTranslate a S = S ∨ Disjoint (leftTranslate a S) S) :
    ∃ H : Subgroup G, (H : Set G) = S := by
  have absorption (a : G) (ha : a ∈ S) : leftTranslate a S = S := by
    rcases partition a with eq | disjoint
    · exact eq
    · exact (Set.disjoint_left.mp disjoint (memLeftTranslate.mpr ⟨1, identity, mul_one _⟩) ha).elim
  have inv (a : G) (ha : a ∈ S) : a⁻¹ ∈ S := by
    have one : (1 : G) ∈ leftTranslate a S := (absorption a ha).symm ▸ identity
    obtain ⟨b, hb, h⟩ := memLeftTranslate.mp one
    exact (inv_eq_of_mul_eq_one_right h) ▸ hb
  have mul (a b : G) (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
    absorption a ha ▸ memLeftTranslate.mpr ⟨b, hb, rfl⟩
  let H : Subgroup G :=
    { carrier := S
      one_mem' := identity
      mul_mem' := fun hx hy => mul _ _ hx hy
      inv_mem' := fun hx => inv _ hx }
  exact ⟨H, rfl⟩

-- grp.cosets.false-translates-of-a-submonoid-partition
theorem naturalIntegerTranslatesNest :
    (1 + ·) '' {x : ℤ | 0 ≤ x} = {x : ℤ | 1 ≤ x} ∧
    ({x : ℤ | 1 ≤ x} : Set ℤ) ⊂ {x : ℤ | 0 ≤ x} := by
  constructor
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 ≤ y at hy
      change 1 ≤ 1 + y
      omega
    · intro hx
      change 1 ≤ x at hx
      exact ⟨x - 1, by change 0 ≤ x - 1; omega, by change 1 + (x - 1) = x; omega⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      change 1 ≤ x at hx
      change 0 ≤ x
      omega
    · intro eq
      have zero : (0 : ℤ) ∈ {x : ℤ | 0 ≤ x} := by exact (le_rfl : (0 : ℤ) ≤ 0)
      have bad := eq.symm ▸ zero
      change (1 : ℤ) ≤ 0 at bad
      omega

-- grp.cosets.eg-geometric-cosets
theorem complexCircleTranslate {z : ℂ} (nz : z ≠ 0) :
    (z * ·) '' {u : ℂ | ‖u‖ = 1} = {w : ℂ | ‖w‖ = ‖z‖} := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    change ‖u‖ = 1 at hu
    change ‖z * u‖ = ‖z‖
    rw [norm_mul, hu, mul_one]
  · intro hw
    change ‖w‖ = ‖z‖ at hw
    refine ⟨w / z, ?_, ?_⟩
    · change ‖w / z‖ = 1
      rw [norm_div, hw, div_self (norm_ne_zero_iff.mpr nz)]
    · change z * (w / z) = w
      rw [mul_comm, div_mul_cancel₀ _ nz]

theorem realIntervalRepresentative (x : ℝ) :
    ∃! y : ℝ, y ∈ Set.Ico 0 1 ∧ ∃ k : ℤ, y + (k : ℝ) = x := by
  refine ⟨x - (⌊x⌋ : ℝ), ⟨⟨?_, ?_⟩, ⟨⌊x⌋, by ring⟩⟩, ?_⟩
  · linarith [Int.floor_le x]
  · linarith [Int.lt_floor_add_one x]
  · rintro y ⟨⟨hy0, hy1⟩, k, hk⟩
    have hfloor : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfloor]
    linarith

theorem complexPositiveRay (z : ℂ) :
    (z * ·) '' {u : ℂ | u.im = 0 ∧ 0 < u.re} =
      {w : ℂ | ∃ t : ℝ, 0 < t ∧ z * (t : ℂ) = w} := by
  ext w
  constructor
  · rintro ⟨u, ⟨him, hre⟩, rfl⟩
    have hu : (u.re : ℂ) = u := by apply Complex.ext <;> simp [him]
    exact ⟨u.re, hre, by rw [hu]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t : ℂ), by change ((t : ℂ).im = 0 ∧ 0 < (t : ℂ).re); simpa using ht, rfl⟩

theorem planeLineCoset (v p : ℝ × ℝ) :
    (p + ·) '' Set.range (fun t : ℝ => t • v) = Set.range (fun t : ℝ => p + t • v) := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩

theorem transversePlaneLinesMeetOnce (v w p : ℝ × ℝ)
    (nonparallel : w.1 * v.2 - w.2 * v.1 ≠ 0) :
    ∃! point : ℝ × ℝ, point ∈ Set.range (fun t : ℝ => t • w) ∧
      point ∈ Set.range (fun t : ℝ => p + t • v) := by
  let d := w.1 * v.2 - w.2 * v.1
  have dn : d ≠ 0 := nonparallel
  let t := (p.1 * v.2 - p.2 * v.1) / d
  let r := (p.1 * w.2 - p.2 * w.1) / d
  have eq : t • w = p + r • v := by
    apply Prod.ext
    · change t * w.1 = p.1 + r * v.1
      dsimp only [t, r]
      field_simp [dn]
      dsimp only [d]
      ring
    · change t * w.2 = p.2 + r * v.2
      dsimp only [t, r]
      field_simp [dn]
      dsimp only [d]
      ring
  refine ⟨t • w, ⟨⟨t, rfl⟩, ⟨r, eq.symm⟩⟩, ?_⟩
  rintro point ⟨⟨u, rfl⟩, ⟨s, he⟩⟩
  have e1 : p.1 + s * v.1 = u * w.1 := congrArg Prod.fst he
  have e2 : p.2 + s * v.2 = u * w.2 := congrArg Prod.snd he
  have eu : u = t := by
    apply (eq_div_iff nonparallel).mpr
    change u * (w.1 * v.2 - w.2 * v.1) = p.1 * v.2 - p.2 * v.1
    linear_combination -v.2 * e1 + v.1 * e2
  rw [eu]

-- x.grp.cosets.cosets.12
theorem subgroupInclusionFromCosetInclusion {H K : Subgroup G} {a b : G}
    (h : leftCoset H a ⊆ leftCoset K b) : H ≤ K := by
  have rep := (leftCosetRepresentative K b a).mpr (h (leftCosetContainsRepresentative H a))
  rw [rep] at h
  exact (leftTranslationPreservesInclusion a H K).mp h

theorem subgroupEqualityFromCosetEquality {H K : Subgroup G} {a b : G}
    (h : leftCoset H a = leftCoset K b) : H = K :=
  le_antisymm (subgroupInclusionFromCosetInclusion h.le)
    (subgroupInclusionFromCosetInclusion h.ge)

theorem sameRepresentativeCosetIntersection (H K : Subgroup G) (a : G) :
    leftCoset H a ∩ leftCoset K a = leftCoset (H ⊓ K) a := by
  ext x
  rw [Set.mem_inter_iff, leftCosetMembership, leftCosetMembership, leftCosetMembership]
  rfl

theorem conjugatedSetIsSubgroup (H : Subgroup G) (a : G) :
    ∃ K : Subgroup G, (K : Set G) = rightTranslate (leftTranslate a H) a⁻¹ ∧
      rightCoset K a = leftCoset H a := by
  let S := rightTranslate (leftTranslate a H) a⁻¹
  have member {x : G} : x ∈ S ↔ ∃ h ∈ H, a * h * a⁻¹ = x := by
    change x ∈ rightTranslate (leftTranslate a H) a⁻¹ ↔ _
    rw [memRightTranslate]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨h, hh, rfl⟩ := memLeftTranslate.mp hy
      exact ⟨h, hh, hx⟩
    · rintro ⟨h, hh, hx⟩
      exact ⟨a * h, memLeftTranslate.mpr ⟨h, hh, rfl⟩, hx⟩
  let K := Subgroup.ofDiv S ⟨1, member.mpr ⟨1, H.one_mem, by simp⟩⟩ (by
    intro x hx y hy
    obtain ⟨h, hh, rfl⟩ := member.mp hx
    obtain ⟨k, hk, rfl⟩ := member.mp hy
    exact member.mpr ⟨h * k⁻¹, H.mul_mem hh (H.inv_mem hk), by group⟩)
  refine ⟨K, rfl, ?_⟩
  change rightTranslate (rightTranslate (leftTranslate a H) a⁻¹) a = leftTranslate a H
  rw [rightTranslationsAssociate, inv_mul_cancel, (setTranslationIdentities _).2]

theorem symmetricThreeConjugateCoset :
    cosetLeftList cosetSwap13 ({1, cosetSwap12} : Finset CosetS3) =
      cosetRightList ({1, cosetSwap23} : Finset CosetS3) cosetSwap13 := by decide

-- x.grp.cosets.cosets.13
theorem setProductsDistributeOverUnion (S T U : Set G) :
    S * (T ∪ U) = S * T ∪ S * U ∧ (T ∪ U) * S = T * S ∪ U * S := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp hx
      rcases hy with ht | hu
      · exact Or.inl (Set.mul_mem_mul hs ht)
      · exact Or.inr (Set.mul_mem_mul hs hu)
    · rintro (ht | hu)
      · obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp ht
        exact Set.mul_mem_mul hs (Or.inl hy)
      · obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp hu
        exact Set.mul_mem_mul hs (Or.inr hy)
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, s, hs, rfl⟩ := Set.mem_mul.mp hx
      rcases hy with ht | hu
      · exact Or.inl (Set.mul_mem_mul ht hs)
      · exact Or.inr (Set.mul_mem_mul hu hs)
    · rintro (ht | hu)
      · obtain ⟨y, hy, s, hs, rfl⟩ := Set.mem_mul.mp ht
        exact Set.mul_mem_mul (Or.inl hy) hs
      · obtain ⟨y, hy, s, hs, rfl⟩ := Set.mem_mul.mp hu
        exact Set.mul_mem_mul (Or.inr hy) hs

theorem setProductIntersectionInclusions (S T U : Set G) :
    S * (T ∩ U) ⊆ (S * T) ∩ (S * U) ∧ (T ∩ U) * S ⊆ (T * S) ∩ (U * S) := by
  constructor
  · intro x hx
    obtain ⟨s, hs, y, hy, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨Set.mul_mem_mul hs hy.1, Set.mul_mem_mul hs hy.2⟩
  · intro x hx
    obtain ⟨y, hy, s, hs, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨Set.mul_mem_mul hy.1 hs, Set.mul_mem_mul hy.2 hs⟩

theorem leftTranslationPreservesIntersection (a : G) (T U : Set G) :
    leftTranslate a (T ∩ U) = leftTranslate a T ∩ leftTranslate a U := by
  apply Set.Subset.antisymm (setProductIntersectionInclusions ({a} : Set G) T U).1
  intro x hx
  obtain ⟨t, ht, he⟩ := memLeftTranslate.mp hx.1
  obtain ⟨u, hu, he'⟩ := memLeftTranslate.mp hx.2
  have equal := mul_left_cancel (he.trans he'.symm)
  exact memLeftTranslate.mpr ⟨t, ⟨ht, equal.symm ▸ hu⟩, he⟩

section ExerciseChecks

open Finset
open scoped Pointwise

-- x.grp.cosets.cosets.01(a), list and partition the translates by direct addition.
theorem exerciseResidueCosetsTwelve :
    ((Finset.range 3).image (fun k => k • (8 : ZMod 12))) = {0, 4, 8} ∧
    (([0, 1, 2, 3] : List (ZMod 12)).map (fun a =>
      ({0, 4, 8} : Finset (ZMod 12)).image (a + ·))) =
        [{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}] ∧
    (∀ a : ZMod 12, ∃! r : Fin 4, a ∈ ({0, 4, 8} : Finset (ZMod 12)).image
      (fun z => (r.val : ZMod 12) + z)) := by
  refine ⟨by decide, by decide, fun a => ?_⟩
  let choices (a : ZMod 12) := (univ : Finset (Fin 4)).filter (fun r =>
    a ∈ ({0, 4, 8} : Finset (ZMod 12)).image (fun z => (r.val : ZMod 12) + z))
  have counts : ∀ a, (choices a).card = 1 := by decide
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (counts a)
  have iffMem (i : Fin 4) : a ∈ ({0, 4, 8} : Finset (ZMod 12)).image
      (fun z => (i.val : ZMod 12) + z) ↔ i = r := by
    have mem : i ∈ choices a ↔ i ∈ ({r} : Finset (Fin 4)) := by rw [hr]
    simpa [choices] using mem
  exact ⟨r, (iffMem r).mpr rfl, fun i h => (iffMem i).mp h⟩

private def exerciseUnitResidues (n : ℕ) : Finset ℕ :=
  (range n).filter (fun a => a.Coprime n)

-- x.grp.cosets.cosets.01(b), the stated candidate meets two cosets twice.
theorem exerciseUnitCosetsFifteen :
    exerciseUnitResidues 15 = {1, 2, 4, 7, 8, 11, 13, 14} ∧
    (4 : ZMod 15) * 4 = 1 ∧
    (([1, 2, 7, 11] : List (ZMod 15)).map (fun a =>
      ({1, 4} : Finset (ZMod 15)).image (a * ·))) =
        [{1, 4}, {2, 8}, {7, 13}, {11, 14}] ∧
    (({1, 2, 4, 8} : Finset ℕ) ∩ {1, 4}).card = 2 ∧
    Disjoint ({1, 2, 4, 8} : Finset ℕ) {7, 13} := by
  decide

private abbrev ExerciseS3 := Equiv.Perm (Fin 3)
private def exerciseSwap12 : ExerciseS3 := Equiv.swap 0 1
private def exerciseSwap13 : ExerciseS3 := Equiv.swap 0 2
private def exerciseSwap23 : ExerciseS3 := Equiv.swap 1 2
private def exerciseCycle123 : ExerciseS3 := exerciseSwap12 * exerciseSwap23
private def exerciseCycle132 : ExerciseS3 := exerciseCycle123⁻¹
private def exerciseCosetsH : Finset ExerciseS3 := {1, exerciseSwap12}
private def exerciseCosetsK : Finset ExerciseS3 := {1, exerciseSwap13}

-- x.grp.cosets.cosets.02, multiply the two sets in both orders.
theorem exerciseSetProductsInS3 :
    exerciseCosetsK * exerciseCosetsH = {1, exerciseSwap12, exerciseSwap13, exerciseCycle123} ∧
    exerciseCosetsH * exerciseCosetsK = {1, exerciseSwap12, exerciseSwap13, exerciseCycle132} ∧
    exerciseCosetsK * exerciseCosetsH =
      exerciseCosetsH ∪ exerciseCosetsH.image (exerciseSwap13 * ·) ∧
    Disjoint exerciseCosetsH (exerciseCosetsH.image (exerciseSwap13 * ·)) ∧
    (exerciseCosetsK * exerciseCosetsH).card = 2 * exerciseCosetsH.card ∧
    exerciseSwap12 * exerciseSwap13 ∉ exerciseCosetsK * exerciseCosetsH ∧
    exerciseCosetsH.image (exerciseSwap13 * ·) ∩ (exerciseCosetsH * exerciseCosetsK) =
      {exerciseSwap13} ∧
    ((univ : Finset ExerciseS3).image (fun a => exerciseCosetsH.image (a * ·))).card = 3 ∧
    (((univ : Finset ExerciseS3).image (fun a => exerciseCosetsH.image (a * ·))).filter
      (fun C => ¬ Disjoint C (exerciseCosetsH * exerciseCosetsK))).card = 3 := by decide

-- x.grp.cosets.cosets.03(b,d), the failures of two almost identical left-coset statements.
theorem exerciseLeftCosetFailuresInS3 :
    exerciseCosetsH.image (exerciseSwap13 * ·) = exerciseCosetsH.image (exerciseCycle123 * ·) ∧
    exerciseCosetsH.image (exerciseSwap13⁻¹ * ·) ≠ exerciseCosetsH.image (exerciseCycle123⁻¹ * ·) ∧
    exerciseCosetsH.image (exerciseSwap12 * ·) = exerciseCosetsH ∧
    exerciseCosetsH.image (exerciseSwap13 * ·) ≠
      exerciseCosetsH.image ((exerciseSwap12 * exerciseSwap13) * ·) := by
  decide

-- x.grp.cosets.cosets.04, recover the representative from an identity in the coset.
theorem exerciseRepresentativeFromIdentity {G : Type*} [Group G] (H : Subgroup G) (a : G) :
    (∃ h ∈ H, a * h = 1) ↔ a ∈ H := by
  constructor
  · rintro ⟨h, hh, prod⟩
    have inverse : a = h⁻¹ := by
      calc
        a = (a * h) * h⁻¹ := by simp [mul_assoc]
        _ = h⁻¹ := by rw [prod, one_mul]
    rw [inverse]
    exact H.inv_mem hh
  · intro ha
    exact ⟨a⁻¹, H.inv_mem ha, mul_inv_cancel a⟩

-- x.grp.cosets.cosets.05, distinguish powers of single elements from set products.
theorem exerciseSetPowersInS3 :
    let S : Finset ExerciseS3 := {exerciseSwap12, exerciseSwap13}
    S.image (· ^ 2) = {1} ∧
    S * S = {1, exerciseCycle123, exerciseCycle132} ∧
    S * (S * S) = {exerciseSwap12, exerciseSwap13, exerciseSwap23} ∧
    S.image (· ^ 3) = S ∧
    (∀ a ∈ S * S, ∀ b ∈ S * S, a * b ∈ S * S) := by decide

-- x.grp.cosets.cosets.06(a)
theorem exerciseQuaternionCosets :
    let i : QuaternionGroup 2 := QuaternionGroup.a 1
    let j : QuaternionGroup 2 := QuaternionGroup.xa 0
    let k := i * j
    let H : Finset (QuaternionGroup 2) := {1, i, i ^ 2, i ^ 3}
    let C : Finset (QuaternionGroup 2) := {j, j⁻¹, k, k⁻¹}
    H.image (j * ·) = C ∧ H.image (· * j) = C ∧
    H.card = 4 ∧ C.card = 4 ∧ Disjoint H C ∧ H ∪ C = univ := by
  decide

private def exerciseThreeCycle (a b c : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.swap a b * Equiv.swap b c

private def exerciseDoubleSwap (a b c d : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.swap a b * Equiv.swap c d

-- x.grp.cosets.cosets.06(b)
set_option maxRecDepth 8192 in
theorem exerciseAlternatingFourCosetTables :
    let cycle := exerciseThreeCycle 0 1 2
    let H : Finset (Equiv.Perm (Fin 4)) := {1, cycle, cycle⁻¹}
    let x := exerciseDoubleSwap 0 1 2 3
    let y := exerciseDoubleSwap 0 2 1 3
    let z := exerciseDoubleSwap 0 3 1 2
    let reps := [1, x, y, z]
    let lefts := reps.map (fun a => H.image (a * ·))
    let rights := reps.map (fun a => H.image (· * a))
    lefts = [H,
      {x, exerciseThreeCycle 1 3 2, exerciseThreeCycle 0 3 2},
      {y, exerciseThreeCycle 0 3 1, exerciseThreeCycle 1 2 3},
      {z, exerciseThreeCycle 0 2 3, exerciseThreeCycle 0 1 3}] ∧
    rights = [H,
      {x, exerciseThreeCycle 0 2 3, exerciseThreeCycle 1 2 3},
      {y, exerciseThreeCycle 0 1 3, exerciseThreeCycle 1 3 2},
      {z, exerciseThreeCycle 0 3 1, exerciseThreeCycle 0 3 2}] ∧
    lefts.toFinset ∩ rights.toFinset = {H} ∧
    lefts.map (fun C => (C ∩ reps.toFinset).card) = [1, 1, 1, 1] ∧
    rights.map (fun C => (C ∩ reps.toFinset).card) = [1, 1, 1, 1] := by
  decide

-- x.grp.cosets.cosets.03(a,c), translate the same membership test.
theorem exercisePreservedCosetEqualities {G : Type*} [Group G] (H : Subgroup G)
    {a b : G} (c : G) (eq : leftCoset H a = leftCoset H b) :
    rightCoset H a⁻¹ = rightCoset H b⁻¹ ∧ leftCoset H (c * a) = leftCoset H (c * b) := by
  have membership := (leftCosetEquality H a b).mp eq
  refine ⟨(rightCosetEquality H a⁻¹ b⁻¹).mpr (by simpa using membership),
    (leftCosetEquality H (c * a) (c * b)).mpr ?_⟩
  simpa [mul_assoc] using membership

-- x.grp.cosets.cosets.04, the converse identifies the coset with the subgroup.
theorem exerciseCosetSubgroupExactlyForMembers {G : Type*} [Group G] (H : Subgroup G) (a : G) :
    (∃ K : Subgroup G, (K : Set G) = leftCoset H a) ↔ a ∈ H := by
  constructor
  · rintro ⟨K, eq⟩
    have member : 1 ∈ leftCoset H a := eq ▸ K.one_mem
    have inverse := (leftCosetMembership H a 1).mp member
    simpa using H.inv_mem inverse
  · intro member
    refine ⟨H, ?_⟩
    have eq := (leftCosetEquality H 1 a).mpr (by simpa using member)
    rw [← eq]
    ext x
    rw [leftCosetMembership]
    simp

-- x.grp.cosets.cosets.06(b), the same representative works on both sides if any does.
theorem exerciseCommonCosetUsesSameRepresentative {G : Type*} [Group G] (H : Subgroup G)
    (a : G) : (∃ b, leftCoset H a = rightCoset H b) ↔ leftCoset H a = rightCoset H a := by
  constructor
  · rintro ⟨b, eq⟩
    have member : a ∈ leftCoset H a := (leftCosetMembership H a a).mpr (by simp)
    rw [eq] at member
    have h := (rightCosetEquality H a b).mpr ((rightCosetMembership H b a).mp member)
    exact eq.trans h.symm
  · exact fun eq => ⟨a, eq⟩

end ExerciseChecks

end Arche.Lessons.Cosets.BasicCosets
