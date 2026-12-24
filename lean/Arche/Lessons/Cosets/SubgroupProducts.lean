import Mathlib

namespace Arche.Lessons.Cosets.SubgroupProducts

open Finset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.product-set.proof-unwind-the-definitions
theorem productSetAssociativeByElements (S T U : Set G) : (S * T) * U = S * (T * U) := by
  ext a
  constructor
  · intro h
    obtain ⟨st, hst, u, hu, rfl⟩ := Set.mem_mul.mp h
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hst
    rw [mul_assoc]
    exact Set.mul_mem_mul hs (Set.mul_mem_mul ht hu)
  · intro h
    obtain ⟨s, hs, tu, htu, rfl⟩ := Set.mem_mul.mp h
    obtain ⟨t, ht, u, hu, rfl⟩ := Set.mem_mul.mp htu
    rw [← mul_assoc]
    exact Set.mul_mem_mul (Set.mul_mem_mul hs ht) hu

theorem productSetInverseByElements (S T : Set G) : (S * T)⁻¹ = T⁻¹ * S⁻¹ := by
  ext a
  constructor
  · intro h
    obtain ⟨s, hs, t, ht, eq⟩ := Set.mem_mul.mp (Set.mem_inv.mp h)
    apply Set.mem_mul.mpr
    refine ⟨t⁻¹, by simpa using ht, s⁻¹, by simpa using hs, ?_⟩
    rw [← mul_inv_rev, eq, inv_inv]
  · intro h
    obtain ⟨t, ht, s, hs, rfl⟩ := Set.mem_mul.mp h
    apply Set.mem_inv.mpr
    rw [mul_inv_rev]
    exact Set.mul_mem_mul (Set.mem_inv.mp hs) (Set.mem_inv.mp ht)

theorem productSubgroupIdempotentByElements (H : Subgroup G) :
    (H : Set G) * (H : Set G) = H ∧ (H : Set G)⁻¹ = H := by
  refine ⟨?_, ?_⟩
  · ext a
    refine ⟨?_, fun ha => Set.mem_mul.mpr ⟨a, ha, 1, H.one_mem, mul_one _⟩⟩
    intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
    exact H.mul_mem hx hy
  · ext a
    refine ⟨fun h => ?_, fun h => Set.mem_inv.mpr (H.inv_mem h)⟩
    simpa using H.inv_mem (Set.mem_inv.mp h)

-- grp.cosets.product-fibres.proof-solve-for-the-overlap
theorem productEqualityThroughOverlap {H K : Subgroup G} (h h' : H) (k k' : K) :
    (h : G) * k = (h' : G) * k' ↔
      ∃ x : ↥(H ⊓ K), (h' : G) = h * x ∧ (k' : G) = (x : G)⁻¹ * k := by
  constructor
  · intro eq
    let x := (h : G)⁻¹ * h'
    have hmem : x ∈ H := H.mul_mem (H.inv_mem h.property) h'.property
    have e : (k : G) * (k' : G)⁻¹ = x := calc
      (k : G) * (k' : G)⁻¹ = (h : G)⁻¹ * (h * k) * (k' : G)⁻¹ := by simp
      _ = x := by rw [eq]; simp [x, mul_assoc]
    have kmem : x ∈ K := e ▸ K.mul_mem k.property (K.inv_mem k'.property)
    refine ⟨⟨x, hmem, kmem⟩, ?_, ?_⟩
    · change (h' : G) = h * ((h : G)⁻¹ * h')
      rw [mul_inv_cancel_left]
    · change (k' : G) = x⁻¹ * k
      rw [← e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨x, hx, hk⟩
    rw [hx, hk, mul_assoc (h : G), mul_inv_cancel_left]

private def pairProduct (H K : Subgroup G) (hk : H × K) :
    ((H : Set G) * (K : Set G) : Set G) :=
  ⟨(hk.1 : G) * hk.2, Set.mul_mem_mul hk.1.property hk.2.property⟩

noncomputable def productFibreByOverlap (H K : Subgroup G) (h : H) (k : K) :
    (H ⊓ K : Subgroup G) ≃ {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} := by
  let transform (x : ↥(H ⊓ K)) : {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} :=
    ⟨(⟨(h : G) * x, H.mul_mem h.property x.property.1⟩,
      ⟨(x : G)⁻¹ * k, K.mul_mem (K.inv_mem x.property.2) k.property⟩),
      Subtype.ext (by simp [pairProduct, mul_assoc])⟩
  apply Equiv.ofBijective transform
  constructor
  · intro x y heq
    have one : (h : G) * x = (h : G) * y :=
      congrArg (fun q : {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} =>
        (q.val.1 : G)) heq
    exact Subtype.ext (mul_left_cancel one)
  · intro y
    have eq : (h : G) * k = (y.val.1 : G) * y.val.2 :=
      (congrArg (fun z : ((H : Set G) * (K : Set G) : Set G) => z.val) y.property).symm
    obtain ⟨x, hx, hk⟩ := (productEqualityThroughOverlap h y.val.1 k y.val.2).mp eq
    exact ⟨x, Subtype.ext (Prod.ext (Subtype.ext hx.symm) (Subtype.ext hk.symm))⟩

-- grp.cosets.product-formula.proof-fibres-of-multiplication
theorem productCountByMultiplicationFibres (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card H * Nat.card K = ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) ∧
    ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) := by
  classical
  let S := (H : Set G) * (K : Set G)
  have onto : Function.Surjective (pairProduct H K) := by
    intro x
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp x.property
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), Subtype.ext eq⟩
  let : Finite S := Finite.of_surjective (pairProduct H K) onto
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (H × K) := Fintype.ofFinite _
  have fibre (x : S) : Nat.card {p : H × K // pairProduct H K p = x} =
      Nat.card (H ⊓ K : Subgroup G) := by
    obtain ⟨⟨h, k⟩, rfl⟩ := onto x
    exact Nat.card_congr (productFibreByOverlap H K h k).symm
  have count : Nat.card H * Nat.card K = S.ncard * Nat.card (H ⊓ K : Subgroup G) := by
    change Nat.card H * Nat.card K = Nat.card S * Nat.card (H ⊓ K : Subgroup G)
    rw [← Nat.card_prod, Nat.card_congr (Equiv.sigmaFiberEquiv (pairProduct H K)).symm]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, fibre, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  refine ⟨count, ?_⟩
  have : Finite (H ⊓ K : Subgroup G) :=
    Finite.of_injective (fun x : ↥(H ⊓ K) => (⟨x.val, x.property.1⟩ : H))
      (fun a b eq => Subtype.ext (congrArg (fun h : H => h.val) eq))
  rw [count, Nat.mul_div_cancel _ Nat.card_pos]

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.product-formula.proof-count-cosets-of-k-in-hk
private theorem cosetPreimageOfSubgroupImage (H K : Subgroup G) :
    (QuotientGroup.mk : G → G ⧸ K) ⁻¹'
        ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) =
      (H : Set G) * (K : Set G) := by
  ext x
  constructor
  · rintro ⟨h, hh, eq⟩
    have hk : h⁻¹ * x ∈ K := QuotientGroup.eq.mp eq
    exact Set.mem_mul.mpr ⟨h, hh, h⁻¹ * x, hk, by simp⟩
  · intro hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨h, hh, QuotientGroup.eq.mpr (by simpa using hk)⟩

noncomputable def cosetsInProductByIntersection (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) := by
  let f : H ⧸ K.subgroupOf H → ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) :=
    Quotient.lift (fun h : H => ⟨(h.val : G ⧸ K), h.val, h.property, rfl⟩)
      (fun a b hab => by
        apply Subtype.ext
        apply QuotientGroup.eq.mpr
        exact (QuotientGroup.leftRel_apply (s := K.subgroupOf H)).mp hab)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro eq
    apply QuotientGroup.eq.mpr
    have eq' : (QuotientGroup.mk (s := K) _) = QuotientGroup.mk _ :=
      congrArg Subtype.val eq
    exact (QuotientGroup.eq (s := K)).mp eq'
  · rintro ⟨q, h, hh, rfl⟩
    exact ⟨QuotientGroup.mk (⟨h, hh⟩ : H), rfl⟩

theorem productCountByCosets (H K : Subgroup G) [Finite H] [Finite K] :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K ∧
    ((H : Set G) * (K : Set G)).ncard =
      Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) := by
  let I := (H : Set G).image (QuotientGroup.mk : G → G ⧸ K)
  let eq := QuotientGroup.preimageMkEquivSubgroupProdSet K I
  have blocks : ((H : Set G) * (K : Set G)).ncard =
      Nat.card K * Nat.card (H ⧸ K.subgroupOf H) := by
    change Nat.card ↥((H : Set G) * (K : Set G)) = _
    rw [← cosetPreimageOfSubgroupImage, Nat.card_congr eq, Nat.card_prod,
      Nat.card_congr (cosetsInProductByIntersection H K).symm]
  let e : ↥(K.subgroupOf H) ≃ ↥(H ⊓ K : Subgroup G) :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have lagrange := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
  rw [Nat.card_congr e] at lagrange
  have count : ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
    rw [blocks, mul_assoc, ← lagrange, mul_comm]
  let : Finite (H ⊓ K : Subgroup G) := Finite.of_equiv _ e
  exact ⟨count, by rw [← count, Nat.mul_div_cancel _ Nat.card_pos]⟩

private theorem productSubsetJoin (H K : Subgroup G) :
    (H : Set G) * (K : Set G) ⊆ (↑(H ⊔ K) : Set G) := by
  intro x hx
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
  exact (H ⊔ K).mul_mem ((le_sup_left : H ≤ H ⊔ K) hh) ((le_sup_right : K ≤ H ⊔ K) hk)

private theorem productSubgroupIsJoin {H K X : Subgroup G}
    (eq : (X : Set G) = (H : Set G) * (K : Set G)) : X = H ⊔ K := by
  apply le_antisymm
  · intro x hx
    exact productSubsetJoin H K (eq ▸ hx)
  · apply sup_le
    · intro h hh
      change h ∈ (X : Set G)
      rw [eq]
      exact Set.mem_mul.mpr ⟨h, hh, 1, K.one_mem, mul_one _⟩
    · intro k hk
      change k ∈ (X : Set G)
      rw [eq]
      exact Set.mem_mul.mpr ⟨1, H.one_mem, k, hk, one_mul _⟩

private theorem invertProduct (H K : Subgroup G) :
    ((H : Set G) * (K : Set G))⁻¹ = (K : Set G) * (H : Set G) := by
  rw [mul_inv_rev]
  simp

private theorem inversionProofSubgroup (H K : Subgroup G)
    (comm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ∃ X : Subgroup G, (X : Set G) = (H : Set G) * (K : Set G) := by
  have idempotent : ((H : Set G) * (K : Set G)) * ((H : Set G) * (K : Set G)) =
      (H : Set G) * (K : Set G) := calc
    _ = (H : Set G) * ((K : Set G) * (H : Set G)) * (K : Set G) := by simp [mul_assoc]
    _ = ((H : Set G) * (H : Set G)) * ((K : Set G) * (K : Set G)) := calc
      _ = (H : Set G) * ((H : Set G) * (K : Set G)) * (K : Set G) :=
        congrArg (fun T => (H : Set G) * T * (K : Set G)) comm.symm
      _ = _ := by simp only [mul_assoc]
    _ = _ := by simp
  have inverted : ((H : Set G) * (K : Set G))⁻¹ = (H : Set G) * (K : Set G) :=
    (invertProduct H K).trans comm.symm
  exact ⟨{ carrier := (H : Set G) * (K : Set G)
           one_mem' := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
           mul_mem' := fun hx hy => idempotent ▸ Set.mul_mem_mul hx hy
           inv_mem' := fun hx => inverted ▸ Set.inv_mem_inv.mpr hx }, rfl⟩

private theorem inversionProofNecessary {H K X : Subgroup G}
    (eq : (X : Set G) = (H : Set G) * (K : Set G)) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := calc
  _ = (X : Set G) := eq.symm
  _ = (X : Set G)⁻¹ := by simp
  _ = _ := by rw [eq, invertProduct]

-- grp.cosets.product-is-subgroup.proof-inversion-swaps-the-factors
theorem productSubgroupByInversion (H K : Subgroup G) :
    let E := (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)
    ((∃ X : Subgroup G, (X : Set G) = (H : Set G) * (K : Set G)) ↔ E) ∧
    (((K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G)) ↔ E) ∧
    (((H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G)) ↔ E) ∧
    ((∃ X : Subgroup G, (X : Set G) = (K : Set G) * (H : Set G)) ↔ E) ∧
    (E → (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G)) := by
  dsimp
  have reverseByInv {A B : Subgroup G} (h : (A : Set G) * (B : Set G) ⊆ (B : Set G) * (A : Set G)) :
      (B : Set G) * (A : Set G) ⊆ (A : Set G) * (B : Set G) := by
    have inverted : ((A : Set G) * (B : Set G))⁻¹ ⊆ ((B : Set G) * (A : Set G))⁻¹ :=
      fun x hx => Set.mem_inv.mpr (h (Set.mem_inv.mp hx))
    simpa only [invertProduct] using inverted
  refine ⟨⟨fun ⟨X, eq⟩ => inversionProofNecessary eq, inversionProofSubgroup H K⟩,
    ⟨fun h => Set.Subset.antisymm (reverseByInv h) h, fun h => h.ge⟩,
    ⟨fun h => Set.Subset.antisymm h (reverseByInv h), fun h => h.le⟩,
    ⟨fun ⟨X, eq⟩ => (inversionProofNecessary eq).symm, fun h => inversionProofSubgroup K H h.symm⟩, ?_⟩
  intro h
  obtain ⟨X, eq⟩ := inversionProofSubgroup H K h
  rwa [← productSubgroupIsJoin eq]

private theorem subgroupProductForcesReverse {A B X : Subgroup G}
    (eq : (X : Set G) = (A : Set G) * (B : Set G)) :
    (B : Set G) * (A : Set G) ⊆ (A : Set G) * (B : Set G) := by
  intro x hx
  obtain ⟨b, hb, a, ha, rfl⟩ := Set.mem_mul.mp hx
  have inv : a⁻¹ * b⁻¹ ∈ (X : Set G) := by
    rw [eq]
    exact Set.mul_mem_mul (A.inv_mem ha) (B.inv_mem hb)
  have mem : (a⁻¹ * b⁻¹)⁻¹ ∈ (X : Set G) := X.inv_mem inv
  rwa [mul_inv_rev, inv_inv, inv_inv, eq] at mem

private theorem oneStepProduct (A B : Subgroup G)
    (h : (B : Set G) * (A : Set G) ⊆ (A : Set G) * (B : Set G)) :
    (∃ X : Subgroup G, (X : Set G) = (A : Set G) * (B : Set G)) ∧
      (A : Set G) * (B : Set G) ⊆ (B : Set G) * (A : Set G) := by
  let S := (A : Set G) * (B : Set G)
  have one : (1 : G) ∈ S := Set.mem_mul.mpr ⟨1, A.one_mem, 1, B.one_mem, one_mul _⟩
  have step (x y : G) (hx : x ∈ S) (hy : y ∈ S) : x * y⁻¹ ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Set.mem_mul.mp hy
    have middle := h (Set.mul_mem_mul (B.mul_mem hb (B.inv_mem hb')) (A.inv_mem ha'))
    obtain ⟨u, hu, v, hv, e⟩ := Set.mem_mul.mp middle
    have expand : (a * b) * (a' * b')⁻¹ = a * ((b * b'⁻¹) * a'⁻¹) := by
      simp only [mul_inv_rev, mul_assoc]
    rw [expand, ← e, ← mul_assoc]
    exact Set.mul_mem_mul (A.mul_mem ha hu) hv
  let X := Subgroup.ofDiv S ⟨1, one⟩ (fun x hx y hy => step x y hx hy)
  refine ⟨⟨X, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.mp (show x⁻¹ ∈ S from X.inv_mem hx)
  have ex := congrArg Inv.inv e
  exact Set.mem_mul.mpr ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, by simpa [mul_inv_rev] using ex⟩

-- grp.cosets.product-is-subgroup.proof-one-step-test
theorem productSubgroupByOneStep (H K : Subgroup G) :
    let E := (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)
    ((∃ X : Subgroup G, (X : Set G) = (H : Set G) * (K : Set G)) ↔ E) ∧
    (((K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G)) ↔ E) ∧
    (((H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G)) ↔ E) ∧
    ((∃ X : Subgroup G, (X : Set G) = (K : Set G) * (H : Set G)) ↔ E) ∧
    (E → (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G)) := by
  dsimp
  have a {A B : Subgroup G}
      (h : ∃ X : Subgroup G, (X : Set G) = (A : Set G) * (B : Set G)) :
      (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G) := by
    obtain ⟨X, eq⟩ := h
    have need := subgroupProductForcesReverse eq
    exact Set.Subset.antisymm (oneStepProduct A B need).2 need
  refine ⟨⟨a, fun e => (oneStepProduct H K e.ge).1⟩,
    ⟨fun h => Set.Subset.antisymm (oneStepProduct H K h).2 h, fun h => h.ge⟩,
    ⟨fun h => Set.Subset.antisymm h (oneStepProduct K H h).2, fun h => h.le⟩,
    ⟨fun h => (a h).symm, fun e => (oneStepProduct K H e.le).1⟩, ?_⟩
  intro h
  obtain ⟨X, eq⟩ := (oneStepProduct H K h.ge).1
  rwa [← productSubgroupIsJoin eq]

-- grp.cosets.intersection-lower-bound.proof-product-set-fits-in-g
theorem intersectionLowerBoundByFitsInGroup [Finite G] (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card G * Nat.card (H ⊓ K : Subgroup G) ∧
    (Nat.card G < Nat.card H * Nat.card K → H ⊓ K ≠ ⊥) := by
  have le : ((H : Set G) * (K : Set G)).ncard ≤ Nat.card G := by
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have e := (productCountByCosets H K).1
  have bound := e ▸ Nat.mul_le_mul_right (Nat.card (H ⊓ K : Subgroup G)) le
  refine ⟨bound, ?_⟩
  intro big trivial
  rw [trivial, Subgroup.card_bot, mul_one] at bound
  exact big.not_ge bound

-- grp.cosets.factorisation-reverses.proof-invert
theorem factorisationReversesByInversion (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = Set.univ ↔ (K : Set G) * (H : Set G) = Set.univ := by
  constructor <;> intro eq <;> rw [← invertProduct, eq, Set.inv_univ]

-- grp.cosets.factorisation-iff-count.proof-product-formula
theorem factorisationIffCount [Finite G] (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = Set.univ ↔
      Nat.card H * Nat.card K = Nat.card G * Nat.card (H ⊓ K : Subgroup G) := by
  rw [← (productCountByCosets H K).1]
  have pos : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
  rw [mul_left_inj' pos.ne']
  constructor
  · rintro eq
    rw [eq, Set.ncard_univ]
  · intro eq
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [eq, Set.ncard_univ]

section PermutingFamilies
-- grp.cosets.join-of-permuting-family.proof-build-up-from-pairs

variable {ι : Type*}

/-- Ordered product of the subgroup carriers selected by a list of indices. -/
def familySetProduct (H : ι → Subgroup G) : List ι → Set G
  | [] => 1
  | i :: l => (H i : Set G) * familySetProduct H l

private theorem familyProductAppend (H : ι → Subgroup G) (l m : List ι) :
    familySetProduct H (l ++ m) = familySetProduct H l * familySetProduct H m := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih => simp only [List.cons_append, familySetProduct, ih, mul_assoc]

private theorem familyProductOne (H : ι → Subgroup G) (l : List ι) :
    (1 : G) ∈ familySetProduct H l := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih =>
    exact Set.mem_mul.mpr ⟨1, (H i).one_mem, 1, ih, mul_one _⟩

private theorem familyProductContains (H : ι → Subgroup G) (l : List ι)
    {i : ι} (hi : i ∈ l) : (H i : Set G) ⊆ familySetProduct H l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    intro x hx
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Set.mem_mul.mpr ⟨x, hx, 1, familyProductOne H l, mul_one _⟩
    · exact Set.mem_mul.mpr ⟨1, (H j).one_mem, x, ih hi hx, one_mul _⟩

private theorem familyProductInside (H : ι → Subgroup G) (l : List ι) (X : Subgroup G)
    (bounds : ∀ i ∈ l, H i ≤ X) : familySetProduct H l ⊆ X := by
  induction l with
  | nil => simp [familySetProduct]
  | cons i l ih =>
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
    exact X.mul_mem (bounds i (List.mem_cons_self) ha)
      ((ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))) hb)

-- Statement 1 in both variants: a List.Perm is generated by adjacent swaps.
theorem familyProductByAdjacentSwaps (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i)
    {l m : List ι} (p : l.Perm m) : familySetProduct H l = familySetProduct H m := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [familySetProduct, ih]
  | swap i j l =>
    simp only [familySetProduct, ← mul_assoc, swap j i]
  | trans p q hp hq => exact hp.trans hq

private theorem familyProductOfSublist (H : ι → Subgroup G) {l m : List ι}
    (h : l.Sublist m) : familySetProduct H l ⊆ familySetProduct H m := by
  induction h with
  | slnil => exact Set.Subset.rfl
  | cons i h ih =>
    intro x hx
    exact Set.mem_mul.mpr ⟨1, (H i).one_mem, x, ih hx, one_mul _⟩
  | cons_cons i h ih =>
    exact Set.mul_subset_mul (Set.Subset.rfl) ih

private theorem familyProductBySupport (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i)
    {l m : List ι} (hl : l.Nodup) (hm : m.Nodup) (sub : ∀ i ∈ l, i ∈ m) :
    familySetProduct H l ⊆ familySetProduct H m := by
  classical
  let k := m.filter (fun i => decide (i ∈ l))
  have p : l.Perm k := (List.perm_ext_iff_of_nodup hl (hm.filter _)).mpr (by
    intro i
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨sub i h, h⟩, fun h => h.2⟩)
  rw [familyProductByAdjacentSwaps H swap p]
  exact familyProductOfSublist H (List.filter_sublist ..)

-- grp.cosets.join-of-permuting-family.proof-build-up-from-pairs
theorem finiteFamilyJoinByBuildingPairs (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) (l : List ι) :
    (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l := by
  have build (m : List ι) : ∃ X : Subgroup G, (X : Set G) = familySetProduct H m := by
    induction m with
    | nil => exact ⟨⊥, rfl⟩
    | cons i m ih =>
      obtain ⟨X, hX⟩ := ih
      have commute : (H i : Set G) * (X : Set G) = (X : Set G) * (H i : Set G) := by
        rw [hX]
        calc
          _ = familySetProduct H (i :: m) := rfl
          _ = familySetProduct H (m ++ [i]) :=
            familyProductByAdjacentSwaps H swap (List.perm_append_singleton i m).symm
          _ = _ := by rw [familyProductAppend]; simp [familySetProduct]
      obtain ⟨Y, hY⟩ := (productSubgroupByInversion (H i) X).1.mpr commute
      exact ⟨Y, by rw [hY, hX]; rfl⟩
  obtain ⟨X, hX⟩ := build l
  have e : (⨆ i : {i // i ∈ l}, H i.val) = X := by
    apply le_antisymm
    · apply iSup_le
      intro i x hx
      change x ∈ (X : Set G)
      rw [hX]
      exact familyProductContains H l i.property hx
    · intro x hx
      have mem : x ∈ familySetProduct H l := hX ▸ hx
      exact familyProductInside H l _ (fun i hi => le_iSup (fun j : {i // i ∈ l} => H j.val) ⟨i, hi⟩) mem
  rw [e, hX]

/-- Elements expressible using a nonempty list of distinct subgroup indices. -/
def distinctFamilyProducts (H : ι → Subgroup G) : Set G :=
  {x | ∃ l : List ι, l ≠ [] ∧ l.Nodup ∧ x ∈ familySetProduct H l}

theorem familyJoinByDirectedUnion [Nonempty ι] (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) :
    (↑(⨆ i, H i) : Set G) = distinctFamilyProducts H := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have one : (1 : G) ∈ distinctFamilyProducts H :=
    ⟨[i], by simp, by simp, familyProductOne H [i]⟩
  have step (x y : G) (hx : x ∈ distinctFamilyProducts H) (hy : y ∈ distinctFamilyProducts H) :
      x * y⁻¹ ∈ distinctFamilyProducts H := by
    obtain ⟨l, hl, hln, hx⟩ := hx
    obtain ⟨m, _, hmn, hy⟩ := hy
    let u := (l ++ m).dedup
    have nd : u.Nodup := List.nodup_dedup _
    have lu : ∀ j ∈ l, j ∈ u := fun j hj => List.mem_dedup.mpr (List.mem_append_left _ hj)
    have mu : ∀ j ∈ m, j ∈ u := fun j hj => List.mem_dedup.mpr (List.mem_append_right _ hj)
    have nonempty : u ≠ [] := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil l hl
      exact List.ne_nil_of_mem (lu z hz)
    have xu := familyProductBySupport H swap hln nd lu hx
    have yu := familyProductBySupport H swap hmn nd mu hy
    rw [← finiteFamilyJoinByBuildingPairs H swap u] at xu yu
    refine ⟨u, nonempty, nd, ?_⟩
    rw [← finiteFamilyJoinByBuildingPairs H swap u]
    exact Subgroup.mul_mem _ xu (Subgroup.inv_mem _ yu)
  let X := Subgroup.ofDiv (distinctFamilyProducts H) ⟨1, one⟩ (fun x hx y hy => step x y hx hy)
  change (↑(⨆ i, H i) : Set G) = (X : Set G)
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro j x hx
    exact ⟨[j], by simp, by simp, familyProductContains H [j] (by simp) hx⟩
  · rintro x ⟨l, _, _, hx⟩
    exact familyProductInside H l _ (fun j _ => le_iSup H j) hx

-- grp.cosets.join-of-permuting-family.proof-shorten-words
private theorem familyProductAbsorb (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) {i : ι} {l : List ι}
    (hi : i ∈ l) : (H i : Set G) * familySetProduct H l = familySetProduct H l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [familySetProduct, ← mul_assoc]
    · simp only [familySetProduct]
      rw [← mul_assoc, swap i j, mul_assoc, ih hi]

theorem familyProductsShortenByAbsorption (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) (l : List ι)
    [DecidableEq ι] : familySetProduct H l = familySetProduct H l.dedup := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases repeatIndex : i ∈ l
    · rw [List.dedup_cons_of_mem repeatIndex, familySetProduct, ih,
        familyProductAbsorb H swap (List.mem_dedup.mpr repeatIndex)]
    · rw [List.dedup_cons_of_notMem repeatIndex, familySetProduct, familySetProduct, ih]

private theorem familyProductInverse (H : ι → Subgroup G) (l : List ι)
    {x : G} (hx : x ∈ familySetProduct H l) : x⁻¹ ∈ familySetProduct H l.reverse := by
  induction l generalizing x with
  | nil => simpa [familySetProduct] using hx
  | cons i l ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    rw [mul_inv_rev, List.reverse_cons, familyProductAppend]
    exact Set.mul_mem_mul (ih hb) (familyProductContains H [i] (by simp) ((H i).inv_mem ha))

private theorem memFamilyJoinByWords (H : ι → Subgroup G) {x : G} (hx : x ∈ (⨆ i, H i)) :
    ∃ l : List ι, x ∈ familySetProduct H l := by
  rw [Subgroup.iSup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact ⟨[i], familyProductContains H [i] (by simp) hi⟩
  | one => exact ⟨[], familyProductOne H []⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨l, hl⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    refine ⟨l ++ m, ?_⟩
    rw [familyProductAppend]
    exact Set.mul_mem_mul hl hm
  | inv x hx ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l.reverse, familyProductInverse H l hl⟩

theorem familyJoinByShorteningWords [Nonempty ι] (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i) :
    (↑(⨆ i, H i) : Set G) = distinctFamilyProducts H := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext x
  constructor
  · intro hx
    obtain ⟨l, hm⟩ := memFamilyJoinByWords H hx
    by_cases he : l = []
    · have eq : x = 1 := by simpa [he, familySetProduct] using hm
      exact ⟨[i], by simp, by simp, eq ▸ familyProductOne H [i]⟩
    · refine ⟨l.dedup, ?_, List.nodup_dedup _, ?_⟩
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil l he
        exact List.ne_nil_of_mem (List.mem_dedup.mpr hz)
      · rwa [← familyProductsShortenByAbsorption H swap l]
  · rintro ⟨l, _, _, hx⟩
    exact familyProductInside H l _ (fun j _ => le_iSup H j) hx

theorem finiteFamilyJoinByShorteningWords (H : ι → Subgroup G)
    (swap : ∀ i j, (H i : Set G) * H j = (H j : Set G) * H i)
    (l : List ι) (nd : l.Nodup) (ne : l ≠ []) :
    (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) = familySetProduct H l := by
  classical
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l ne
  let : Nonempty {i // i ∈ l} := ⟨⟨i, hi⟩⟩
  have mapProduct (w : List {i // i ∈ l}) :
      familySetProduct (fun j => H j.val) w = familySetProduct H (w.map Subtype.val) := by
    induction w with
    | nil => rfl
    | cons j w ih => simp only [List.map_cons, familySetProduct, ih]
  rw [familyJoinByShorteningWords (fun j : {i // i ∈ l} => H j.val) (fun j k => swap j.val k.val)]
  apply Set.Subset.antisymm
  · rintro x ⟨w, _, hn, hx⟩
    rw [mapProduct] at hx
    have supp : ∀ j ∈ w.map Subtype.val, j ∈ l := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      exact k.property
    exact familyProductBySupport H swap (hn.map Subtype.val_injective) nd supp hx
  · intro x hx
    have supBound : familySetProduct H l ⊆ (↑(⨆ i : {i // i ∈ l}, H i.val) : Set G) :=
      familyProductInside H l _ (fun j hj => le_iSup (fun i : {i // i ∈ l} => H i.val) ⟨j, hj⟩)
    rw [familyJoinByShorteningWords (fun j : {i // i ∈ l} => H j.val) (fun j k => swap j.val k.val)] at supBound
    exact supBound hx

end PermutingFamilies

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 16. A word in the union represents every element of the join.
private theorem productJoinWords (K L : Subgroup G) {g : G} (hg : g ∈ K ⊔ L) :
    ∃ word : List G, (∀ x ∈ word, x ∈ K ∨ x ∈ L) ∧ word.prod = g := by
  rw [← Subgroup.closure_eq K, ← Subgroup.closure_eq L, ← Subgroup.closure_union] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, rfl⟩ := ihx
    obtain ⟨b, hb, rfl⟩ := ihy
    refine ⟨a ++ b, ?_, List.prod_append⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ha z hz
    · exact hb z hz
  | inv x _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    refine ⟨a.reverse.map Inv.inv, ?_, ?_⟩
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      exact (ha u (List.mem_reverse.mp hu)).imp K.inv_mem L.inv_mem
    · simpa only [List.map_reverse] using (List.prod_inv_reverse a).symm

theorem exerciseProductPermutesWithJoin (H K L : Subgroup G)
    (hk : (H : Set G) * K = (K : Set G) * H)
    (hl : (H : Set G) * L = (L : Set G) * H) :
    (H : Set G) * (↑(K ⊔ L) : Set G) = (↑(K ⊔ L) : Set G) * H := by
  let J := K ⊔ L
  have move (word : List G) (hw : ∀ x ∈ word, x ∈ K ∨ x ∈ L) :
      ∀ h ∈ H, h * word.prod ∈ (J : Set G) * H := by
    induction word with
    | nil =>
      intro h hh
      exact Set.mem_mul.mpr ⟨1, J.one_mem, h, hh, by simp⟩
    | cons x tail ih =>
      intro h hh
      have split {M : Subgroup G} (hm : x ∈ M)
          (permute : (H : Set G) * M = (M : Set G) * H) (sub : M ≤ J) :
          ∃ x' ∈ J, ∃ h' ∈ H, x' * h' = h * x := by
        have hx : h * x ∈ (H : Set G) * M :=
          Set.mem_mul.mpr ⟨h, hh, x, hm, rfl⟩
        rw [permute] at hx
        obtain ⟨x', hx', h', hh', eq⟩ := Set.mem_mul.mp hx
        exact ⟨x', sub hx', h', hh', eq⟩
      obtain ⟨x', hx', h', hh', eq⟩ := (hw x (by simp)).elim
        (fun hx => split hx hk le_sup_left) (fun hx => split hx hl le_sup_right)
      have next := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) h' hh'
      obtain ⟨j, hj, h'', hh'', eq'⟩ := Set.mem_mul.mp next
      exact Set.mem_mul.mpr ⟨x' * j, J.mul_mem hx' hj, h'', hh'', by
        rw [List.prod_cons, mul_assoc, eq', ← mul_assoc, eq, mul_assoc]⟩
  have forward : (H : Set G) * J ⊆ (J : Set G) * H := by
    intro x hx
    obtain ⟨h, hh, j, hj, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨word, hw, rfl⟩ := productJoinWords K L hj
    exact move word hw h hh
  refine Set.Subset.antisymm forward ?_
  intro x hx
  obtain ⟨j, hj, h, hh, rfl⟩ := Set.mem_mul.mp hx
  have hinv := forward (Set.mem_mul.mpr ⟨h⁻¹, H.inv_mem hh, j⁻¹, J.inv_mem hj, rfl⟩)
  obtain ⟨j', hj', h', hh', eq⟩ := Set.mem_mul.mp hinv
  refine Set.mem_mul.mpr ⟨h'⁻¹, H.inv_mem hh', j'⁻¹, J.inv_mem hj', ?_⟩
  simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv eq

-- Exercise 17. Divisibility gives the lower bound. Product cardinality gives the upper bound.
theorem exerciseProductCoprimeFiniteIndices [Finite G] (H K : Subgroup G)
    (coprime : H.index.Coprime K.index) :
    (H ⊓ K).index = H.index * K.index ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have towerH := Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  have towerK := Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have dh : H.index ∣ (H ⊓ K).index := ⟨(H ⊓ K).relIndex H, by rw [mul_comm]; exact towerH.symm⟩
  have dk : K.index ∣ (H ⊓ K).index := ⟨(H ⊓ K).relIndex K, by rw [mul_comm]; exact towerK.symm⟩
  have di := coprime.mul_dvd_of_dvd_of_dvd dh dk
  have iPos : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero (index_ne_zero_of_finite)
  have lower := Nat.le_of_dvd iPos di
  let P := (H : Set G) * (K : Set G)
  have hp : P.ncard * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K :=
    (productCountByMultiplicationFibres H K).1.symm
  have sizeBound : P.ncard ≤ Nat.card G := by simpa using Set.ncard_le_ncard (Set.subset_univ P)
  have hOrder := H.card_mul_index
  have kOrder := K.card_mul_index
  have iOrder := (H ⊓ K).card_mul_index
  have cancel (a b : ℕ) (h : a * Nat.card G ≤ b * Nat.card G) : a ≤ b :=
    Nat.le_of_mul_le_mul_right h Nat.card_pos
  have relation : P.ncard * (H.index * K.index) = (H ⊓ K).index * Nat.card G := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(H ⊓ K)))
    calc
      _ = (P.ncard * Nat.card (H ⊓ K : Subgroup G)) * (H.index * K.index) := by ac_rfl
      _ = (Nat.card H * H.index) * (Nat.card K * K.index) := by rw [hp]; ac_rfl
      _ = Nat.card G * Nat.card G := by rw [hOrder, kOrder]
      _ = (H ⊓ K).index * Nat.card G * Nat.card (H ⊓ K : Subgroup G) := by
        simp only [← iOrder]
        ac_rfl
  have upper : (H ⊓ K).index ≤ H.index * K.index := by
    apply cancel
    rw [← relation]
    simpa [mul_comm (Nat.card G)] using Nat.mul_le_mul_right (H.index * K.index) sizeBound
  have idx := le_antisymm upper lower
  refine ⟨idx, ?_⟩
  rw [← idx, mul_comm ((H ⊓ K).index)] at relation
  have equalSize : P.ncard = Nat.card G := Nat.eq_of_mul_eq_mul_right iPos relation
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ P)
  simp [equalSize]

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private def twoElementSubgroup (s : G) (square : s * s = 1) : Subgroup G where
  carrier := {1, s}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [square]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right square)

private abbrev reflectionSubgroup {n : ℕ} (a : ZMod n) : Subgroup (DihedralGroup n) :=
  twoElementSubgroup (.sr a) (DihedralGroup.sr_mul_self a)

-- Exercise 18(a). The four terms come from the two choices for each factor.
theorem exerciseReflectionProducts {n : ℕ} (a b : ZMod n) :
    (reflectionSubgroup a : Set (DihedralGroup n)) * (reflectionSubgroup b : Set (DihedralGroup n)) =
      {1, .sr a, .sr b, .r (b - a)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
    change y ∈ ({1, .sr a} : Set (DihedralGroup n)) at hy
    change z ∈ ({1, .sr b} : Set (DihedralGroup n)) at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [DihedralGroup.sr_mul_sr]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have mem {c : ZMod n} : DihedralGroup.sr c ∈ reflectionSubgroup c := Set.mem_insert_of_mem _ rfl
    rcases hx with rfl | rfl | rfl | rfl
    · exact Set.mem_mul.mpr ⟨1, (reflectionSubgroup a).one_mem, 1, (reflectionSubgroup b).one_mem, by simp⟩
    · exact Set.mem_mul.mpr ⟨.sr a, mem, 1, (reflectionSubgroup b).one_mem, by simp⟩
    · exact Set.mem_mul.mpr ⟨1, (reflectionSubgroup a).one_mem, .sr b, mem, by simp⟩
    · exact Set.mem_mul.mpr ⟨.sr a, mem, .sr b, mem, DihedralGroup.sr_mul_sr a b⟩

private theorem reflectionProductsCommuteIff {n : ℕ} {a b : ZMod n} (ab : a ≠ b) :
    ((reflectionSubgroup a : Set (DihedralGroup n)) * (reflectionSubgroup b : Set (DihedralGroup n)) =
      (reflectionSubgroup b : Set (DihedralGroup n)) * (reflectionSubgroup a : Set (DihedralGroup n))) ↔
      b - a = a - b := by
  rw [exerciseReflectionProducts, exerciseReflectionProducts]
  constructor
  · intro eq
    have last : DihedralGroup.r (b - a) ∈ ({1, .sr b, .sr a, .r (a - b)} : Set (DihedralGroup n)) := by
      rw [← eq]
      simp
    simpa [sub_eq_zero, ab.symm, ← DihedralGroup.r_zero] using last
  · intro eq
    rw [eq]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

-- Exercise 18(b). A nonzero reduced difference doubles to zero exactly at the halfway point.
theorem exerciseReflectionProductsHalfTurn {n : ℕ} [NeZero n] {a b : ZMod n} (ab : a ≠ b) :
    (∃ H : Subgroup (DihedralGroup n), (H : Set (DihedralGroup n)) =
      (reflectionSubgroup a : Set (DihedralGroup n)) * (reflectionSubgroup b : Set (DihedralGroup n))) ↔
      Even n ∧ (b - a).val = n / 2 := by
  rw [(productSubgroupByInversion (reflectionSubgroup a) (reflectionSubgroup b)).1,
    reflectionProductsCommuteIff ab]
  let d := b - a
  change d = a - b ↔ Even n ∧ d.val = n / 2
  have inv : a - b = -d := by dsimp [d]; abel
  rw [inv, eq_neg_iff_add_eq_zero]
  have lt := ZMod.val_lt d
  have pos : 0 < d.val := Nat.pos_of_ne_zero (fun z =>
    ab ((sub_eq_zero.mp ((ZMod.val_eq_zero d).mp z)).symm))
  constructor
  · intro zero
    have bound : n ≤ d.val + d.val := by
      by_contra! h
      have := ZMod.val_add_of_lt (a := d) (b := d) h
      rw [zero, ZMod.val_zero] at this
      omega
    have sub := ZMod.val_add_of_le (a := d) (b := d) bound
    rw [zero, ZMod.val_zero] at sub
    have two : d.val + d.val = n := by omega
    exact ⟨⟨d.val, two.symm⟩, by omega⟩
  · rintro ⟨⟨j, rfl⟩, half⟩
    have twice : d.val + d.val = j + j := by omega
    apply (ZMod.val_eq_zero _).mp
    rw [ZMod.val_add, twice, Nat.mod_self]

-- Exercise 19(a,b). Form the products of the indicated two-element factors explicitly.
private abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev C222 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
private abbrev E3 := Equiv.Perm (Fin 3)

private def pairFactors {F : Type*} [Group F] [DecidableEq F] (a b c : F) : Finset F :=
  ({1, a} : Finset F) * {1, b} * {1, c}

theorem exerciseThreeProductSizes :
    (pairFactors (Multiplicative.ofAdd (1, 0) : V4) (Multiplicative.ofAdd (0, 1))
      (Multiplicative.ofAdd (1, 1))).card = 4 ∧
    (pairFactors (Equiv.swap 0 1 : E3) (Equiv.swap 0 2) (Equiv.swap 1 2)).card = 6 ∧
    (pairFactors (Multiplicative.ofAdd (1, 0, 0) : C222) (Multiplicative.ofAdd (0, 1, 0))
      (Multiplicative.ofAdd (0, 0, 1))).card = 8 := by
  decide

private def reflectionTripleFibre (x : E3) : ℕ :=
  ([(1 : E3), Equiv.swap 0 1].flatMap fun h =>
    [(1 : E3), Equiv.swap 0 2].flatMap fun k =>
      [(1 : E3), Equiv.swap 1 2].map fun l => h * k * l).count x

theorem exerciseThreeProductUnequalFibres :
    reflectionTripleFibre (Equiv.swap 0 1 * Equiv.swap 0 2) = 2 ∧
    reflectionTripleFibre (Equiv.swap 0 1) = 1 := by
  decide

-- Exercise 19(c). Apply the two-factor count to HK, then to (HK)L.
theorem exercisePermutingThreeProductFormula [Finite G] (H K L : Subgroup G)
    (hk : (H : Set G) * K = (K : Set G) * H)
    (hl : (H : Set G) * L = (L : Set G) * H)
    (kl : (K : Set G) * L = (L : Set G) * K) :
    let M := H ⊔ K
    ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
      Nat.card H * Nat.card K * Nat.card L /
        (Nat.card (H ⊓ K : Subgroup G) * Nat.card (M ⊓ L : Subgroup G)) := by
  let M := H ⊔ K
  have coeM : (M : Set G) = (H : Set G) * K :=
    (productSubgroupByInversion H K).2.2.2.2 hk
  have _commute : (M : Set G) * L = (L : Set G) * M := by
    rw [coeM, mul_assoc, kl, ← mul_assoc, hl, mul_assoc]
  have p := (productCountByMultiplicationFibres H K).1
  have q := (productCountByMultiplicationFibres M L).1
  rw [← coeM] at p
  change Nat.card H * Nat.card K = Nat.card M * Nat.card (H ⊓ K : Subgroup G) at p
  change (((H : Set G) * (K : Set G)) * (L : Set G)).ncard = _
  rw [← coeM]
  rw [p, mul_right_comm, q, mul_assoc]
  rw [mul_comm (Nat.card (M ⊓ L : Subgroup G)), Nat.mul_div_cancel _ (Nat.mul_pos Nat.card_pos Nat.card_pos)]

end

section

open Subgroup Fin.NatCast
open scoped Pointwise

private abbrev symmetricStabilizer (m : ℕ) :=
  MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)

private def permBeforeLast (m : ℕ) : Fin m ≃ {i : Fin (m + 1) // i ≠ Fin.last m} where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun i := i.val.castLT (by
    obtain ⟨i, hi⟩ := i
    exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hi (Fin.ext h)))
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem symmetricStabilizerCard (m : ℕ) : Nat.card (symmetricStabilizer m) = m.factorial := by
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin (m + 1) => i ≠ Fin.last m)
  let f : {σ : Equiv.Perm (Fin (m + 1)) // ∀ i, ¬i ≠ Fin.last m → σ i = i} ≃
      symmetricStabilizer m := Equiv.subtypeEquivRight (fun σ => by
    change (∀ i, ¬i ≠ Fin.last m → σ i = i) ↔ σ (Fin.last m) = Fin.last m
    constructor
    · exact fun h => h _ (not_not_intro rfl)
    · intro h i hi
      obtain rfl : i = Fin.last m := not_not.mp hi
      exact h)
  let iso := ((Equiv.permCongr (permBeforeLast m)).trans e).trans f
  rw [Nat.card_congr iso.symm, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem rotationPowerApply (m k : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1) ^ k) i = i + (k : Fin (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

private theorem rotationOrder (m : ℕ) : orderOf (finRotate (m + 1)) = m + 1 := by
  apply (orderOf_eq_iff (Nat.succ_pos m)).mpr
  constructor
  · ext i
    simp [rotationPowerApply]
  · intro k hklt hk eq
    have e := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (Fin.last m)) eq
    rw [rotationPowerApply, Equiv.Perm.one_apply, add_eq_left] at e
    have value := congrArg Fin.val e
    simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hklt] at value
    omega

-- Exercise 14. Count the stabilizer and cycle subgroup, then use the trivial product fibres.
theorem exerciseSymmetricCycleFactorisation (m : ℕ) :
    let S := symmetricStabilizer m
    let C := zpowers (finRotate (m + 1))
    (S : Set (Equiv.Perm (Fin (m + 1)))) * (C : Set (Equiv.Perm (Fin (m + 1)))) = Set.univ ∧
    (C : Set (Equiv.Perm (Fin (m + 1)))) * (S : Set (Equiv.Perm (Fin (m + 1)))) = Set.univ ∧
    ∀ σ : Equiv.Perm (Fin (m + 1)), ∃! pair : S × Fin (m + 1),
      σ = pair.1.val * finRotate (m + 1) ^ pair.2.val := by
  classical
  let S := symmetricStabilizer m
  let c := finRotate (m + 1)
  let C := zpowers c
  have ord : orderOf c = m + 1 := rotationOrder m
  have fin : IsOfFinOrder c := orderOf_pos_iff.mp (by omega)
  have reduced (p : C) : ∃ k : Fin (m + 1), c ^ (k : ℕ) = p.val := by
    have h := fin.mem_zpowers_iff_mem_range_orderOf.mp p.property
    obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp h
    exact ⟨⟨k, by simpa [ord] using hk⟩, eq⟩
  have separates (i j : Fin (m + 1)) (h : c ^ (i : ℕ) = c ^ (j : ℕ)) : i = j := by
    have eq := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (Fin.last m)) h
    rw [show c = finRotate (m + 1) from rfl, rotationPowerApply, rotationPowerApply] at eq
    have same := add_left_cancel eq
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using congrArg Fin.val same
  have intersect : S ⊓ C = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨k, rfl⟩ := reduced ⟨x, hx.2⟩
    have fixes : (c ^ (k : ℕ)) (Fin.last m) = Fin.last m := hx.1
    have zero : k = 0 := by simpa [c, rotationPowerApply] using fixes
    simp [zero]
  have orderS : Nat.card S = m.factorial := symmetricStabilizerCard m
  have orderC : Nat.card C = m + 1 := by rw [Nat.card_zpowers, ord]
  have size := (productCountByMultiplicationFibres S C).1
  rw [intersect, Subgroup.card_bot, mul_one, orderS, orderC, mul_comm m.factorial, ← Nat.factorial_succ] at size
  have all : (S : Set (Equiv.Perm (Fin (m + 1)))) * (C : Set (Equiv.Perm (Fin (m + 1)))) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    simp [← size, Nat.card_eq_fintype_card, Fintype.card_perm]
  refine ⟨all, (factorisationReversesByInversion S C).mp all, ?_⟩
  intro σ
  have appears : σ ∈ (S : Set (Equiv.Perm (Fin (m + 1)))) * (C : Set (Equiv.Perm (Fin (m + 1)))) := by
    simp [all]
  obtain ⟨h, hh, k, hk, prod⟩ := Set.mem_mul.mp appears
  obtain ⟨i, hi⟩ := reduced ⟨k, hk⟩
  change c ^ (i : ℕ) = k at hi
  refine ⟨(⟨h, hh⟩, i), ?_, ?_⟩
  · change σ = h * c ^ (i : ℕ)
    rw [hi, prod]
  · rintro ⟨h', j⟩ hj
    change σ = h'.val * c ^ (j : ℕ) at hj
    let u : C := ⟨c ^ (j : ℕ), C.pow_mem (mem_zpowers c) _⟩
    obtain ⟨x, ex, _⟩ := (productEqualityThroughOverlap h' ⟨h, hh⟩ u ⟨k, hk⟩).mp
      (hj.symm.trans prod.symm)
    have x1 : (x : Equiv.Perm (Fin (m + 1))) = 1 := by
      have mem : (x : Equiv.Perm (Fin (m + 1))) ∈ S ⊓ C := x.property
      exact Subgroup.mem_bot.mp (intersect ▸ mem)
    have hEq : h'.val = h := by simpa only [x1, mul_one] using ex.symm
    have kEq : c ^ (j : ℕ) = c ^ (i : ℕ) := by
      rw [hi]
      exact mul_left_cancel (by simpa only [hEq] using hj.symm.trans prod.symm)
    exact Prod.ext (Subtype.ext hEq) (separates j i kEq)

-- Exercise 15. The concrete subgroups occurring in the stated classification.
open Finset in
private def q8Centre : Finset (QuaternionGroup 2) := {1, QuaternionGroup.a 2}
open Finset in
private def q8Cyclic (i : QuaternionGroup 2) : Finset (QuaternionGroup 2) :=
  (range 4).image (i ^ ·)

private theorem q8OrderFourProducts :
    ∀ x y : Fin 3, x ≠ y →
      let gens : Fin 3 → QuaternionGroup 2 := ![QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1]
      q8Cyclic (gens x) ∩ q8Cyclic (gens y) = q8Centre ∧
      q8Cyclic (gens x) * q8Cyclic (gens y) = Finset.univ := by
  decide

private def reflectionPair (a : ZMod 4) : Finset (DihedralGroup 4) := {1, .sr a}

theorem exerciseSquareReflectionPairs :
    ∀ a b : ZMod 4, reflectionPair a * reflectionPair b ≠ reflectionPair b * reflectionPair a ↔
      (b - a).val % 2 = 1 := by
  decide

theorem exerciseQuaternionThreeOrderFourProducts :
    ∀ x y : Fin 3, x ≠ y →
      let gens : Fin 3 → QuaternionGroup 2 := ![QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 1]
      q8Cyclic (gens x) * q8Cyclic (gens y) = q8Cyclic (gens y) * q8Cyclic (gens x) := by
  intro x y ne
  exact (q8OrderFourProducts x y ne).2.trans (q8OrderFourProducts y x ne.symm).2.symm

end

section

open Finset Subgroup Fin.NatCast
open scoped Pointwise

-- Exercise 14, direct recovery of the exponent from the inverse image of the last point.
theorem exerciseSymmetricCycleExponentDirect (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ∃! k : Fin (m + 1), (σ * (finRotate (m + 1) ^ (k : ℕ))⁻¹) (Fin.last m) = Fin.last m := by
  let c := finRotate (m + 1)
  have evaluate (k : Fin (m + 1)) (i : Fin (m + 1)) : (c ^ (k : ℕ)) i = i + k := by
    have e : ((k : ℕ) : Fin (m + 1)) = k := Fin.ext (by simp)
    rw [show c = finRotate (m + 1) from rfl, rotationPowerApply, e]
  have criterion (k : Fin (m + 1)) :
      (σ * (c ^ (k : ℕ))⁻¹) (Fin.last m) = Fin.last m ↔ σ⁻¹ (Fin.last m) + k = Fin.last m := by
    rw [Equiv.Perm.mul_apply, ← Equiv.Perm.eq_inv_iff_eq, eq_comm,
      Equiv.Perm.eq_inv_iff_eq, evaluate]
  refine ⟨Fin.last m - σ⁻¹ (Fin.last m), ?_, ?_⟩
  · exact (criterion _).mpr (add_sub_cancel _ _)
  · intro j hj
    have h := (criterion j).mp hj
    exact eq_sub_of_add_eq' h

private def q8Candidates : Finset (Finset (QuaternionGroup 2)) :=
  {{1}, q8Centre, q8Cyclic (.a 1), q8Cyclic (.xa 0), q8Cyclic (.xa 1), univ}

private def squareCandidates : Finset (Finset (DihedralGroup 4)) :=
  {{1}, {1, .r 2}, reflectionPair 0, reflectionPair 1, reflectionPair 2, reflectionPair 3,
    {1, .r 1, .r 2, .r 3}, {1, .r 2, .sr 0, .sr 2}, {1, .r 2, .sr 1, .sr 3}, univ}

private def finiteSubgroupCheck {F : Type*} [Group F] [DecidableEq F] (s : Finset F) : Bool :=
  decide (1 ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, x * y⁻¹ ∈ s)

private noncomputable def subgroupElems {F : Type*} [Group F] [Finite F] (H : Subgroup F) :
    Finset F := (Set.toFinite (H : Set F)).toFinset

@[simp] private theorem coeSubgroupElems {F : Type*} [Group F] [Finite F] (H : Subgroup F) :
    (subgroupElems H : Set F) = H := (Set.toFinite (H : Set F)).coe_toFinset

private lemma checkActualSubgroup {F : Type*} [Group F] [Finite F] [DecidableEq F] (H : Subgroup F) :
    finiteSubgroupCheck (subgroupElems H) = true := by
  unfold finiteSubgroupCheck
  refine @decide_eq_true _ _ ?_
  simp only [← Finset.mem_coe, coeSubgroupElems, SetLike.mem_coe]
  exact ⟨H.one_mem, fun _ hx _ hy => H.mul_mem hx (H.inv_mem hy)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem quaternionSubgroupsEnumerated : ∀ s : Finset (QuaternionGroup 2),
    finiteSubgroupCheck s → s ∈ q8Candidates := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem squareSubgroupsEnumerated : ∀ s : Finset (DihedralGroup 4),
    finiteSubgroupCheck s → s ∈ squareCandidates := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem exerciseQuaternionSubgroupsPermute (H K : Subgroup (QuaternionGroup 2)) :
    (H : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2)) =
      (K : Set (QuaternionGroup 2)) * (H : Set (QuaternionGroup 2)) := by
  classical
  have h := quaternionSubgroupsEnumerated _ (checkActualSubgroup H)
  have k := quaternionSubgroupsEnumerated _ (checkActualSubgroup K)
  have cases : ∀ s ∈ q8Candidates, ∀ t ∈ q8Candidates, s * t = t * s := by decide
  simpa only [Finset.coe_mul, coeSubgroupElems] using
    congrArg (fun s : Finset (QuaternionGroup 2) => (s : Set (QuaternionGroup 2))) (cases _ h _ k)

set_option maxRecDepth 8192 in
theorem exerciseSquareAllNonPermutingSubgroups (H K : Subgroup (DihedralGroup 4)) :
    (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) ≠
      (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) ↔
      ∃ a b : ZMod 4, subgroupElems H = reflectionPair a ∧
        subgroupElems K = reflectionPair b ∧ (b - a).val % 2 = 1 := by
  classical
  have h := squareSubgroupsEnumerated _ (checkActualSubgroup H)
  have k := squareSubgroupsEnumerated _ (checkActualSubgroup K)
  have cases : ∀ s ∈ squareCandidates, ∀ t ∈ squareCandidates, s * t ≠ t * s ↔
      ∃ a b : ZMod 4, s = reflectionPair a ∧ t = reflectionPair b ∧ (b - a).val % 2 = 1 := by decide
  have lift := cases _ h _ k
  have coeEq : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) =
      (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) ↔
      subgroupElems H * subgroupElems K = subgroupElems K * subgroupElems H := by
    simpa only [Finset.coe_mul, coeSubgroupElems] using
      (Finset.coe_inj (s₁ := subgroupElems H * subgroupElems K) (s₂ := subgroupElems K * subgroupElems H))
  rw [ne_eq, coeEq]
  exact lift

end

section

open Finset Subgroup
open scoped Pointwise

-- grp.cosets.eg-order-twenty, by the intersection lower bound and Lagrange.
theorem orderTwentyAtMostOneSubgroupOfOrderFive {G : Type*} [Group G] [Finite G]
    (cardG : Nat.card G = 20) (P Q : Subgroup G) (hp : Nat.card P = 5) (hq : Nat.card Q = 5) : P = Q := by
  have bound := (intersectionLowerBoundByFitsInGroup P Q).1
  have dvd : Nat.card (P ⊓ Q : Subgroup G) ∣ Nat.card P :=
    Subgroup.card_dvd_of_le inf_le_left
  rw [hp, Nat.dvd_prime (by decide : Nat.Prime 5)] at dvd
  rcases dvd with size | size
  · rw [hp, hq, cardG, size] at bound
    omega
  · have eqP : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have leQ : P ≤ Q := eqP ▸ inf_le_right
    exact Subgroup.eq_of_le_of_card_ge leQ (by omega)

private abbrev SubgroupProductsS3 := Equiv.Perm (Fin 3)
private def productSwap12 : SubgroupProductsS3 := Equiv.swap 0 1
private def productSwap13 : SubgroupProductsS3 := Equiv.swap 0 2
private def productSwap23 : SubgroupProductsS3 := Equiv.swap 1 2
private def productCycle123 : SubgroupProductsS3 := productSwap12 * productSwap23

-- grp.cosets.eg-products-in-s3. Enumerate the subgroup carriers, then multiply them.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem allProductsInS3 :
    let T : Fin 3 → Finset SubgroupProductsS3 :=
      ![{1, productSwap23}, {1, productSwap13}, {1, productSwap12}]
    let A : Finset SubgroupProductsS3 := {1, productCycle123, productCycle123⁻¹}
    let U : Finset SubgroupProductsS3 := univ
    let carriers : Finset (Finset SubgroupProductsS3) := { {1}, T 0, T 1, T 2, A, U }
    (∀ S : Finset SubgroupProductsS3,
      (1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) ↔ S ∈ carriers) ∧
    (∀ S ∈ carriers, ({1} : Finset SubgroupProductsS3) * S = S ∧ S * {1} = S ∧
      U * S = U ∧ S * U = U ∧ S * S = S) ∧
    (∀ i j : Fin 3, i ≠ j → T i ∩ T j = {1} ∧ (T i * T j).card = 4 ∧
      T i * T j ≠ T j * T i) ∧
    (∀ i : Fin 3, T i ∩ A = {1} ∧ T i * A = U ∧ A * T i = U) := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide⟩
  · decide
  · intro S h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- grp.cosets.false-product-is-subgroup, false-permuting-means-commuting,
-- false-order-of-product-divides, and the opening pair.
theorem threeExplicitS3Witnesses :
    let H : Finset SubgroupProductsS3 := {1, productSwap12}
    let K : Finset SubgroupProductsS3 := {1, productSwap13}
    let A : Finset SubgroupProductsS3 := {1, productCycle123, productCycle123⁻¹}
    H * K = {1, productSwap12, productSwap13, productCycle123⁻¹} ∧
    K * H = {1, productSwap12, productSwap13, productCycle123} ∧
    (H * K).card = 4 ∧ ¬ (4 : ℕ) ∣ 6 ∧
    productSwap13 ∈ H * K ∧ productSwap12 ∈ H * K ∧
    productSwap13 * productSwap12 = productCycle123 ∧
    productCycle123 ∉ H * K ∧
    A * H = univ ∧ H * A = univ ∧
    productSwap12 * productCycle123 = productSwap23 ∧
    productCycle123 * productSwap12 = productSwap13 ∧
    productCycle123⁻¹ * productSwap12 = productSwap23 ∧
    orderOf productSwap12 = 2 ∧ orderOf productSwap13 = 2 ∧
    orderOf (productSwap12 * productSwap13) = 3 := by
  dsimp only
  have orderTwo (p : SubgroupProductsS3) (sq : p ^ 2 = 1) (np : p ≠ 1) :
      orderOf p = 2 := by
    have d := orderOf_dvd_of_pow_eq_one sq
    rw [Nat.dvd_prime (by decide : Nat.Prime 2)] at d
    exact d.resolve_left (fun h => np (orderOf_eq_one_iff.mp h))
  have h12 := orderTwo productSwap12 (by decide) (by decide)
  have h13 := orderTwo productSwap13 (by decide) (by decide)
  have hpow : (productSwap12 * productSwap13) ^ 3 = 1 := by decide
  have nd : productSwap12 * productSwap13 ≠ 1 := by decide
  have h3 := orderOf_dvd_of_pow_eq_one hpow
  rw [Nat.dvd_prime (by decide : Nat.Prime 3)] at h3
  have eq3 := h3.resolve_left (fun h => nd (orderOf_eq_one_iff.mp h))
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, h12, h13, eq3⟩

-- grp.cosets.false-product-size-divides-means-subgroup
theorem dihedralDivisibilityProductWitness :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    let H : Finset (DihedralGroup 4) := {1, s}
    let K : Finset (DihedralGroup 4) := {1, s * r}
    (∀ x ∈ H, ∀ y ∈ H, x * y⁻¹ ∈ H) ∧
    (∀ x ∈ K, ∀ y ∈ K, x * y⁻¹ ∈ K) ∧
    H * K = {1, s, s * r, r} ∧ K * H = {1, s, s * r, r ^ 3} ∧
    (H * K).card = 4 ∧ (H * K).card ∣ Fintype.card (DihedralGroup 4) ∧
    r ∈ H * K ∧ r * r ∉ H * K := by decide

-- grp.cosets.false-product-formula-for-subsets
theorem cyclicThreeSubsetProductWitness :
    let C := Multiplicative (ZMod 3)
    let a : C := Multiplicative.ofAdd 1
    let S : Finset C := {1, a}
    let fibre := fun x => (S ×ˢ S).filter (fun hk => hk.1 * hk.2 = x)
    S * S = {1, a, a ^ 2} ∧
    (S * S).card * (S ∩ S).card = 6 ∧ S.card * S.card = 4 ∧
    (fibre 1).card = 1 ∧ (fibre a).card = 2 ∧ (fibre (a ^ 2)).card = 1 := by decide

private abbrev SubgroupProductsS4 := Equiv.Perm (Fin 4)

private def productSquareRotation : SubgroupProductsS4 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private def productSquareReflection : SubgroupProductsS4 := Equiv.swap 0 2

-- grp.cosets.eg-factorisations-of-s4 and grp.cosets.false-factorisation-needs-normal-factor
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem threeS4FactorisationTables :
    let r := productSquareRotation
    let s := productSquareReflection
    let D : Finset SubgroupProductsS4 := (univ : Finset (Fin 4 × Bool)).image
      (fun p => r ^ p.1.val * (if p.2 then s else 1))
    let S : Finset SubgroupProductsS4 := univ.filter (fun p => p 3 = 3)
    let A : Finset SubgroupProductsS4 := univ.filter (fun p => p.sign = 1)
    let T : Finset SubgroupProductsS4 := {1, Equiv.swap 0 1}
    let V : Finset SubgroupProductsS4 :=
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2}
    (∀ x y : SubgroupProductsS4, x ∈ D → y ∈ D → x * y⁻¹ ∈ D) ∧
    (∀ x y : SubgroupProductsS4, x ∈ V → y ∈ V → x * y⁻¹ ∈ V) ∧
    D.card = 8 ∧ S.card = 6 ∧ D ∩ S = {1, s} ∧
    A.card = 12 ∧ T.card = 2 ∧ A ∩ T = {1} ∧
    V.card = 4 ∧ V ∩ S = {1} ∧
    D.card * S.card = 24 * (D ∩ S).card ∧
    A.card * T.card = 24 * (A ∩ T).card ∧
    V.card * S.card = 24 * (V ∩ S).card ∧
    D * S = univ ∧ A * T = univ ∧ V * S = univ ∧
    s ∈ D ∧ Equiv.swap 0 1 * s * (Equiv.swap 0 1)⁻¹ ∉ D ∧
    Equiv.swap 0 2 ∈ S ∧ Equiv.swap 2 3 * Equiv.swap 0 2 * (Equiv.swap 2 3)⁻¹ ∉ S := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  · decide
  · decide

private abbrev SubgroupProductsS5 := Equiv.Perm (Fin 5)
private def productCycle12345 : SubgroupProductsS5 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

-- grp.cosets.eg-a5-as-a-product
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem alternatingFiveFactorisationSizes :
    let A : Finset SubgroupProductsS5 := univ.filter (fun p => p.sign = 1 ∧ p 4 = 4)
    let C : Finset SubgroupProductsS5 := (univ : Finset (Fin 5)).image
      (fun i => productCycle12345 ^ i.val)
    let even : Finset SubgroupProductsS5 := univ.filter (fun p => p.sign = 1)
    (∀ k : Fin 5, k ≠ 0 → (productCycle12345 ^ k.val) 4 = k.val - 1) ∧
    productCycle12345 ^ 5 = 1 ∧ C ⊆ even ∧
    A.card = 12 ∧ C.card = 5 ∧ even.card = 60 ∧
    A ∩ C = {1} ∧ A.card * C.card = even.card ∧ A * C = even ∧ C * A = even := by
  dsimp only
  decide

end

section

variable {G : Type*} [Group G]

private theorem exercise03InverseSubgroup (H : Subgroup G) : (H : Set G)⁻¹ = H := by
  ext x
  rw [Set.mem_inv]
  exact ⟨fun h => inv_inv x ▸ H.inv_mem h, H.inv_mem⟩

private theorem exercise03SubgroupMulSelf (H : Subgroup G) : (H : Set G) * H = H := by
  ext x
  rw [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact H.mul_mem ha hb
  · intro hx
    exact ⟨1, H.one_mem, x, hx, one_mul x⟩

theorem exercise03InverseProduct (H K : Subgroup G) (commute : (H : Set G) * K = (K : Set G) * H) :
    ((H : Set G) * K)⁻¹ = (H : Set G) * K := by
  rw [mul_inv_rev, exercise03InverseSubgroup, exercise03InverseSubgroup, ← commute]

def exercise03ProductSubgroup (H K : Subgroup G) (commute : (H : Set G) * K = (K : Set G) * H) :
    Subgroup G where
  carrier := (H : Set G) * K
  one_mem' := by simpa only [one_mul] using Set.mul_mem_mul H.one_mem K.one_mem
  mul_mem' {a b} ha hb := by
    have hab := Set.mul_mem_mul ha hb
    have closed : ((H : Set G) * K) * ((H : Set G) * K) = (H : Set G) * K := by
      calc
        _ = ((H : Set G) * ((K : Set G) * H)) * K := by simp only [mul_assoc]
        _ = ((H : Set G) * ((H : Set G) * K)) * K := by rw [← commute]
        _ = ((H : Set G) * H) * ((K : Set G) * K) := by simp only [mul_assoc]
        _ = _ := by rw [exercise03SubgroupMulSelf, exercise03SubgroupMulSelf]
    rwa [closed] at hab
  inv_mem' {a} ha := by
    have hinv : a⁻¹ ∈ ((H : Set G) * K)⁻¹ := by simpa only [Set.mem_inv, inv_inv] using ha
    rwa [exercise03InverseProduct H K commute] at hinv

private def exerciseInvolutionSubgroup (a : G) (square : a * a = 1) : Subgroup G where
  carrier := {1, a}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [square]
  inv_mem' {x} hx := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · exact Or.inr (mul_eq_one_iff_inv_eq.mp square)

private theorem exerciseTwoByTwoProduct (a b : G) :
    ({1, a} : Set G) * {1, b} = {1, a, b, a * b} := by
  ext x
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, z, rfl | rfl, h⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, one_mul _⟩
    · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
    · exact ⟨1, Or.inl rfl, _, Or.inr rfl, one_mul _⟩
    · exact ⟨a, Or.inr rfl, b, Or.inr rfl, rfl⟩

open DihedralGroup

theorem exercise01QuarterTurnProducts :
    ({1, sr 0} : Set (DihedralGroup 4)) * {1, sr 2} = {1, sr 0, sr 2, r 2} ∧
    ({1, sr 2} : Set (DihedralGroup 4)) * {1, sr 0} = {1, sr 0, sr 2, r 2} ∧
    (∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) = {1, sr 0, sr 2, r 2}) ∧
    ({1, sr 0} : Set (DihedralGroup 4)) * {1, sr 1} = {1, sr 0, sr 1, r 1} ∧
    ({1, sr 1} : Set (DihedralGroup 4)) * {1, sr 0} = {1, sr 0, sr 1, r 3} ∧
    ¬ (∃ L : Subgroup (DihedralGroup 4), (L : Set (DihedralGroup 4)) = {1, sr 0, sr 1, r 1}) := by
  have up : ({1, sr 0} : Set (DihedralGroup 4)) * {1, sr 2} = {1, sr 0, sr 2, r 2} := by
    rw [exerciseTwoByTwoProduct]
    rw [show sr (0 : ZMod 4) * sr 2 = r 2 by decide]
  have down : ({1, sr 2} : Set (DihedralGroup 4)) * {1, sr 0} = {1, sr 0, sr 2, r 2} := by
    rw [exerciseTwoByTwoProduct, show sr (2 : ZMod 4) * sr 0 = r 2 by decide]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨up, down, ⟨exercise03ProductSubgroup
    (exerciseInvolutionSubgroup (sr 0) (by decide)) (exerciseInvolutionSubgroup (sr 2) (by decide))
    (up.trans down.symm), up⟩, ?_, ?_, ?_⟩
  · rw [exerciseTwoByTwoProduct, show sr (0 : ZMod 4) * sr 1 = r 1 by decide]
  · rw [exerciseTwoByTwoProduct, show sr (1 : ZMod 4) * sr 0 = r 3 by decide]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · rintro ⟨L, hL⟩
    have hr : r 1 ∈ L := by
      change r 1 ∈ (L : Set (DihedralGroup 4))
      rw [hL]
      simp
    have square : r 1 * r 1 ∈ L := L.mul_mem hr hr
    change r 1 * r 1 ∈ (L : Set (DihedralGroup 4)) at square
    rw [hL, show r (1 : ZMod 4) * r 1 = r 2 by decide] at square
    exact (by decide : r (2 : ZMod 4) ∉ ({1, sr 0, sr 1, r 1} : Set _)) square

private abbrev exerciseS3a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev exerciseS3b : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem exercise02SmallCounterexample :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    ∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set _) = {1, exerciseS3a} ∧ (K : Set _) = {1, exerciseS3b} ∧
      (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) = {1, exerciseS3a, exerciseS3b, exerciseS3a * exerciseS3b} ∧
      ¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)), (L : Set (Equiv.Perm (Fin 3))) = (H : Set (Equiv.Perm (Fin 3))) * K := by
  have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  refine ⟨six, exerciseInvolutionSubgroup _ (by decide), exerciseInvolutionSubgroup _ (by decide),
    rfl, rfl, exerciseTwoByTwoProduct _ _, ?_⟩
  rintro ⟨L, hL⟩
  change (L : Set _) = ({1, exerciseS3a} : Set _) * {1, exerciseS3b} at hL
  rw [exerciseTwoByTwoProduct, ← show (↑({1, exerciseS3a, exerciseS3b, exerciseS3a * exerciseS3b} :
    Finset (Equiv.Perm (Fin 3))) : Set _) = {1, exerciseS3a, exerciseS3b, exerciseS3a * exerciseS3b}
    by simp] at hL
  have four : Nat.card L = 4 := by
    change (L : Set (Equiv.Perm (Fin 3))).ncard = 4
    rw [hL, Set.ncard_coe_finset]
    decide
  have divided := Subgroup.card_subgroup_dvd_card L
  rw [four, six] at divided
  exact (by decide : ¬ 4 ∣ 6) divided
private theorem exercise02SmallGroupsCommute [Finite G] (bound : Nat.card G ≤ 5) (x y : G) : x * y = y * x := by
  let n := Nat.card G
  have pos : 0 < n := Nat.card_pos
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have primeCyclic (p : ℕ) (hp : p.Prime) (card : Nat.card G = p) : x * y = y * x := by
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic G := isCyclic_of_prime_card card
    exact (IsCyclic.commGroup (α := G)).mul_comm x y
  rcases cases with one | two | three | four | five
  · have subsingle : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    exact subsingle.allEq _ _
  · exact primeCyclic 2 Nat.prime_two two
  · exact primeCyclic 3 Nat.prime_three three
  · by_cases orderFour : ∃ a : G, orderOf a = 4
    · obtain ⟨a, ha⟩ := orderFour
      let : IsCyclic G := isCyclic_of_orderOf_eq_card a (ha.trans four.symm)
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    · have squares (a : G) : a ^ 2 = 1 := by
        have d : orderOf a ∣ 4 := four ▸ orderOf_dvd_natCard a
        have k_le := Nat.le_of_dvd (by decide : 0 < 4) d
        have table : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
        exact orderOf_dvd_iff_pow_eq_one.mp
          (table ⟨orderOf a, Nat.lt_succ_of_le k_le⟩ d (fun h => orderFour ⟨a, h⟩))
      have selfInverse (a : G) : a⁻¹ = a :=
        mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using squares a)
      calc
        x * y = (x * y)⁻¹ := (selfInverse _).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
        _ = y * x := by rw [selfInverse x, selfInverse y]
  · exact primeCyclic 5 Nat.prime_five five

theorem exercise02NoSmallerCounterexample [Finite G] (bound : Nat.card G ≤ 5) (H K : Subgroup G) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * K := by
  have commute : (H : Set G) * K = (K : Set G) * H := by
    ext x
    simp only [Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, exercise02SmallGroupsCommute bound b a⟩
    · rintro ⟨b, hb, a, ha, rfl⟩
      exact ⟨a, ha, b, hb, exercise02SmallGroupsCommute bound a b⟩
  exact ⟨exercise03ProductSubgroup H K commute, rfl⟩

end

section

private abbrev Exercise04Multiples (m : ℤ) := AddSubgroup.zmultiples m

theorem exercise04Sum (b u v : ℤ) (even : 2 ∣ b) (bezout : 4 * u + b * v = 2) :
    (Exercise04Multiples 4 : Set ℤ) + Exercise04Multiples b = Exercise04Multiples 2 := by
  ext x
  rw [Set.mem_add]
  change (∃ a ∈ Exercise04Multiples 4, ∃ c ∈ Exercise04Multiples b, a + c = x) ↔
    x ∈ Exercise04Multiples 2
  simp only [Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩
    exact dvd_add (dvd_trans (by decide : (2 : ℤ) ∣ 4) ha) (dvd_trans even hc)
  · rintro ⟨k, rfl⟩
    refine ⟨4 * (u * k), dvd_mul_right _ _, b * (v * k), dvd_mul_right _ _, ?_⟩
    calc
      _ = (4 * u + b * v) * k := by ring
      _ = _ := by rw [bezout]

theorem exercise04Intersections :
    Exercise04Multiples 4 ⊓ Exercise04Multiples 6 = Exercise04Multiples 12 ∧
    Exercise04Multiples 4 ⊓ Exercise04Multiples 10 = Exercise04Multiples 20 := by
  constructor <;> ext x <;> simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff] <;> omega

private abbrev Exercise04MultiplesIn (m q : ℤ) :=
  (Exercise04Multiples (q * m)).comap (Exercise04Multiples m).subtype

private theorem exercise04SameResidue (m : ℤ) (q : ℕ) (hm : m ≠ 0)
    (a b : Exercise04Multiples m) :
    (↑(a.val / m) : ZMod q) = ↑(b.val / m) ↔ (-a + b) ∈ Exercise04MultiplesIn m q := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  change ((q : ℤ) ∣ b.val / m - a.val / m) ↔
    ((-a.val + b.val) : ℤ) ∈ Exercise04Multiples (q * m)
  rw [Int.mem_zmultiples_iff]
  have scale (x : Exercise04Multiples m) : x.val / m * m = x.val :=
    Int.ediv_mul_cancel (Int.mem_zmultiples_iff.mp x.property)
  have rewrite : (-a.val + b.val) = (b.val / m - a.val / m) * m := by
    rw [sub_mul, scale a, scale b]
    ring
  rw [rewrite]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_right_cancel₀ hm ?_⟩
    rw [hk]
    ring

noncomputable def exercise04CosetsByRemainder (m : ℤ) (q : ℕ) (hm : m ≠ 0) [NeZero q] :
    (Exercise04Multiples m ⧸ Exercise04MultiplesIn m q) ≃ ZMod q := by
  let f : (Exercise04Multiples m ⧸ Exercise04MultiplesIn m q) → ZMod q :=
    Quotient.lift (fun x : Exercise04Multiples m => ↑(x.val / m)) (fun a b rel =>
      (exercise04SameResidue m q hm a b).mpr (QuotientAddGroup.leftRel_apply.mp rel))
  apply Equiv.ofBijective f
  constructor
  · intro a b equality
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        exact QuotientAddGroup.eq.mpr ((exercise04SameResidue m q hm a b).mp equality)
  · intro r
    let a : Exercise04Multiples m :=
      ⟨(r.val : ℤ) * m, Int.mem_zmultiples_iff.mpr ⟨r.val, mul_comm _ _⟩⟩
    refine ⟨(a : Exercise04Multiples m ⧸ Exercise04MultiplesIn m q), ?_⟩
    change (↑(((r.val : ℤ) * m) / m) : ZMod q) = r
    rw [Int.mul_ediv_cancel _ hm, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem exercise04CosetCounts :
    (Exercise04MultiplesIn 2 3).index = 3 ∧ (Exercise04MultiplesIn 4 3).index = 3 ∧
    (Exercise04MultiplesIn 2 5).index = 5 ∧ (Exercise04MultiplesIn 4 5).index = 5 := by
  have count (m : ℤ) (q : ℕ) (hm : m ≠ 0) [NeZero q] :
      (Exercise04MultiplesIn m q).index = q := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr (exercise04CosetsByRemainder m q hm),
      Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨count 2 3 (by decide), count 4 3 (by decide), count 2 5 (by decide), count 4 5 (by decide)⟩

theorem exercise04BothSums :
    (Exercise04Multiples 4 : Set ℤ) + Exercise04Multiples 6 = Exercise04Multiples 2 ∧
    (Exercise04Multiples 4 : Set ℤ) + Exercise04Multiples 10 = Exercise04Multiples 2 :=
  ⟨exercise04Sum 6 (-1) 1 (by decide) (by decide),
    exercise04Sum 10 3 (-1) (by decide) (by decide)⟩

end

section

variable {G : Type*} [Group G]

private noncomputable def exerciseProductCosetImage (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ (((↑) : G → G ⧸ K) '' (H : Set G) : Set (G ⧸ K)) := by
  let f : (H ⧸ K.subgroupOf H) → (((↑) : G → G ⧸ K) '' (H : Set G) : Set (G ⧸ K)) :=
    Quotient.lift (fun x : H => ⟨(x.val : G ⧸ K), x.val, x.property, rfl⟩) (fun a b rel => by
      have m : a⁻¹ * b ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp rel
      exact Subtype.ext (QuotientGroup.eq.mpr m))
  apply Equiv.ofBijective f
  constructor
  · intro a b equality
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        have eq : (a.val : G ⧸ K) = (b.val : G ⧸ K) := congrArg Subtype.val equality
        exact QuotientGroup.eq.mpr (show a.val⁻¹ * b.val ∈ K from QuotientGroup.eq.mp eq)
  · rintro ⟨x, y, hy, rfl⟩
    exact ⟨(⟨y, hy⟩ : H), rfl⟩

private theorem exerciseProductsCard (H K : Subgroup G) :
    Nat.card ((H : Set G) * K : Set G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have restrictCard : Nat.card (K.subgroupOf H) = Nat.card (H ⊓ K : Subgroup G) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, ← Nat.card_congr (exerciseProductCosetImage H K),
    ← restrictCard, Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)]
  ac_rfl

private abbrev ExerciseS4 := Equiv.Perm (Fin 4)

private abbrev exercise05Fix (i : Fin 4) : Subgroup ExerciseS4 :=
  MulAction.stabilizer ExerciseS4 i

private theorem exercise05FixCard : Nat.card (exercise05Fix 3) = 6 ∧ Nat.card (exercise05Fix 0) = 6 := by
  have count (i : Fin 4) :
      Nat.card (exercise05Fix i) = ((Finset.univ : Finset ExerciseS4).filter (fun x => x i = i)).card := by
    change (exercise05Fix i : Set ExerciseS4).ncard = _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [MulAction.mem_stabilizer_iff]
  rw [count, count]
  decide

private theorem exercise05Intersection :
    ((exercise05Fix 3 ⊓ exercise05Fix 0 : Subgroup ExerciseS4) : Set ExerciseS4) =
      {1, Equiv.swap 1 2} := by
  ext x
  change x 3 = 3 ∧ x 0 = 0 ↔ x = 1 ∨ x = Equiv.swap 1 2
  exact (by decide : ∀ p : ExerciseS4, p 3 = 3 ∧ p 0 = 0 ↔ p = 1 ∨ p = Equiv.swap 1 2) x

private theorem exercise05IntersectionCard (i j : Fin 4)
    (h : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    Nat.card (exercise05Fix i ⊓ exercise05Fix j : Subgroup ExerciseS4) = 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (((exercise05Fix 3 ⊓ exercise05Fix 0 : Subgroup ExerciseS4) : Set ExerciseS4)).ncard = 2
    rw [exercise05Intersection, ← show (↑({1, Equiv.swap 1 2} : Finset ExerciseS4) : Set ExerciseS4) =
      {1, Equiv.swap 1 2} by simp, Set.ncard_coe_finset]
    decide
  · rw [inf_comm]
    change (((exercise05Fix 3 ⊓ exercise05Fix 0 : Subgroup ExerciseS4) : Set ExerciseS4)).ncard = 2
    rw [exercise05Intersection, ← show (↑({1, Equiv.swap 1 2} : Finset ExerciseS4) : Set ExerciseS4) =
      {1, Equiv.swap 1 2} by simp, Set.ncard_coe_finset]
    decide

private theorem exercise05ProductCard (i j : Fin 4) (h : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    ((exercise05Fix i : Set ExerciseS4) * exercise05Fix j : Set ExerciseS4).ncard = 18 := by
  have card := exerciseProductsCard (exercise05Fix i) (exercise05Fix j)
  rw [exercise05IntersectionCard i j h] at card
  obtain ⟨hi, hj⟩ := exercise05FixCard
  change ((exercise05Fix i : Set ExerciseS4) * exercise05Fix j : Set ExerciseS4).ncard * 2 =
    Nat.card (exercise05Fix i) * Nat.card (exercise05Fix j) at card
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hi, hj] at card <;> omega

theorem exercise05ProductsByImage (i j : Fin 4) (h : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    (exercise05Fix i : Set ExerciseS4) * (exercise05Fix j : Set ExerciseS4) = {x | x j ≠ i} := by
  have inclusion : (exercise05Fix i : Set ExerciseS4) * exercise05Fix j ⊆ {x | x j ≠ i} := by
    intro x hx
    rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
    change a i = i at ha
    change b j = j at hb
    change a (b j) ≠ i
    rw [hb, ← ha]
    intro equal
    have same := a.injective equal
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at same
  apply Set.eq_of_subset_of_ncard_le inclusion
  rw [exercise05ProductCard i j h]
  have count (a b : Fin 4) :
      ({x : ExerciseS4 | x b ≠ a} : Set ExerciseS4).ncard =
      ((Finset.univ : Finset ExerciseS4).filter (fun x => x b ≠ a)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [count]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem exercise05ProductIsNotSubgroup :
    ¬ ∃ L : Subgroup ExerciseS4, (L : Set ExerciseS4) = (exercise05Fix 3 : Set ExerciseS4) * exercise05Fix 0 := by
  rintro ⟨L, hL⟩
  have divides := Subgroup.card_subgroup_dvd_card L
  have card : Nat.card L = 18 := by
    change (L : Set ExerciseS4).ncard = 18
    rw [hL, exercise05ProductCard 3 0 (Or.inl ⟨rfl, rfl⟩)]
  have whole : Nat.card ExerciseS4 = 24 := by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  rw [card, whole] at divides
  exact (by decide : ¬18 ∣ 24) divides

theorem exercise05ThreeCycleDistinguishesProducts :
    let x := (Equiv.swap 0 1 * Equiv.swap 1 3 : ExerciseS4)
    x ∈ (exercise05Fix 3 : Set ExerciseS4) * exercise05Fix 0 ∧
    x ∉ (exercise05Fix 0 : Set ExerciseS4) * exercise05Fix 3 := by
  dsimp only
  rw [exercise05ProductsByImage 3 0 (Or.inl ⟨rfl, rfl⟩),
    exercise05ProductsByImage 0 3 (Or.inr ⟨rfl, rfl⟩)]
  change (Equiv.swap 0 1 * Equiv.swap 1 3 : ExerciseS4) 0 ≠ 3 ∧
    ¬ ((Equiv.swap 0 1 * Equiv.swap 1 3 : ExerciseS4) 3 ≠ 0)
  decide

theorem exercise06OrderDivides (H K L : Subgroup G) [Finite H] [Finite K]
    (carrier : (L : Set G) = (H : Set G) * K) (h k : G) (hh : h ∈ H) (hk : k ∈ K) :
    orderOf (h * k) ∣ Nat.card H * Nat.card K := by
  have membership : h * k ∈ L := by
    change h * k ∈ (L : Set G)
    rw [carrier]
    exact Set.mul_mem_mul hh hk
  have finiteProduct : ((H : Set G) * K : Set G).Finite :=
    Set.Finite.mul (Set.toFinite (H : Set G)) (Set.toFinite (K : Set G))
  have : Finite L := by
    change Finite (L : Set G)
    rw [carrier]
    exact finiteProduct.to_subtype
  let x : L := ⟨h * k, membership⟩
  have dividesCard : orderOf (h * k) ∣ Nat.card L := by
    simpa [x] using (orderOf_dvd_natCard x)
  apply dvd_trans dividesCard
  refine ⟨Nat.card (H ⊓ K : Subgroup G), ?_⟩
  exact (exerciseProductsCard H K).symm.trans (congrArg (· * Nat.card (H ⊓ K : Subgroup G))
    (congrArg Set.ncard carrier.symm))

theorem exercise06TwoTranspositions :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = 3 ∧ ¬ orderOf (a * b) ∣ orderOf a * orderOf b := by
  dsimp only
  have a : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have b : orderOf (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have ab : orderOf (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  exact ⟨a, b, ab, by rw [a, b, ab]; decide⟩

theorem exercise06CyclicFactors (h k : G) (L : Subgroup G) [Finite L]
    (carrier : (L : Set G) = (Subgroup.zpowers h : Set G) * Subgroup.zpowers k) :
    orderOf (h * k) ∣ orderOf h * orderOf k := by
  have hLe : Subgroup.zpowers h ≤ L := by
    intro x hx
    change x ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨x, hx, 1, (Subgroup.zpowers k).one_mem, mul_one x⟩
  have kLe : Subgroup.zpowers k ≤ L := by
    intro x hx
    change x ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨1, (Subgroup.zpowers h).one_mem, x, hx, one_mul x⟩
  have : Finite (Subgroup.zpowers h) := Finite.of_injective (Subgroup.inclusion hLe)
    (Subgroup.inclusion_injective hLe)
  have : Finite (Subgroup.zpowers k) := Finite.of_injective (Subgroup.inclusion kLe)
    (Subgroup.inclusion_injective kLe)
  rw [← Nat.card_zpowers h, ← Nat.card_zpowers k]
  exact exercise06OrderDivides _ _ L carrier h k (Subgroup.mem_zpowers h) (Subgroup.mem_zpowers k)

end

section

open Finset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem exercise07FactorizationPermutes (H K : Subgroup G) (eq : (H : Set G) * (K : Set G) = Set.univ) :
    (K : Set G) * H = (H : Set G) * K := by
  calc
    _ = ((H : Set G) * K)⁻¹ := by
      rw [mul_inv_rev, exercise03InverseSubgroup, exercise03InverseSubgroup]
    _ = Set.univ := by rw [eq, Set.inv_univ]
    _ = _ := eq.symm

private abbrev Exercise07S3 := Equiv.Perm (Fin 3)
private def exercise07Transposition (i : Fin 3) : Exercise07S3 :=
  ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] i

private def exercise07Finset (i : Fin 3) : Finset Exercise07S3 := {1, exercise07Transposition i}

private def exercise07Subgroup (i : Fin 3) : Subgroup Exercise07S3 :=
  exerciseInvolutionSubgroup (exercise07Transposition i)
    ((by decide : ∀ i, exercise07Transposition i * exercise07Transposition i = 1) i)

private theorem exercise07CoeFinset (i : Fin 3) :
    (exercise07Finset i : Set Exercise07S3) = (exercise07Subgroup i : Set Exercise07S3) := by
  simp [exercise07Finset, exercise07Subgroup, exerciseInvolutionSubgroup]

theorem exercise07EightProducts :
    ((exercise07Finset 0 * exercise07Finset 1) * exercise07Finset 2) =
      {1, exercise07Transposition 2, exercise07Transposition 1,
        exercise07Transposition 1 * exercise07Transposition 2, exercise07Transposition 0,
        exercise07Transposition 0 * exercise07Transposition 2,
        exercise07Transposition 0 * exercise07Transposition 1,
        exercise07Transposition 0 * exercise07Transposition 1 * exercise07Transposition 2} ∧
    exercise07Transposition 1 * exercise07Transposition 2 =
      exercise07Transposition 0 * exercise07Transposition 1 ∧
    exercise07Transposition 0 * exercise07Transposition 1 * exercise07Transposition 2 =
      exercise07Transposition 1 := by decide

theorem exercise07TripleButNoPair :
    ((exercise07Subgroup 0 : Set Exercise07S3) * exercise07Subgroup 1 : Set Exercise07S3) *
      (exercise07Subgroup 2 : Set Exercise07S3) = Set.univ ∧
    ∀ i j : Fin 3, i ≠ j →
      ((exercise07Subgroup i : Set Exercise07S3) * exercise07Subgroup j : Set Exercise07S3) ≠
        ((exercise07Subgroup j : Set Exercise07S3) * exercise07Subgroup i : Set Exercise07S3) := by
  refine ⟨?_, ?_⟩
  · simp only [← exercise07CoeFinset, ← Finset.coe_mul, ← Finset.coe_univ]
    exact congrArg (fun s : Finset Exercise07S3 => (s : Set Exercise07S3))
      (by decide : (exercise07Finset 0 * exercise07Finset 1) * exercise07Finset 2 = Finset.univ)
  · intro i j hne eq
    let L := exercise03ProductSubgroup (exercise07Subgroup i) (exercise07Subgroup j) eq
    have four : Nat.card L = 4 := by
      change ((exercise07Subgroup i : Set Exercise07S3) * exercise07Subgroup j : Set Exercise07S3).ncard = 4
      rw [← exercise07CoeFinset, ← exercise07CoeFinset, ← Finset.coe_mul, Set.ncard_coe_finset]
      exact (by decide : ∀ a b : Fin 3, a ≠ b → (exercise07Finset a * exercise07Finset b).card = 4) i j hne
    obtain ⟨six, _⟩ := exercise02SmallCounterexample
    have div := Subgroup.card_subgroup_dvd_card L
    rw [four, six] at div
    exact (by decide : ¬ 4 ∣ 6) div

theorem exercise07NoSmaller [Finite G] (bound : Nat.card G ≤ 5) (H K : Subgroup G) :
    (H : Set G) * K = (K : Set G) * H := by
  ext x
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨k, hk, h, hh, exercise02SmallGroupsCommute bound k h⟩
  · rintro ⟨k, hk, h, hh, rfl⟩
    exact ⟨h, hh, k, hk, exercise02SmallGroupsCommute bound h k⟩

theorem exercise08InvalidSwap :
    let a := exercise07Transposition 0
    let b := exercise07Transposition 1
    let product := ((exercise07Subgroup 0 : Set Exercise07S3) * exercise07Subgroup 1 : Set Exercise07S3)
    b ∈ product ∧ a ∈ product ∧ b * a ≠ a * b ∧ b * a ∉ product := by
  dsimp only
  simp only [← exercise07CoeFinset, ← Finset.coe_mul, Finset.mem_coe]
  decide

theorem exercise08RepairedClosure (H K : Subgroup G) (reorder : (K : Set G) * H ⊆ (H : Set G) * K)
    {x y : G} (hx : x ∈ (H : Set G) * K) (hy : y ∈ (H : Set G) * K) :
    x * y ∈ (H : Set G) * K := by
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨h', hh', k', hk', rfl⟩ := Set.mem_mul.mp hy
  obtain ⟨a, ha, b, hb, eq⟩ := Set.mem_mul.mp (reorder (Set.mul_mem_mul hk hh'))
  have rearrange : (h * k) * (h' * k') = (h * a) * (b * k') := by
    calc
      _ = (h * (k * h')) * k' := by simp only [mul_assoc]
      _ = _ := by rw [← eq]; simp only [mul_assoc]
  rw [rearrange]
  exact Set.mul_mem_mul (H.mul_mem hh ha) (K.mul_mem hb hk')

end

section

variable {G : Type*} [Group G]

private abbrev Exercise09Cosets (H K : Subgroup G) :=
  {C : Set G // (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ (H : Set G) * K}

private def exercise09Representative (H K : Subgroup G) (h : H) : Exercise09Cosets H K :=
  ⟨(h : G) • (K : Set G), ⟨h, rfl⟩, by
    rintro x ⟨k, hk, rfl⟩
    exact Set.mul_mem_mul h.property hk⟩

private theorem exercise09Compare (H K : Subgroup G) (h h' : H) :
    exercise09Representative H K h = exercise09Representative H K h' ↔
      h⁻¹ * h' ∈ K.subgroupOf H := by
  rw [Subtype.ext_iff]
  exact leftCoset_eq_iff K

noncomputable def exercise09CosetBijection (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ Exercise09Cosets H K := by
  let f : (H ⧸ K.subgroupOf H) → Exercise09Cosets H K :=
    Quotient.lift (exercise09Representative H K) (fun h h' related =>
      (exercise09Compare H K h h').mpr (QuotientGroup.leftRel_apply.mp related))
  apply Equiv.ofBijective f
  constructor
  · intro c d eq
    induction c using Quotient.inductionOn' with
    | _ h =>
      induction d using Quotient.inductionOn' with
      | _ h' =>
        exact QuotientGroup.eq.mpr ((exercise09Compare H K h h').mp eq)
  · rintro ⟨C, ⟨g, rfl⟩, subset⟩
    have hg : g ∈ (H : Set G) * K := subset (by
      simpa only [mul_one] using mem_leftCoset (s := (K : Set G)) g K.one_mem)
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨((⟨h, hh⟩ : H) : H ⧸ K.subgroupOf H), Subtype.ext ?_⟩
    change h • (K : Set G) = (h * k) • (K : Set G)
    exact (leftCoset_eq_iff K).2 (by simpa only [inv_mul_cancel_left] using (show k ∈ K from hk))

private def exercise10Multiply (H K : Subgroup G) :
    H × K → ↥((H : Set G) * K : Set G) :=
  fun x => ⟨(x.1 : G) * x.2, Set.mul_mem_mul x.1.property x.2.property⟩

private theorem exercise10Surj (H K : Subgroup G) : Function.Surjective (exercise10Multiply H K) := by
  rintro ⟨x, hx⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
  exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

theorem exercise10UniqueIffTrivialIntersection (H K : Subgroup G) :
    Function.Injective (exercise10Multiply H K) ↔ H ⊓ K = ⊥ := by
  constructor
  · intro unique
    apply le_antisymm _ bot_le
    intro x hx
    have hxH : x ∈ H := hx.1
    have hxK : x⁻¹ ∈ K := K.inv_mem hx.2
    have both : exercise10Multiply H K ((1 : H), (1 : K)) =
        exercise10Multiply H K (⟨x, hxH⟩, ⟨x⁻¹, hxK⟩) := by
      apply Subtype.ext
      change (1 : G) * 1 = x * x⁻¹
      simp
    have first := congrArg (fun p : H × K => (p.1 : G)) (unique both)
    exact Subgroup.mem_bot.mpr first.symm
  · intro trivial
    rintro ⟨h, k⟩ ⟨h', k'⟩ equality
    have eq : h.val * k.val = h'.val * k'.val := congrArg Subtype.val equality
    have overlap : h'.val⁻¹ * h.val = k'.val * k.val⁻¹ := by
      calc
        _ = h'.val⁻¹ * (h.val * k.val) * k.val⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [eq]; simp
    have member : h'.val⁻¹ * h.val ∈ H ⊓ K :=
      ⟨H.mul_mem (H.inv_mem h'.property) h.property,
        overlap ▸ K.mul_mem k'.property (K.inv_mem k.property)⟩
    rw [trivial] at member
    have heq : h.val = h'.val := (inv_mul_eq_one.mp (Subgroup.mem_bot.mp member)).symm
    have keq : k.val = k'.val := by
      rw [heq] at eq
      exact mul_left_cancel eq
    exact Prod.ext (Subtype.ext heq) (Subtype.ext keq)

theorem exercise10UniqueIffCard (H K : Subgroup G) [Finite H] [Finite K] :
    Function.Injective (exercise10Multiply H K) ↔
      ((H : Set G) * K : Set G).ncard = Nat.card H * Nat.card K := by
  have surj := exercise10Surj H K
  constructor
  · intro inj
    have eq := Nat.card_congr (Equiv.ofBijective (exercise10Multiply H K) ⟨inj, surj⟩)
    rw [Nat.card_prod] at eq
    exact eq.symm
  · intro card
    have size : Nat.card (H × K) = Nat.card ((H : Set G) * K : Set G) := by
      rw [Nat.card_prod]
      exact card.symm
    exact ((Nat.bijective_iff_surjective_and_card (exercise10Multiply H K)).mpr ⟨surj, size⟩).1

end

section

open Finset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem exercise11StrictOverlap [Finite G] (S T : Set G) (large : Nat.card G < S.ncard + T.ncard) :
    S * T = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  let translate : G → G := fun t => g * t⁻¹
  have inj : Function.Injective translate := fun _ _ eq => inv_injective (mul_left_cancel eq)
  have size := inj.injOn.ncard_image (s := T)
  have overlap : ¬ Disjoint S (translate '' T) := by
    intro disjoint
    have le := Set.ncard_le_card (S ∪ (translate '' T))
    rw [Set.ncard_union_eq disjoint, size] at le
    exact (not_lt_of_ge le) large
  obtain ⟨s, hs, t, ht, eq⟩ := Set.not_disjoint_iff.mp overlap
  refine Set.mem_mul.mpr ⟨s, hs, t, ht, ?_⟩
  rw [← eq]
  simp [translate]

theorem exercise11EqualityFromIndexTwo [Finite G] (H : Subgroup G) (idx : H.index = 2) :
    (H : Set G).ncard + (H : Set G).ncard = Nat.card G ∧
      (H : Set G) * H ≠ (Set.univ : Set G) := by
  have hcard := H.index_mul_card
  rw [idx, two_mul] at hcard
  refine ⟨hcard, ?_⟩
  rw [exercise03SubgroupMulSelf]
  intro eq
  have all : H = ⊤ := SetLike.coe_injective eq
  simp [all] at idx

theorem exercise11EqualityAlternating :
    let A := alternatingGroup (Fin 3)
    (A : Set (Equiv.Perm (Fin 3))).ncard + (A : Set (Equiv.Perm (Fin 3))).ncard =
      Nat.card (Equiv.Perm (Fin 3)) ∧
      (A : Set (Equiv.Perm (Fin 3))) * A ≠ (Set.univ : Set (Equiv.Perm (Fin 3))) := by
  dsimp only
  apply exercise11EqualityFromIndexTwo
  exact alternatingGroup.index_eq_two

private theorem exercise12DvdOfLe (L H : Subgroup G) (hle : L ≤ H) : Nat.card L ∣ Nat.card H := by
  have dvd := Subgroup.card_subgroup_dvd_card (L.subgroupOf H)
  rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at dvd

private theorem exercise12IntersectionBounds [Finite G] (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card G * Nat.card (H ⊓ K : Subgroup G) ∧
      Nat.card (H ⊓ K : Subgroup G) ∣ Nat.gcd (Nat.card H) (Nat.card K) := by
  refine ⟨?_, Nat.dvd_gcd (exercise12DvdOfLe _ _ inf_le_left) (exercise12DvdOfLe _ _ inf_le_right)⟩
  rw [← exerciseProductsCard H K]
  exact Nat.mul_le_mul_right _ (Set.ncard_le_card _)

omit [Group G] in
private theorem exercise12UnivOfCard [Finite G] (S : Set G) (eq : S.ncard = Nat.card G) : S = Set.univ :=
  Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by rw [Set.ncard_univ, eq])

theorem exercise12Order36 [Finite G] (H K : Subgroup G)
    (hg : Nat.card G = 36) (hh : Nat.card H = 12) (hk : Nat.card K = 18) :
    Nat.card (H ⊓ K : Subgroup G) = 6 ∧ (H : Set G) * K = (Set.univ : Set G) := by
  obtain ⟨lower, divisor⟩ := exercise12IntersectionBounds H K
  rw [hh, hk, hg] at lower
  have upper : Nat.card (H ⊓ K : Subgroup G) ≤ 6 :=
    Nat.le_of_dvd (by decide : 0 < 6) (by rwa [hh, hk] at divisor)
  have int : Nat.card (H ⊓ K : Subgroup G) = 6 := by omega
  have formula := exerciseProductsCard H K
  rw [hh, hk, int] at formula
  exact ⟨int, exercise12UnivOfCard _ (by change Nat.card ((H : Set G) * K : Set G) = _; omega)⟩

theorem exercise12Order24 [Finite G] (H K : Subgroup G)
    (hg : Nat.card G = 24) (hh : Nat.card H = 8) (hk : Nat.card K = 12) :
    Nat.card (H ⊓ K : Subgroup G) = 4 ∧ (H : Set G) * K = (Set.univ : Set G) := by
  obtain ⟨lower, divisor⟩ := exercise12IntersectionBounds H K
  rw [hh, hk, hg] at lower
  have upper : Nat.card (H ⊓ K : Subgroup G) ≤ 4 :=
    Nat.le_of_dvd (by decide : 0 < 4) (by rwa [hh, hk] at divisor)
  have int : Nat.card (H ⊓ K : Subgroup G) = 4 := by omega
  have formula := exerciseProductsCard H K
  rw [hh, hk, int] at formula
  exact ⟨int, exercise12UnivOfCard _ (by change Nat.card ((H : Set G) * K : Set G) = _; omega)⟩

private abbrev Exercise12Perm4 := Equiv.Perm (Fin 4)

private def exercise12V4 : Finset Exercise12Perm4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

theorem exercise12KleinFour (H : Subgroup Exercise12Perm4) (hh : Nat.card H = 8) :
    (↑(H ⊓ alternatingGroup (Fin 4)) : Set Exercise12Perm4) = exercise12V4 := by
  let A := alternatingGroup (Fin 4)
  have whole : Nat.card Exercise12Perm4 = 24 := by
    norm_num [Exercise12Perm4, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have twelve : Nat.card A = 12 := by
    change Nat.card (alternatingGroup (Fin 4)) = 12
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  obtain ⟨four, _⟩ := exercise12Order24 H A whole hh twelve
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · intro x hx
    let y : ↥(H ⊓ A) := ⟨x, hx⟩
    have order := orderOf_dvd_natCard y
    rw [four, orderOf_dvd_iff_pow_eq_one] at order
    have power : x ^ 4 = 1 := congrArg Subtype.val order
    have sign := Equiv.Perm.mem_alternatingGroup.mp (show x ∈ A from hx.2)
    exact Finset.mem_coe.mpr
      ((by decide : ∀ s : Exercise12Perm4, Equiv.Perm.sign s = 1 → s ^ 4 = 1 → s ∈ exercise12V4) x sign power)
  · change (exercise12V4 : Set Exercise12Perm4).ncard ≤ Nat.card (H ⊓ A : Subgroup Exercise12Perm4)
    rw [Set.ncard_coe_finset, four]
    decide

theorem exercise13DistinctPrimeProduct [Finite G] (P Q : Subgroup G) (p : ℕ) (prime : p.Prime)
    (hp : Nat.card P = p) (hq : Nat.card Q = p) (hne : P ≠ Q) :
    P ⊓ Q = ⊥ ∧ ((P : Set G) * Q : Set G).ncard = p ^ 2 := by
  have divisor := exercise12DvdOfLe (P ⊓ Q) P inf_le_left
  rw [hp] at divisor
  have one : Nat.card (P ⊓ Q : Subgroup G) = 1 := by
    rcases (Nat.dvd_prime prime).mp divisor with one | full
    · exact one
    · have eq : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp, full])
      have contain : P ≤ Q := eq ▸ inf_le_right
      exact False.elim (hne (Subgroup.eq_of_le_of_card_ge contain (by rw [hp, hq])))
  have formula := exerciseProductsCard P Q
  rw [hp, hq, one, mul_one, ← pow_two] at formula
  exact ⟨Subgroup.eq_bot_of_card_eq _ one, formula⟩

theorem exercise13UniqueBelowPrime [Finite G] (P Q : Subgroup G) (p m : ℕ) (prime : p.Prime)
    (hp : Nat.card P = p) (hq : Nat.card Q = p) (hm : m < p) (whole : Nat.card G = p * m) :
    P = Q := by
  by_contra neq
  have card := (exercise13DistinctPrimeProduct P Q p prime hp hq neq).2
  have le := Set.ncard_le_card ((P : Set G) * Q : Set G)
  rw [card, whole] at le
  have lt : p * m < p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left hm prime.pos
  exact (not_lt_of_ge le) lt

theorem exercise13PrimeSquare [Finite G] (P Q : Subgroup G) (p : ℕ) (prime : p.Prime)
    (hp : Nat.card P = p) (hq : Nat.card Q = p) (hne : P ≠ Q) (whole : Nat.card G = p ^ 2) :
    (P : Set G) * Q = (Set.univ : Set G) :=
  exercise12UnivOfCard _ ((exercise13DistinctPrimeProduct P Q p prime hp hq hne).2.trans whole.symm)

theorem exercise13ThreePrimeSubgroups :
    Nat.card Exercise07S3 = 2 * 3 ∧
    (∀ i : Fin 3, Nat.card (exercise07Subgroup i) = 2) ∧
    Function.Injective exercise07Subgroup := by
  refine ⟨exercise02SmallCounterexample.1, ?_, ?_⟩
  · intro i
    change (exercise07Subgroup i : Set Exercise07S3).ncard = 2
    rw [← exercise07CoeFinset, Set.ncard_coe_finset]
    exact (by decide : ∀ j : Fin 3, (exercise07Finset j).card = 2) i
  · intro i j eq
    by_contra neq
    apply exercise07TripleButNoPair.2 i j neq
    rw [eq]

theorem exercise07DegenerateFactorization (H K : Subgroup G) :
    ((H : Set G) * K : Set G) * (⊤ : Subgroup G) = (Set.univ : Set G) := by
  change ((H : Set G) * K : Set G) * Set.univ = Set.univ
  apply Set.mul_univ_of_one_mem
  simpa only [one_mul] using Set.mul_mem_mul H.one_mem K.one_mem

theorem exercise08RepairedSubgroup [Finite G] (H K : Subgroup G)
    (reorder : (K : Set G) * H ⊆ (H : Set G) * K) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * K := by
  let S : Set G := (H : Set G) * K
  have one : 1 ∈ S := by simpa only [S, one_mul] using Set.mul_mem_mul H.one_mem K.one_mem
  have closed : S * S = S := by
    apply Set.Subset.antisymm
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact exercise08RepairedClosure H K reorder ha hb
    · intro x hx
      exact Set.mem_mul.mpr ⟨1, one, x, hx, one_mul x⟩
  exact ⟨subgroupOfIdempotent S ⟨1, one⟩ closed, rfl⟩

theorem exercise09RightCriterion (K : Subgroup G) (x y : G) :
    MulOpposite.op x • (K : Set G) = MulOpposite.op y • (K : Set G) ↔ x * y⁻¹ ∈ K := by
  rw [eq_comm]
  exact rightCoset_eq_iff K

theorem exercise09WrongLeftCriterion :
    ∃ (K : Subgroup Exercise07S3) (x y : Exercise07S3),
      x • (K : Set Exercise07S3) = y • (K : Set Exercise07S3) ∧ x * y⁻¹ ∉ K := by
  let x := exercise07Transposition 1
  let y := x * exercise07Transposition 0
  refine ⟨exercise07Subgroup 0, x, y, (leftCoset_eq_iff _).mpr ?_, ?_⟩
  · rw [show x⁻¹ * y = exercise07Transposition 0 by simp [y]]
    change exercise07Transposition 0 ∈ ({1, exercise07Transposition 0} : Set Exercise07S3)
    simp
  · change x * y⁻¹ ∉ ({1, exercise07Transposition 0} : Set Exercise07S3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +revert

theorem exercise12Cyclic36Exists :
    Nat.card (ZMod 36) = 36 ∧
      ∃ (H K : AddSubgroup (ZMod 36)), Nat.card H = 12 ∧ Nat.card K = 18 := by
  refine ⟨?_, AddSubgroup.zmultiples (3 : ZMod 36), AddSubgroup.zmultiples (2 : ZMod 36), ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
  · rw [Nat.card_zmultiples, ← show 3 • (1 : ZMod 36) = (3 : ZMod 36) by decide,
      addOrderOf_nsmul' _ (by decide : (3 : ℕ) ≠ 0), ZMod.addOrderOf_one]
    decide
  · rw [Nat.card_zmultiples, ← show 2 • (1 : ZMod 36) = (2 : ZMod 36) by decide,
      addOrderOf_nsmul' _ (by decide : (2 : ℕ) ≠ 0), ZMod.addOrderOf_one]
    decide

theorem exercise12OrderEightSubgroupExists :
    ∃ H : Subgroup Exercise12Perm4, Nat.card H = 8 := by
  have whole : Nat.card Exercise12Perm4 = 24 := by
    norm_num [Exercise12Perm4, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  exact Sylow.exists_subgroup_card_pow_prime 2 (n := 3) (by rw [whole]; decide)

end

section

open Finset
open scoped Pointwise

private abbrev TripleExampleKlein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev TripleExampleCube := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
private abbrev TripleExampleSymmetric := Equiv.Perm (Fin 3)

private def tripleExampleFactors {G : Type*} [Group G] [DecidableEq G] (x : G) : Finset G :=
  {1, x}

private def tripleIntersectionData {G : Type*} [DecidableEq G] (H K L : Finset G) : List ℕ :=
  [H.card, K.card, L.card, (H ∩ K).card, (H ∩ L).card, (K ∩ L).card, (H ∩ K ∩ L).card]

private def checkedTripleExample {G : Type*} [Group G] [DecidableEq G] (a b c : G) (count : ℕ) :
    Prop :=
  let H := tripleExampleFactors a
  let K := tripleExampleFactors b
  let L := tripleExampleFactors c
  (∀ x ∈ H, ∀ y ∈ H, x * y⁻¹ ∈ H) ∧
  (∀ x ∈ K, ∀ y ∈ K, x * y⁻¹ ∈ K) ∧
  (∀ x ∈ L, ∀ y ∈ L, x * y⁻¹ ∈ L) ∧
  H ∩ K = {1} ∧ H ∩ L = {1} ∧ K ∩ L = {1} ∧ H ∩ K ∩ L = {1} ∧
  tripleIntersectionData H K L = [2, 2, 2, 1, 1, 1, 1] ∧ (H * K * L).card = count

-- x.grp.cosets.product-of-subgroups.19(b). Same seven numbers in all three groups.
theorem exerciseTripleProductsSameSevenNumbers :
    checkedTripleExample (Multiplicative.ofAdd (1, 0) : TripleExampleKlein)
      (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 1)) 4 ∧
    checkedTripleExample (Equiv.swap 0 1 : TripleExampleSymmetric)
      (Equiv.swap 0 2) (Equiv.swap 1 2) 6 ∧
    checkedTripleExample (Multiplicative.ofAdd (1, 0, 0) : TripleExampleCube)
      (Multiplicative.ofAdd (0, 1, 0)) (Multiplicative.ofAdd (0, 0, 1)) 8 := by
  unfold checkedTripleExample
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def checkedPermutingTriple {G : Type*} [Group G] [DecidableEq G]
    (a b c : G) (intersection product : ℕ) : Prop :=
  let H := tripleExampleFactors a
  let K := tripleExampleFactors b
  let L := tripleExampleFactors c
  H * K = K * H ∧ H * L = L * H ∧ K * L = L * K ∧
  (H * K ∩ L).card = intersection ∧ (H * K * L).card = product

-- x.grp.cosets.product-of-subgroups.19(c). The first and third triples both permute.
theorem exercisePermutingTripleProductsStillDiffer :
    checkedPermutingTriple (Multiplicative.ofAdd (1, 0) : TripleExampleKlein)
      (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 1)) 2 4 ∧
    checkedPermutingTriple (Multiplicative.ofAdd (1, 0, 0) : TripleExampleCube)
      (Multiplicative.ofAdd (0, 1, 0)) (Multiplicative.ofAdd (0, 0, 1)) 1 8 := by
  unfold checkedPermutingTriple
  dsimp only
  decide

end

section

open Subgroup

-- x.grp.cosets.product-of-subgroups.14. Conjugation moves the fixed point.
theorem symmetricStabilizerMovedPoint {α : Type*} (p g : Equiv.Perm α) (a : α) :
    p * g * p⁻¹ ∈ MulAction.stabilizer (Equiv.Perm α) (p a) ↔
      g ∈ MulAction.stabilizer (Equiv.Perm α) a := by
  change p (g (p.symm (p a))) = p a ↔ g a = a
  rw [p.symm_apply_apply, p.injective.eq_iff]

theorem symmetricLastStabilizerNotNormal (m : ℕ) :
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin (m + 3))) (Fin.last (m + 2))).Normal := by
  let top : Fin (m + 3) := Fin.last (m + 2)
  let penultimate : Fin (m + 3) := ⟨m + 1, by omega⟩
  let zero : Fin (m + 3) := ⟨0, by omega⟩
  let t := Equiv.swap penultimate top
  let a := Equiv.swap zero penultimate
  have h0 : top ≠ zero := fun e => by
    have := congrArg Fin.val e
    change m + 2 = 0 at this
    omega
  have hp : top ≠ penultimate := fun e => by
    have := congrArg Fin.val e
    change m + 2 = m + 1 at this
    omega
  have hnot : penultimate ≠ zero := fun e => by
    have := congrArg Fin.val e
    change m + 1 = 0 at this
    omega
  have ha : a ∈ MulAction.stabilizer (Equiv.Perm (Fin (m + 3))) top :=
    Equiv.swap_apply_of_ne_of_ne h0 hp
  intro normal
  have conj := normal.conj_mem a ha t
  have ht : t penultimate = top := Equiv.swap_apply_left _ _
  change t * a * t⁻¹ ∈ MulAction.stabilizer (Equiv.Perm (Fin (m + 3))) top at conj
  rw [← ht, symmetricStabilizerMovedPoint] at conj
  have free : a penultimate = penultimate := conj
  rw [show a penultimate = zero from Equiv.swap_apply_right _ _] at free
  exact hnot free.symm

theorem symmetricThreeCycleIsAlternating :
    zpowers (finRotate 3) = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · exact zpowers_le.mpr (Equiv.Perm.mem_alternatingGroup.mpr (by decide))
  · intro p hp
    have even : ∀ p : Equiv.Perm (Fin 3),
        p.sign = 1 → p = 1 ∨ p = finRotate 3 ∨ p = finRotate 3 ^ 2 := by decide
    rcases even p (Equiv.Perm.mem_alternatingGroup.mp hp) with rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · exact pow_mem (mem_zpowers _) 2

theorem symmetricThreeCycleNormal : (zpowers (finRotate 3)).Normal := by
  rw [symmetricThreeCycleIsAlternating]
  infer_instance

theorem symmetricTwoFactorNormalities :
    (MulAction.stabilizer (Equiv.Perm (Fin 2)) (Fin.last 1)).Normal ∧
      (zpowers (finRotate 2)).Normal := by
  have perms : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = finRotate 2 := by decide
  have trivial : MulAction.stabilizer (Equiv.Perm (Fin 2)) (Fin.last 1) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro p hp
    rcases perms p with rfl | rfl
    · exact one_mem _
    · exact False.elim ((by decide : finRotate 2 (Fin.last 1) ≠ Fin.last 1) hp)
  have full : zpowers (finRotate 2) = ⊤ := by
    apply top_unique
    intro p _
    rcases perms p with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  rw [trivial, full]
  exact ⟨inferInstance, inferInstance⟩

-- The conjugate by (1 2) cannot be a power of c, since it fails to commute with c.
theorem symmetricLongCycleNotNormal (m : ℕ) : ¬ (zpowers (finRotate (m + 4))).Normal := by
  let a : Fin (m + 4) := ⟨0, by omega⟩
  let b : Fin (m + 4) := ⟨1, by omega⟩
  let c : Fin (m + 4) := ⟨2, by omega⟩
  let d : Fin (m + 4) := ⟨3, by omega⟩
  let r := finRotate (m + 4)
  let t := Equiv.swap a b
  let s := t * r * t⁻¹
  have rab : r a = b := finRotate_of_lt (by omega)
  have rbc : r b = c := finRotate_of_lt (by omega)
  have rcd : r c = d := finRotate_of_lt (by omega)
  have cne_a : c ≠ a := fun e => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val e)
  have cne_b : c ≠ b := fun e => (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val e)
  have tc : t c = c := Equiv.swap_apply_of_ne_of_ne cne_a cne_b
  have sa : s a = c := by
    change (t * r * (Equiv.swap a b)⁻¹) a = c
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, rbc, tc]
  have sb : s b = a := by
    change (t * r * (Equiv.swap a b)⁻¹) b = a
    rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, rab, show t b = a from Equiv.swap_apply_right _ _]
  intro normal
  have hs : s ∈ zpowers r := normal.conj_mem r (mem_zpowers _) t
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hs
  have comm : Commute s r := hk ▸ (Commute.refl r).zpow_left k
  have atPoint := congrArg (fun p : Equiv.Perm (Fin (m + 4)) => p a) comm.eq
  change s (r a) = r (s a) at atPoint
  rw [rab, sb, sa, rcd] at atPoint
  exact (by decide : (0 : ℕ) ≠ 3) (congrArg Fin.val atPoint)

end

section

open Complex
open scoped ComplexConjugate Pointwise

private noncomputable def reflectAt (θ : ℝ) (z : ℂ) : ℂ :=
  exp ((2 * θ : ℝ) * I) * conj z

private theorem conjImaginaryReal (t : ℝ) : conj ((t : ℂ) * I) = -((t : ℂ) * I) := by
  rw [map_mul, conj_ofReal, conj_I, mul_neg]

-- Exercise 18(c). The line of a reflection is parameterized by real multiples
-- of the unit complex number of argument θ.
theorem reflectionFixesLineAtAngle (θ t : ℝ) :
    reflectAt θ (exp ((θ : ℂ) * I) * t) = exp ((θ : ℂ) * I) * t := by
  unfold reflectAt
  rw [map_mul, ← exp_conj, conjImaginaryReal, conj_ofReal, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

theorem reflectionCompositionAngleDifference (θ φ : ℝ) (z : ℂ) :
    reflectAt θ (reflectAt φ z) = exp ((2 * (θ - φ) : ℝ) * I) * z := by
  unfold reflectAt
  rw [map_mul, ← exp_conj, conjImaginaryReal, conj_conj, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

-- With right-to-left composition, s = conjugation and r a rotation by
-- 2π/n, the mirror of sr^a has angle -aπ/n relative to the mirror of s.
theorem rotatedReflectionAxis (n : ℕ) (a : ℤ) (z : ℂ) :
    conj (exp ((((2 * (a : ℝ) * Real.pi / n : ℝ) : ℂ) * I)) * z) =
      reflectAt (-(a : ℝ) * Real.pi / n) z := by
  unfold reflectAt
  rw [map_mul, ← exp_conj, conjImaginaryReal]
  congr 2
  push_cast
  ring

theorem perpendicularReflectionCompositionIsHalfTurn (θ : ℝ) (z : ℂ) :
    reflectAt (θ + Real.pi / 2) (reflectAt θ z) = -z := by
  rw [reflectionCompositionAngleDifference]
  have angle : 2 * (θ + Real.pi / 2 - θ) = Real.pi := by ring
  rw [angle, exp_pi_mul_I, neg_one_mul]

theorem halfTurnCommutesWithReflection (θ : ℝ) (z : ℂ) :
    reflectAt θ (-z) = -reflectAt θ z := by
  simp [reflectAt]

theorem reducedAxisDifferenceIsRightAngle (n d : ℕ) (hn : 0 < n) :
    (d : ℝ) * Real.pi / n = Real.pi / 2 ↔ 2 * d = n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have p := Real.pi_ne_zero
  constructor
  · intro h
    field_simp [n0, p] at h
    have e : (2 : ℝ) * d = n := by linarith
    exact_mod_cast e
  · intro h
    have e : (2 : ℝ) * d = n := by exact_mod_cast h
    field_simp [n0, p]
    linarith

end

end Arche.Lessons.Cosets.SubgroupProducts
