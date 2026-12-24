import Mathlib

namespace Arche.Lessons.Products.MultiplicationHomomorphism

open scoped Pointwise
open SemidirectProduct

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- grp.products.multiplication-homomorphism-iff-commute: the underlying map. -/
def directValue (p : H × K) : G := (p.1 : G) * (p.2 : G)

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
step 1: cancel the outer letters of the two products. -/
theorem compareProducts (p q : H × K) :
    directValue (p * q) = directValue p * directValue q ↔
      (q.1 : G) * (p.2 : G) = (p.2 : G) * (q.1 : G) := by
  change ((p.1 : G) * q.1) * ((p.2 : G) * q.2) =
    ((p.1 : G) * p.2) * ((q.1 : G) * q.2) ↔ _
  rw [mul_assoc (p.1 : G) (q.1 : G), mul_assoc (p.1 : G) (p.2 : G), mul_right_inj]
  rw [← mul_assoc, ← mul_assoc, mul_left_inj]

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
step 2: the homomorphism given by elementwise commutation. -/
def directMap (comm : ∀ (h : H) (k : K), (h : G) * k = (k : G) * h) : H × K →* G where
  toFun := directValue
  map_one' := one_mul 1
  map_mul' p q := (compareProducts p q).2 (comm q.1 p.2)

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
steps 2–3: the converse tests the pairs `(1,k)` and `(h,1)`. -/
theorem directCriterion :
    (∀ p q : H × K, directValue (p * q) = directValue p * directValue q) ↔
      ∀ (h : H) (k : K), (h : G) * k = (k : G) * h := by
  constructor
  · intro preserves h k
    exact (compareProducts (1, k) (h, 1)).1 (preserves (1, k) (h, 1))
  · intro comm p q
    exact (directMap comm).map_mul p q

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
step 4: the set product is the carrier of the image subgroup. -/
theorem directImage (comm : ∀ (h : H) (k : K), (h : G) * k = (k : G) * h) :
    (↑(directMap comm).range : Set G) = (H : Set G) * (K : Set G) := by
  ext g
  change (∃ p : H × K, directValue p = g) ↔ _
  constructor
  · rintro ⟨⟨h, k⟩, rfl⟩
    exact Set.mul_mem_mul h.property k.property
  · intro hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
step 5: the kernel pairs are exactly the inverse pairs from the intersection. -/
theorem directKernel (comm : ∀ (h : H) (k : K), (h : G) * k = (k : G) * h)
    (p : H × K) :
    p ∈ (directMap comm).ker ↔ ∃ x : ↥(H ⊓ K),
      (p.1 : G) = x ∧ (p.2 : G) = (x : G)⁻¹ := by
  change (p.1 : G) * p.2 = 1 ↔ _
  constructor
  · intro hp
    have eq : (p.2 : G) = (p.1 : G)⁻¹ := eq_inv_of_mul_eq_one_right hp
    have hk : (p.1 : G) ∈ K := by simpa [eq] using K.inv_mem p.2.property
    exact ⟨⟨p.1, p.1.property, hk⟩, rfl, eq⟩
  · rintro ⟨x, h, k⟩
    rw [h, k, mul_inv_cancel]

/-- grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products,
step 5: the inverse pair map is bijective and multiplicative. -/
noncomputable def directKernelEquiv (comm : ∀ (h : H) (k : K), (h : G) * k = (k : G) * h) :
    (H ⊓ K : Subgroup G) ≃* (directMap comm).ker := by
  let pair (x : ↥(H ⊓ K)) : (directMap comm).ker :=
    ⟨(⟨x, x.property.1⟩, ⟨(x : G)⁻¹, K.inv_mem x.property.2⟩),
      (directKernel comm _).2 ⟨x, rfl, rfl⟩⟩
  refine MulEquiv.ofBijective
    ({ toFun := pair
       map_one' := ?_
       map_mul' := ?_ } : ↥(H ⊓ K) →* (directMap comm).ker) ⟨?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> simp [pair]
  · intro x y
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · rfl
    · change ((x : G) * y)⁻¹ = (x : G)⁻¹ * (y : G)⁻¹
      rw [mul_inv_rev]
      exact (comm ⟨(x : G)⁻¹, H.inv_mem x.property.1⟩
        ⟨(y : G)⁻¹, K.inv_mem y.property.2⟩).symm
  · intro x y eq
    exact Subtype.ext (congrArg (fun p : (directMap comm).ker => (p.val.1 : G)) eq)
  · intro p
    obtain ⟨x, h, k⟩ := (directKernel comm p.val).1 p.property
    exact ⟨x, Subtype.ext (Prod.ext (Subtype.ext h.symm) (Subtype.ext k.symm))⟩

/-- grp.products.multiplication-homomorphism-iff-commute and its proof
grp.products.multiplication-homomorphism-iff-commute.proof-compare-the-two-products.
The homomorphism in the image and kernel statements is the product-preserving map
from the forward construction, which also preserves the identity. -/
theorem directByComparing :
    ((∀ p q : H × K, directValue (p * q) = directValue p * directValue q) ↔
      ∀ (h : H) (k : K), (h : G) * k = (k : G) * h) ∧
    ∀ comm : (∀ (h : H) (k : K), (h : G) * k = (k : G) * h),
      (↑(directMap comm).range : Set G) = (H : Set G) * (K : Set G) ∧
      (∀ p : H × K, p ∈ (directMap comm).ker ↔ ∃ x : ↥(H ⊓ K),
        (p.1 : G) = x ∧ (p.2 : G) = (x : G)⁻¹) ∧
      ∃ e : ↥(H ⊓ K) ≃* (directMap comm).ker, ∀ x,
        ((e x).val.1 : G) = x ∧ ((e x).val.2 : G) = (x : G)⁻¹ :=
  ⟨directCriterion, fun comm => ⟨directImage comm, directKernel comm,
    directKernelEquiv comm, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 0.
Mathlib supplies the conjugation automorphisms and their composition law. -/
def conjugation (normalises : H ≤ Subgroup.normalizer (K : Set G)) : H →* MulAut K :=
  K.normalizerMonoidHom.comp (Subgroup.inclusion normalises)

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 0:
the conjugation action has the prescribed value in the ambient group. -/
theorem conjugationValue (normalises : H ≤ Subgroup.normalizer (K : Set G)) (h : H) (k : K) :
    ((conjugation normalises h k : K) : G) = (h : G) * k * (h : G)⁻¹ := rfl

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 1:
Mathlib's lift works here, but the proof below displays the rearrangement in the atom. -/
def semidirectMap (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    K ⋊[conjugation normalises] H →* G where
  toFun p := (p.left : G) * p.right
  map_one' := one_mul 1
  map_mul' p q := by
    change (↑(p.left * conjugation normalises p.right q.left) : G) *
      (↑(p.right * q.right) : G) = ((p.left : G) * p.right) * ((q.left : G) * q.right)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, conjugationValue]
    group

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 2:
the image subgroup has carrier KH. -/
theorem semidirectImage (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    (↑(semidirectMap normalises).range : Set G) = (K : Set G) * (H : Set G) := by
  ext g
  change (∃ p : K ⋊[conjugation normalises] H, (p.left : G) * p.right = g) ↔ _
  constructor
  · rintro ⟨⟨k, h⟩, rfl⟩
    exact Set.mul_mem_mul k.property h.property
  · intro hg
    obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨⟨⟨k, hk⟩, ⟨h, hh⟩⟩, rfl⟩

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 2:
both inclusions are obtained by moving a factor across. -/
theorem productSwap (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    (K : Set G) * (H : Set G) = (H : Set G) * (K : Set G) := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hg
    let a : H := ⟨h, hh⟩
    let b : K := ⟨k, hk⟩
    refine Set.mem_mul.mpr ⟨h, hh, _, (conjugation normalises a⁻¹ b).property, ?_⟩
    rw [conjugationValue]
    change h * (h⁻¹ * k * h⁻¹⁻¹) = k * h
    group
  · intro g hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    refine Set.mem_mul.mpr ⟨_, (conjugation normalises ⟨h, hh⟩ ⟨k, hk⟩).property, h, hh, ?_⟩
    rw [conjugationValue]
    change h * k * h⁻¹ * h = h * k
    group

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 3:
a pair maps to the identity exactly when it is an inverse pair from the intersection. -/
theorem semidirectKernel (normalises : H ≤ Subgroup.normalizer (K : Set G))
    (p : K ⋊[conjugation normalises] H) :
    p ∈ (semidirectMap normalises).ker ↔ ∃ x : ↥(H ⊓ K),
      (p.left : G) = (x : G)⁻¹ ∧ (p.right : G) = x := by
  change (p.left : G) * p.right = 1 ↔ _
  constructor
  · intro hp
    have eq : (p.left : G) = (p.right : G)⁻¹ := eq_inv_of_mul_eq_one_left hp
    have hk : (p.right : G) ∈ K := by simpa [eq] using K.inv_mem p.left.property
    exact ⟨⟨p.right, p.right.property, hk⟩, eq, rfl⟩
  · rintro ⟨x, k, h⟩
    rw [k, h, inv_mul_cancel]

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 4:
multiplying the inverse pairs with the twisted law makes a group isomorphism. -/
noncomputable def semidirectKernelEquiv (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    (H ⊓ K : Subgroup G) ≃* (semidirectMap normalises).ker := by
  let pair (x : ↥(H ⊓ K)) : (semidirectMap normalises).ker :=
    ⟨⟨⟨(x : G)⁻¹, K.inv_mem x.property.2⟩, ⟨x, x.property.1⟩⟩,
      (semidirectKernel normalises _).2 ⟨x, rfl, rfl⟩⟩
  refine MulEquiv.ofBijective
    ({ toFun := pair
       map_one' := ?_
       map_mul' := ?_ } : ↥(H ⊓ K) →* (semidirectMap normalises).ker) ⟨?_, ?_⟩
  · apply Subtype.ext
    apply SemidirectProduct.ext <;> apply Subtype.ext <;> simp [pair]
  · intro x y
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change ((x : G) * y)⁻¹ = (x : G)⁻¹ *
        ((conjugation normalises ⟨x, x.property.1⟩
          ⟨(y : G)⁻¹, K.inv_mem y.property.2⟩ : K) : G)
      rw [conjugationValue]
      change ((x : G) * y)⁻¹ = (x : G)⁻¹ * ((x : G) * (y : G)⁻¹ * (x : G)⁻¹)
      group
    · rfl
  · intro x y eq
    exact Subtype.ext (congrArg (fun p : (semidirectMap normalises).ker => (p.val.right : G)) eq)
  · intro p
    obtain ⟨x, k, h⟩ := (semidirectKernel normalises p.val).1 p.property
    exact ⟨x, Subtype.ext (SemidirectProduct.ext (Subtype.ext k.symm) (Subtype.ext h.symm))⟩

/-- grp.products.multiplication-from-semidirect: the quotient by the displayed kernel
is isomorphic to the subgroup with carrier KH. -/
noncomputable def semidirectQuotient (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    (K ⋊[conjugation normalises] H) ⧸ (semidirectMap normalises).ker ≃*
      (semidirectMap normalises).range :=
  QuotientGroup.quotientKerEquivRange (semidirectMap normalises)

/-- grp.products.multiplication-from-semidirect.proof-move-h-past-k, step 5.
The quotient equivalence identifies the image cardinality with the kernel index.
Lagrange's theorem gives the resulting kernel-times-image count. -/
theorem semidirectCount (normalises : H ≤ Subgroup.normalizer (K : Set G))
    [Finite H] [Finite K] :
    Nat.card ↥((K : Set G) * (H : Set G)) = Nat.card K * Nat.card H / Nat.card (H ⊓ K : Subgroup G) := by
  let f := semidirectMap normalises
  have count := Subgroup.card_mul_index f.ker
  change Nat.card f.ker * Nat.card ((K ⋊[conjugation normalises] H) ⧸ f.ker) =
    Nat.card (K ⋊[conjugation normalises] H) at count
  rw [Nat.card_congr (semidirectQuotient normalises).toEquiv,
    ← Nat.card_congr (semidirectKernelEquiv normalises).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod] at count
  rw [← semidirectImage normalises]
  change Nat.card f.range = _
  rw [← count, mul_comm, Nat.mul_div_cancel]
  let : Finite (H ⊓ K : Subgroup G) :=
    Finite.of_injective (Subgroup.inclusion inf_le_left : (H ⊓ K : Subgroup G) →* H)
      (Subgroup.inclusion_injective inf_le_left)
  exact Nat.card_pos

/-- grp.products.multiplication-from-semidirect and its proof
grp.products.multiplication-from-semidirect.proof-move-h-past-k.
Steps 0 and 1 supply the action and multiplication homomorphism used throughout. -/
theorem semidirectByMoving (normalises : H ≤ Subgroup.normalizer (K : Set G)) :
    let φ := conjugation normalises
    let μ := semidirectMap normalises
    (∀ (h : H) (k : K), ((φ h k : K) : G) = (h : G) * k * (h : G)⁻¹) ∧
    (∀ p : K ⋊[φ] H, μ p = (p.left : G) * p.right) ∧
    (↑μ.range : Set G) = (K : Set G) * (H : Set G) ∧
    (K : Set G) * (H : Set G) = (H : Set G) * (K : Set G) ∧
    (∀ p : K ⋊[φ] H, p ∈ μ.ker ↔ ∃ x : ↥(H ⊓ K),
      (p.left : G) = (x : G)⁻¹ ∧ (p.right : G) = x) ∧
    (∃ e : ↥(H ⊓ K) ≃* μ.ker, ∀ x,
      ((e x).val.left : G) = (x : G)⁻¹ ∧ ((e x).val.right : G) = x) ∧
    Nonempty ((K ⋊[φ] H) ⧸ μ.ker ≃* μ.range) ∧
    (Finite H → Finite K →
      Nat.card ↥((K : Set G) * (H : Set G)) =
        Nat.card K * Nat.card H / Nat.card (H ⊓ K : Subgroup G)) :=
  ⟨conjugationValue normalises, fun _ => rfl, semidirectImage normalises,
    productSwap normalises, semidirectKernel normalises,
    ⟨semidirectKernelEquiv normalises, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨semidirectQuotient normalises⟩, fun _ _ => semidirectCount normalises⟩

/-- grp.products.false-multiplication-is-homomorphism.witness: the transposition (12)
with the letters numbered 0, 1, 2 in Lean. -/
def hSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- grp.products.false-multiplication-is-homomorphism.witness: the transposition (13). -/
def kSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- grp.products.false-multiplication-is-homomorphism.witness: the first two-element subgroup. -/
def witnessH : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = hSwap}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro a (rfl | rfl) <;> decide

/-- grp.products.false-multiplication-is-homomorphism.witness: the second two-element subgroup. -/
def witnessK : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = kSwap}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro a (rfl | rfl) <;> decide

/-- grp.products.false-multiplication-is-homomorphism.witness: the displayed products
act as (132) and (123), respectively, with zero-based letters. -/
theorem witnessProducts :
    ((hSwap * kSwap) 0 = 2 ∧ (hSwap * kSwap) 1 = 0 ∧ (hSwap * kSwap) 2 = 1) ∧
    ((kSwap * hSwap) 0 = 1 ∧ (kSwap * hSwap) 1 = 2 ∧ (kSwap * hSwap) 2 = 0) := by decide

/-- grp.products.false-multiplication-is-homomorphism and its witness:
the atom's test pairs fail to preserve multiplication. -/
theorem witnessFailure :
    let p : witnessH × witnessK := (1, ⟨kSwap, Or.inr rfl⟩)
    let q : witnessH × witnessK := (⟨hSwap, Or.inr rfl⟩, 1)
    directValue (p * q) ≠ directValue p * directValue q := by
  intro p q eq
  have different : hSwap * kSwap ≠ kSwap * hSwap := by decide
  exact different ((compareProducts p q).1 eq)

/-- grp.products.false-multiplication-is-homomorphism.witness:
the product of the two transpositions in reverse order is missing from HK. -/
theorem witnessNotClosed :
    let HK := (witnessH : Set (Equiv.Perm (Fin 3))) * (witnessK : Set (Equiv.Perm (Fin 3)))
    kSwap ∈ HK ∧ hSwap ∈ HK ∧ kSwap * hSwap ∉ HK := by
  intro HK
  refine ⟨Set.mem_mul.mpr ⟨1, witnessH.one_mem, kSwap, Or.inr rfl, one_mul kSwap⟩,
    Set.mem_mul.mpr ⟨hSwap, Or.inr rfl, 1, witnessK.one_mem, mul_one hSwap⟩, ?_⟩
  · intro mem
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp mem
    change h = 1 ∨ h = hSwap at hh
    change k = 1 ∨ k = kSwap at hk
    rcases hh with rfl | rfl <;> rcases hk with rfl | rfl <;>
      exact (by decide : ¬ _) eq

/-- grp.products.false-multiplication-is-homomorphism.witness: even after identifying
the same underlying set with an arbitrary group, the product function cannot be a
homomorphism. Its image is still HK, and that set fails closure. -/
theorem witnessNoGroupStructure {A : Type*} [Group A] (e : A ≃ witnessH × witnessK)
    (f : A →* Equiv.Perm (Fin 3)) (hf : ∀ a, f a = directValue (e a)) : False := by
  have image : (↑f.range : Set (Equiv.Perm (Fin 3))) =
      (witnessH : Set (Equiv.Perm (Fin 3))) * (witnessK : Set (Equiv.Perm (Fin 3))) := by
    ext g
    change (∃ a, f a = g) ↔ _
    constructor
    · rintro ⟨a, rfl⟩
      rw [hf]
      exact Set.mul_mem_mul (e a).1.property (e a).2.property
    · intro hg
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨a, ha⟩ := e.surjective (⟨h, hh⟩, ⟨k, hk⟩)
      exact ⟨a, by rw [hf, ha]; rfl⟩
  obtain ⟨kin, hin, missing⟩ := witnessNotClosed
  have kin' : kSwap ∈ f.range := by
    change kSwap ∈ (↑f.range : Set (Equiv.Perm (Fin 3)))
    rwa [image]
  have hin' : hSwap ∈ f.range := by
    change hSwap ∈ (↑f.range : Set (Equiv.Perm (Fin 3)))
    rwa [image]
  apply missing
  rw [← image]
  exact f.range.mul_mem kin' hin'

/-- grp.products.false-multiplication-is-homomorphism.witness: the displayed
(S_3) calculation and failure of closure. The least-order argument is separate. -/
theorem witnessS3 :
    (((hSwap * kSwap) 0 = 2 ∧ (hSwap * kSwap) 1 = 0 ∧ (hSwap * kSwap) 2 = 1) ∧
     ((kSwap * hSwap) 0 = 1 ∧ (kSwap * hSwap) 1 = 2 ∧ (kSwap * hSwap) 2 = 0)) ∧
    (let p : witnessH × witnessK := (1, ⟨kSwap, Or.inr rfl⟩)
     let q : witnessH × witnessK := (⟨hSwap, Or.inr rfl⟩, 1)
     directValue (p * q) ≠ directValue p * directValue q) ∧
    (let HK := (witnessH : Set (Equiv.Perm (Fin 3))) * (witnessK : Set (Equiv.Perm (Fin 3)))
     kSwap ∈ HK ∧ hSwap ∈ HK ∧ kSwap * hSwap ∉ HK) :=
  ⟨witnessProducts, witnessFailure, witnessNotClosed⟩

end Arche.Lessons.Products.MultiplicationHomomorphism
