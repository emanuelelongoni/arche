import Mathlib

namespace Arche.Lessons.Cosets.ProductThroughTransversals

open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- `grp.cosets.product-through-transversals`. The intersection inside H. -/
abbrev inH (H K : Subgroup G) : Subgroup H := K.comap H.subtype

/-- `grp.cosets.product-through-transversals`. The intersection inside K. -/
abbrev inK (H K : Subgroup G) : Subgroup K := H.comap K.subtype

/-- `grp.cosets.product-through-transversals`. Multiplication with a representative from H. -/
def multiply (T : Set H) (p : T × K) : ↥((H : Set G) * (K : Set G)) :=
  ⟨(p.1.val : G) * p.2, Set.mul_mem_mul p.1.val.property p.2.property⟩

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, step 1.
IsComplement here means unique factorisation, the equivalent condition (ii) in
`grp.cosets.transversal`. The same convention gives right transversals with factors reversed. -/
theorem multiplySurjective (T : Set H) (left : Subgroup.IsComplement T (inH H K)) :
    Function.Surjective (multiply (K := K) T) := by
  rintro ⟨g, hg⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨⟨t, x⟩, hx⟩ := left.2 ⟨h, hh⟩
  have hxG : (t.val : G) * (x.val : G) = h := congrArg Subtype.val hx
  refine ⟨(t, ⟨(x.val : G) * k, K.mul_mem x.property hk⟩), Subtype.ext ?_⟩
  change (t.val : G) * ((x.val : G) * k) = h * k
  rw [← mul_assoc, hxG]

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, step 2.
Solve for the overlap y = t⁻¹t' = kk'⁻¹ as in the cited product-fibre lemma. -/
theorem multiplyInjective (T : Set H) (left : Subgroup.IsComplement T (inH H K)) :
    Function.Injective (multiply (K := K) T) := by
  rintro ⟨t, k⟩ ⟨t', k'⟩ heq
  have eq : (t.val : G) * k = (t'.val : G) * k' := congrArg Subtype.val heq
  have overlap : ((t.val : G)⁻¹ * t'.val) = (k : G) * (k' : G)⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    rw [mul_assoc, ← eq, inv_mul_cancel_left]
  let y : inH H K := ⟨t.val⁻¹ * t'.val,
    show (t.val : G)⁻¹ * t'.val ∈ K by rw [overlap]; exact K.mul_mem k.property (K.inv_mem k'.property)⟩
  have e : t.val * y.val = t'.val * (1 : inH H K).val := by
    change t.val * (t.val⁻¹ * t'.val) = t'.val * 1
    simp
  have pair := left.1
    (a₁ := (t, y)) (a₂ := (t', 1)) e
  have ht : t = t' := congrArg Prod.fst pair
  subst t'
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, steps 1–2. -/
theorem partOne (T : Set H) (left : Subgroup.IsComplement T (inH H K)) :
    Function.Bijective (multiply (K := K) T) :=
  ⟨multiplyInjective T left, multiplySurjective T left⟩

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`. View the overlap inside K. -/
def overlapInK (H K : Subgroup G) : ↥(H ⊓ K) ≃ inK H K where
  toFun x := ⟨⟨x, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, step 3. -/
theorem splitK (S : Set K) (right : Subgroup.IsComplement (inK H K) S) :
    Function.Bijective (fun p : ↥(H ⊓ K) × S => (overlapInK H K p.1).val * p.2.val) :=
  right.comp
    (Equiv.prodCongr (overlapInK H K) (Equiv.refl S)).bijective

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, step 4.
The expression is parenthesised as t(xs) to exhibit the composition. -/
theorem partTwo (T : Set H) (S : Set K)
    (left : Subgroup.IsComplement T (inH H K)) (right : Subgroup.IsComplement (inK H K) S) :
    Function.Bijective (fun p : T × ↥(H ⊓ K) × S =>
      multiply T (p.1, (overlapInK H K p.2.1).val * p.2.2.val)) :=
  (partOne T left).comp (Function.Bijective.prodMap Function.bijective_id (splitK S right))

/-- `grp.cosets.product-through-transversals.proof-factor-in-h`, step 5. -/
theorem count (T : Set H) (left : Subgroup.IsComplement T (inH H K)) [Finite H] [Finite K] :
    Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card T * Nat.card K ∧
    Nat.card T = (inH H K).index := by
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ (partOne T left))]
  exact ⟨rfl, left.card_left⟩

/-- `grp.cosets.product-through-transversals` and its proof
`grp.cosets.product-through-transversals.proof-factor-in-h`, steps 1–5. -/
theorem productThroughTransversals (T : Set H) (left : Subgroup.IsComplement T (inH H K)) :
    Function.Bijective (multiply (K := K) T) ∧
    (∀ S : Set K, Subgroup.IsComplement (inK H K) S →
      Function.Bijective (fun p : T × ↥(H ⊓ K) × S =>
        multiply T (p.1, (overlapInK H K p.2.1).val * p.2.2.val))) ∧
    (∀ [Finite H] [Finite K],
      Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card T * Nat.card K ∧
      Nat.card T = (inH H K).index) :=
  ⟨partOne T left, fun S right => partTwo T S left right, count T left⟩

/-- `grp.cosets.product-formula.proof-choose-representatives`. Identify the overlap inside H. -/
def overlapInH (H K : Subgroup G) : ↥(H ⊓ K) ≃ inH H K where
  toFun x := ⟨⟨x, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `grp.cosets.product-formula.proof-choose-representatives`, steps 1–3.
This uses the cross-multiplied form of Lagrange and of the final count. -/
theorem productCard (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card ↥((H : Set G) * (K : Set G)) * Nat.card ↥(H ⊓ K) =
      Nat.card H * Nat.card K := by
  obtain ⟨T, left, _⟩ := (inH H K).exists_isComplement_left 1
  obtain ⟨card, index⟩ := count T left
  calc
    _ = ((inH H K).index * Nat.card K) * Nat.card (inH H K) := by
      rw [card, index, Nat.card_congr (overlapInH H K)]
    _ = ((inH H K).index * Nat.card (inH H K)) * Nat.card K := by ac_rfl
    _ = _ := by rw [Subgroup.index_mul_card]

/-- `grp.cosets.product-formula.proof-choose-representatives`.
The division formula and its trivial-intersection consequence. -/
theorem finiteCount (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card ↥((H : Set G) * (K : Set G)) =
      (Nat.card H * Nat.card K) / Nat.card ↥(H ⊓ K) ∧
    (H ⊓ K = ⊥ → Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card H * Nat.card K) := by
  let : Finite ↥(H ⊓ K) := Finite.of_injective
    (fun x => (⟨x, x.property.1⟩ : H)) (fun _ _ h => Subtype.ext (congrArg (fun z : H => (z : G)) h))
  have card := productCard H K
  constructor
  · rw [← card, Nat.mul_div_cancel _ Nat.card_pos]
  · intro trivial
    simpa [trivial] using card

/-- The S₃ boundary example for `grp.cosets.product-through-transversals` from
`library/evidence/uniform-fibres.md`. The two product sets have sizes six and four. -/
theorem leftTransversalWitness :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let X : Finset (Equiv.Perm (Fin 3)) := {1, a}
    let S : Finset (Equiv.Perm (Fin 3)) := {1, b, a * b}
    (S * X).card = 6 ∧ (X * S).card = 4 := by
  decide


end Arche.Lessons.Cosets.ProductThroughTransversals
