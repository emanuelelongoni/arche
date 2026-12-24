import Arche.Lessons.Rings.SeveralRemaindersImage

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim2
open Arche.Rings.SeveralRemaindersImage
open Ideal.Quotient (mk)

/-!
Certificate for the claim `m2` of `dev.ring.crt.pair.which-remainders-occur`, stated in the section
"Nothing else can go wrong". `R` is a ring that need not be commutative, and `I` and `J` are
two-sided ideals.

As in the text, `difference` sends the pair `(r + I, s + J)` to `r - s + (I + J)`. It is well
defined because `I` and `J` are contained in `I + J`. By the theorem `ring.crt.image`
(`existsSolution`) the pairs that go to `0` are those that occur. These correspond to the classes
modulo `I ∩ J`, a translation carries them to the pairs that go to another class, and the pairs are
counted by the classes to which they go.
-/

universe u

variable {R : Type u} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]

/-- The sum of two two-sided ideals is two-sided. -/
instance sup_isTwoSided : (I ⊔ J).IsTwoSided := ⟨fun {a} b ha => by
  obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul]
  exact Submodule.add_mem_sup (I.mul_mem_right b hi) (J.mul_mem_right b hj)⟩

/-- The intersection of two two-sided ideals is two-sided. -/
instance inf_isTwoSided : (I ⊓ J).IsTwoSided :=
  ⟨fun b ha => ⟨I.mul_mem_right b ha.1, J.mul_mem_right b ha.2⟩⟩

/-- The map that sends `(r + I, s + J)` to `r - s + (I + J)`. -/
def difference : (R ⧸ I) × (R ⧸ J) →+ R ⧸ (I ⊔ J) :=
  (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J)).toAddMonoidHom.comp (AddMonoidHom.fst _ _) -
    (Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)

theorem difference_mk (r s : R) : difference I J (mk I r, mk J s) = mk (I ⊔ J) (r - s) := rfl

/-- Every class is reached. -/
theorem difference_surjective : Function.Surjective (difference I J) := by
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨(mk I r, mk J 0), by rw [difference_mk, sub_zero]⟩

/-- The pairs that go to `0` are those that occur. -/
theorem difference_eq_zero (p : (R ⧸ I) × (R ⧸ J)) :
    difference I J p = 0 ↔ ∃ x : R, (mk I x, mk J x) = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [difference_mk, Ideal.Quotient.eq_zero_iff_mem, ← existsSolution]
  simp only [solves, Prod.mk.injEq, Ideal.Quotient.eq]

/-- The pair of remainders, as a map on the classes modulo `I ∩ J`. -/
def both : R ⧸ (I ⊓ J) →+* (R ⧸ I) × (R ⧸ J) :=
  (Ideal.Quotient.factor inf_le_left).prod (Ideal.Quotient.factor inf_le_right)

theorem both_mk (x : R) : both I J (mk (I ⊓ J) x) = (mk I x, mk J x) := rfl

/-- Two elements with the same pair differ by an element of `I ∩ J`. -/
theorem both_injective : Function.Injective (both I J) := by
  intro a b h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [both_mk, both_mk, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at h
  exact Ideal.Quotient.eq.mpr h

/-- As many pairs occur as there are classes modulo `I ∩ J`. -/
noncomputable def occurring : R ⧸ (I ⊓ J) ≃ {p // difference I J p = 0} :=
  Equiv.ofBijective
    (fun c => ⟨both I J c, by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (difference_eq_zero I J _).mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => both_injective I J (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      obtain ⟨x, hx⟩ := (difference_eq_zero I J p).mp hp
      exact ⟨mk (I ⊓ J) x, Subtype.ext hx⟩⟩

/-- Adding a pair that goes to `c` carries the pairs that go to `0` to those that go to `c`. -/
def translate (q : (R ⧸ I) × (R ⧸ J)) :
    {p // difference I J p = 0} ≃ {p // difference I J p = difference I J q} :=
  (Equiv.addRight q).subtypeEquiv fun p => by
    rw [Equiv.coe_addRight, map_add, add_eq_right]

/-- Equally many pairs go to every class. -/
theorem card_fibre (c : R ⧸ (I ⊔ J)) :
    Nat.card {p // difference I J p = c} = Nat.card (R ⧸ (I ⊓ J)) := by
  obtain ⟨q, rfl⟩ := difference_surjective I J c
  exact (Nat.card_congr ((occurring I J).trans (translate I J q))).symm

/-- The pairs, counted by the classes to which they go. -/
theorem card_mul [Finite (R ⧸ I)] [Finite (R ⧸ J)] :
    Nat.card (R ⧸ (I ⊓ J)) * Nat.card (R ⧸ (I ⊔ J)) = Nat.card (R ⧸ I) * Nat.card (R ⧸ J) := by
  have : Finite (R ⧸ (I ⊔ J)) := Finite.of_surjective _ (difference_surjective I J)
  have := Fintype.ofFinite (R ⧸ (I ⊔ J))
  rw [← Nat.card_prod (R ⧸ I), ← Nat.card_congr (Equiv.sigmaFiberEquiv (difference I J)),
    Nat.card_sigma, Finset.sum_congr rfl fun c _ => card_fibre I J c,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- The claim `m2`. -/
theorem certificate (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    [Finite (R ⧸ I)] [Finite (R ⧸ J)] :
    -- `I ⊔ J` is the ideal of the sums, and `I ⊓ J` is the intersection
    (∀ z : R, z ∈ I ⊔ J ↔ ∃ i ∈ I, ∃ j ∈ J, i + j = z) ∧ (∀ z : R, z ∈ I ⊓ J ↔ z ∈ I ∧ z ∈ J) ∧
    -- the class of `r - s` does not depend on the names `r` and `s`
    (∀ r r' s s' : R, mk I r = mk I r' → mk J s = mk J s' →
      mk (I ⊔ J) (r - s) = mk (I ⊔ J) (r' - s')) ∧
    -- the map: an additive homomorphism, onto; the pairs that occur go to `0`; equal fibres
    (∃ δ : (R ⧸ I) × (R ⧸ J) →+ R ⧸ (I ⊔ J),
      (∀ r s : R, δ (mk I r, mk J s) = mk (I ⊔ J) (r - s)) ∧
      Function.Surjective δ ∧
      (∀ p, δ p = 0 ↔ ∃ x : R, (mk I x, mk J x) = p) ∧
      ∀ c, Nat.card {p // δ p = c} = Nat.card (R ⧸ (I ⊓ J))) ∧
    -- the numbers of classes are finite, and the count
    Finite (R ⧸ (I ⊓ J)) ∧ Finite (R ⧸ (I ⊔ J)) ∧
    Nat.card (R ⧸ (I ⊓ J)) * Nat.card (R ⧸ (I ⊔ J)) = Nat.card (R ⧸ I) * Nat.card (R ⧸ J) := by
  refine ⟨fun _ => Submodule.mem_sup, fun _ => Submodule.mem_inf, fun r r' s s' hr hs => ?_,
    ⟨difference I J, difference_mk I J, difference_surjective I J, difference_eq_zero I J,
      card_fibre I J⟩,
    Finite.of_injective _ (both_injective I J),
    Finite.of_surjective _ (difference_surjective I J), card_mul I J⟩
  rw [← difference_mk, ← difference_mk, hr, hs]

end Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim2
