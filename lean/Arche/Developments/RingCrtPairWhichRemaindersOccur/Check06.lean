import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.Finite

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check06

universe u

/-- The intersection of two two-sided ideals is two-sided. -/
instance inf_isTwoSided {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊓ J).IsTwoSided :=
  ⟨fun b ha => ⟨Ideal.mul_mem_right b I ha.1, Ideal.mul_mem_right b J ha.2⟩⟩

/-- The map `R/(I ∩ J) → R/I × R/J` that sends the class of `r` to the pair of classes of `r`. -/
def phi {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    R ⧸ (I ⊓ J) →+* (R ⧸ I) × (R ⧸ J) :=
  Ideal.Quotient.lift (I ⊓ J) ((Ideal.Quotient.mk I).prod (Ideal.Quotient.mk J)) fun r hr => by
    rw [Submodule.mem_inf] at hr
    exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hr.1)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hr.2)

theorem phi_mk {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] (r : R) :
    phi I J (Ideal.Quotient.mk (I ⊓ J) r) =
      (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r) := rfl

theorem injective {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    Function.Injective (phi I J) := by
  intro x y h
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [phi_mk, phi_mk, Prod.mk.injEq] at h
  rw [Ideal.Quotient.eq, Submodule.mem_inf]
  exact ⟨Ideal.Quotient.eq.mp h.1, Ideal.Quotient.eq.mp h.2⟩

theorem sup_of_surjective {R : Type*} [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (h : Function.Surjective (phi I J)) : I ⊔ J = ⊤ := by
  obtain ⟨y, hy⟩ := h (1, 0)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [phi_mk, Prod.mk.injEq] at hy
  have h1 : x - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_one]; exact hy.1
  have h0 : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hy.2
  rw [Ideal.eq_top_iff_one]
  exact Submodule.mem_sup.mpr ⟨-(x - 1), neg_mem h1, x, h0, by rw [neg_sub, sub_add_cancel]⟩

/-- `R/(I ∩ J)` can be finite without `phi` being onto: `I = (8)`, `J = (12)` in `ℤ`. -/
theorem finite_not_onto :
    Finite (ℤ ⧸ (Ideal.span ({8} : Set ℤ) ⊓ Ideal.span {12})) ∧
    ¬ Function.Surjective (phi (Ideal.span ({8} : Set ℤ)) (Ideal.span {12})) := by
  constructor
  · refine Finite.of_surjective (fun k : Fin 24 =>
      Ideal.Quotient.mk (Ideal.span ({8} : Set ℤ) ⊓ Ideal.span {12}) (k.val : ℤ)) fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨⟨(x % 24).toNat, by omega⟩, ?_⟩
    rw [Ideal.Quotient.eq, Submodule.mem_inf, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton]
    change (8 : ℤ) ∣ ((x % 24).toNat : ℤ) - x ∧ (12 : ℤ) ∣ ((x % 24).toNat : ℤ) - x
    omega
  · intro h
    have htop := sup_of_surjective _ _ h
    rw [Ideal.eq_top_iff_one] at htop
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp htop
    rw [Ideal.mem_span_singleton] at hy hz
    omega

/-- The map is determined by its values on classes. It is injective; it is onto if the sizes
are finite and multiply; if it is onto then `I + J = R`; and finiteness of `R/(I ∩ J)` alone
does not make it onto. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      ∃ φ : R ⧸ (I ⊓ J) →+* (R ⧸ I) × (R ⧸ J),
        (∀ r : R, φ (Ideal.Quotient.mk (I ⊓ J) r) =
          (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r)) ∧
        -- statement 1
        Function.Injective φ ∧
        -- statement 3
        (Finite (R ⧸ I) → Finite (R ⧸ J) →
          Nat.card (R ⧸ (I ⊓ J)) = Nat.card (R ⧸ I) * Nat.card (R ⧸ J) →
          Function.Surjective φ) ∧
        -- statement 4
        (Function.Surjective φ → I ⊔ J = ⊤)) ∧
    -- statement 2 fails
    (∃ (R : Type) (_ : Ring R) (I J : Ideal R) (_ : I.IsTwoSided) (_ : J.IsTwoSided)
      (φ : R ⧸ (I ⊓ J) →+* (R ⧸ I) × (R ⧸ J)),
        (∀ r : R, φ (Ideal.Quotient.mk (I ⊓ J) r) =
          (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r)) ∧
        Finite (R ⧸ (I ⊓ J)) ∧ ¬ Function.Surjective φ) := by
  constructor
  · intro R _ I J _ _
    refine ⟨phi I J, phi_mk I J, injective I J, ?_, sup_of_surjective I J⟩
    intro _ _ hc
    refine ((injective I J).bijective_of_nat_card_le ?_).surjective
    rw [Nat.card_prod, hc]
  · exact ⟨ℤ, inferInstance, Ideal.span {8}, Ideal.span {12}, inferInstance, inferInstance,
      phi _ _, phi_mk _ _, finite_not_onto.1, finite_not_onto.2⟩

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check06
