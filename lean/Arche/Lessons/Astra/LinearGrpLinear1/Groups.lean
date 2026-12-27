import Mathlib

/-! The two permutation groups on the same underlying field. -/
set_option autoImplicit false

namespace Arche.Lessons.Astra.LinearGrpLinear1.Groups

universe u

variable {F : Type u} [Field F]

/-- Multiplication by a unit is an additive automorphism, with inverse multiplication
by its inverse. -/
def scalar (a : Fˣ) : F ≃+ F where
  toFun x := a.val * x
  invFun x := (↑a⁻¹ : F) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := mul_add _ _ _

def aff (F : Type u) [Field F] : Subgroup (Equiv.Perm F) where
  carrier := {f | ∃ a b : F, a ≠ 0 ∧ ∀ x, f x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a,b,ha,hf⟩ ⟨c,d,hc,hg⟩
    refine ⟨a*c, a*d+b, mul_ne_zero ha hc, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, hg, mul_add, mul_assoc, add_assoc]
  inv_mem' := by
    rintro f ⟨a,b,ha,hf⟩
    refine ⟨a⁻¹, -(a⁻¹*b), inv_ne_zero ha, fun x => f.injective ?_⟩
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x, hf, mul_add, mul_neg,
      mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ ha, add_assoc, neg_add_cancel, add_zero]

theorem mem_aff {f : Equiv.Perm F} :
    f ∈ aff F ↔ ∃ a b : F, a ≠ 0 ∧ ∀ x, f x = a * x + b := Iff.rfl

def hol (F : Type u) [Field F] : Subgroup (Equiv.Perm F) where
  carrier := {f | ∃ φ : F ≃+ F, ∃ b : F, ∀ x, f x = φ x + b}
  one_mem' := ⟨AddEquiv.refl _, 0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨φ,b,hf⟩ ⟨ψ,d,hg⟩
    refine ⟨ψ.trans φ, φ d + b, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, hg, map_add, add_assoc, AddEquiv.trans_apply]
  inv_mem' := by
    rintro f ⟨φ,b,hf⟩
    refine ⟨φ.symm, -φ.symm b, fun x => f.injective ?_⟩
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x, hf, map_add, map_neg, φ.apply_symm_apply,
      φ.apply_symm_apply, add_assoc, neg_add_cancel, add_zero]

theorem mem_hol {f : Equiv.Perm F} :
    f ∈ hol F ↔ ∃ φ : F ≃+ F, ∃ b : F, ∀ x, f x = φ x + b := Iff.rfl

theorem inclusion (F : Type u) [Field F] : aff F ≤ hol F := by
  intro f hf
  obtain ⟨a,b,ha,h⟩ := mem_aff.mp hf
  exact mem_hol.mpr ⟨scalar (Units.mk0 a ha), b, h⟩

/-- Evaluation at zero recovers the translation, then cancellation recovers the
additive automorphism. This counts either subgroup with the same argument. -/
private theorem count {A : Type u} (ρ : A → (F ≃+ F)) (hinj : Function.Injective ρ)
    (G : Subgroup (Equiv.Perm F))
    (hG : ∀ f : Equiv.Perm F, f ∈ G ↔ ∃ a : A, ∃ b : F, ∀ x, f x = ρ a x + b) :
    Nat.card G = Nat.card F * Nat.card A := by
  let t (p : F × A) : G :=
    ⟨(ρ p.2).toEquiv.trans (Equiv.addRight p.1), (hG _).mpr ⟨p.2, p.1, fun _ => rfl⟩⟩
  have bij : Function.Bijective t := by
    constructor
    · rintro ⟨b,a⟩ ⟨d,c⟩ h
      have e (x : F) : ρ a x + b = ρ c x + d := Equiv.congr_fun (congrArg Subtype.val h) x
      have h0 : b = d := by simpa using e 0
      subst d
      exact Prod.ext rfl (hinj (AddEquiv.ext fun x => add_right_cancel (e x)))
    · rintro ⟨f,hf⟩
      obtain ⟨a,b,h⟩ := (hG f).mp hf
      exact ⟨(b,a), Subtype.ext (Equiv.ext fun x => (h x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective t bij), Nat.card_prod]

theorem card_aff (F : Type u) [Field F] [Finite F] :
    Nat.card (aff F) = Nat.card F * (Nat.card F - 1) := by
  rw [← Nat.card_units F]
  refine count scalar ?_ (aff F) ?_
  · intro a b h
    apply Units.ext
    have e : a.val * 1 = b.val * 1 := DFunLike.congr_fun h 1
    simpa using e
  · intro f
    rw [mem_aff]
    constructor
    · rintro ⟨a,b,ha,h⟩
      exact ⟨Units.mk0 a ha, b, h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a.val, b, a.ne_zero, h⟩

theorem card_hol (F : Type u) [Field F] [Finite F] :
    Nat.card (hol F) = Nat.card F * Nat.card (F ≃+ F) :=
  count id Function.injective_id (hol F) fun _ => mem_hol

end Arche.Lessons.Astra.LinearGrpLinear1.Groups
