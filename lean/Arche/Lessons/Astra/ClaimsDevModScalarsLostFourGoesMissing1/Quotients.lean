import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients
set_option autoImplicit false
open Submodule LinearMap


variable {B : Type} [AddCommGroup B]

/-- The submodule nB and the map induced by inclusion after reducing modulo n. -/
def multiples (B : Type) [AddCommGroup B] (n : ℕ) : Submodule ℤ B :=
  LinearMap.range (LinearMap.lsmul ℤ B (n : ℤ))

lemma mem_mult (n : ℕ) (b : B) : b ∈ multiples B n ↔ ∃ x : B, (n : ℤ) • x = b := Iff.rfl

def reduce (A : Submodule ℤ B) (n : ℕ) : (A ⧸ multiples A n) →ₗ[ℤ] (B ⧸ multiples B n) :=
  (multiples A n).mapQ (multiples B n) A.subtype (by
    intro a ha
    obtain ⟨x,rfl⟩ := (mem_mult n a).mp ha
    exact (mem_mult n _).mpr ⟨x.val,rfl⟩)

lemma killed (A : Submodule ℤ B) (n : ℕ) (a : A) :
    reduce A n (Submodule.Quotient.mk a) = 0 ↔ ∃ x : B, (n : ℤ) • x = a.val := by
  rw [reduce,mapQ_apply,Submodule.Quotient.mk_eq_zero,mem_mult]
  rfl

lemma criterion (A : Submodule ℤ B) (n : ℕ) :
    Function.Injective (reduce A n) ↔
    ∀ a : A, ∀ b : B, (n : ℤ) • b = a.val → ∃ x : A, (n : ℤ) • x = a := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a b hb
    exact (mem_mult n _).mp ((Submodule.Quotient.mk_eq_zero _).mp
      (h _ ((killed A n a).mpr ⟨b,hb⟩)))
  · intro h z hz
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective _ z)
    obtain ⟨b,hb⟩ := (killed A n a).mp hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_mult n _).mpr (h a b hb))

def pair : Submodule ℤ (ZMod 4) := LinearMap.ker (LinearMap.lsmul ℤ (ZMod 4) 2)

lemma pair_mem : ∀ x : ZMod 4, x ∈ pair ↔ x = 0 ∨ x = 2 := by
  change ∀ x : ZMod 4, (2:ℤ) • x = 0 ↔ x = 0 ∨ x = 2
  decide

def axis : Submodule ℤ (ℤ × ZMod 2) := LinearMap.ker (LinearMap.snd ℤ ℤ (ZMod 2))

lemma m5 :
    (∀ x : ZMod 4, x ∈ pair ↔ x = 0 ∨ x = 2) ∧
    ¬Function.Injective (reduce pair 2) ∧
    (∀ b : ℤ × ZMod 2, b ∈ axis ↔ b.2 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → Function.Injective (reduce axis n)) ∧
    addOrderOf (Submodule.Quotient.mk (p := axis) (0,1)) = 2 := by
  refine ⟨pair_mem,?_,fun _ => Iff.rfl,?_,?_⟩
  · intro h
    let a : pair := ⟨2,(pair_mem 2).mpr (Or.inr rfl)⟩
    obtain ⟨x,hx⟩ := (criterion pair 2).mp h a 1 (by change (2:ℤ) • (1:ZMod 4) = 2; decide)
    have hzero : (2:ℤ) • x.val = 0 := x.property
    have H : (2:ℤ) • x.val = 2 := congrArg Subtype.val hx
    exact (by decide : (2:ZMod 4) ≠ 0) (H.symm.trans hzero)
  · intro n _
    rw [criterion]
    intro a b hb
    refine ⟨⟨(b.1,0),rfl⟩,Subtype.ext (Prod.ext (by have h := congrArg Prod.fst hb; exact h) ?_)⟩
    change (n:ℤ) • (0:ZMod 2) = a.val.2
    exact (smul_zero _).trans (show a.val.2 = 0 from a.property).symm
  · apply addOrderOf_eq_prime
    · rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
      change (2:ℕ) • (1:ZMod 2) = 0
      decide
    · rw [Ne,Submodule.Quotient.mk_eq_zero]
      exact one_ne_zero (α := ZMod 2)

end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing1.Quotients
