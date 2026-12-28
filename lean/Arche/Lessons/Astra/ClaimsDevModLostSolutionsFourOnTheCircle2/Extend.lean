import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Extend
noncomputable section

open AddSubgroup
abbrev A := zmultiples (3 : ℤ)
def three : A := ⟨3, mem_zmultiples _⟩

variable {N : Type*} [AddCommGroup N]

def extendsTo (y : N) : Prop :=
  ∃ w : A →+ N, w three = y ∧ ∃ f : ℤ →+ N, f.comp A.subtype = w

lemma restriction (w : A →+ N) :
    (∃ f : ℤ →+ N, f.comp A.subtype = w) ↔ ∃ c : N, (3:ℤ) • c = w three := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f 1,by rw [← map_zsmul,zsmul_eq_mul,mul_one]; rfl⟩
  · rintro ⟨c,h⟩
    refine ⟨zmultiplesHom N c,?_⟩
    ext x
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp x.property
    have e : x = k • three := Subtype.ext hk.symm
    rw [e,map_zsmul,map_zsmul,← h]
    rfl

theorem certificate :
    (∀ (N : Type*) [AddCommGroup N] (w : A →+ N),
      (∃ f : ℤ →+ N, f.comp A.subtype = w) ↔ ∃ c : N, (3:ℤ) • c = w three) ∧
    (∃ w : A →+ ℤ, w three = 1) ∧ ¬ extendsTo (1 : ℤ) ∧ extendsTo (1 : ℚ) ∧ extendsTo (1 : ZMod 5) ∧ extendsTo (6 : ℤ) := by
  have yes {G : Type} [AddCommGroup G] (y c : G) (h : (3:ℤ) • c = y) : extendsTo y :=
    ⟨(zmultiplesHom G c).comp A.subtype,h,zmultiplesHom G c,rfl⟩
  refine ⟨fun _ _ => restriction,?_,?_,yes 1 (1/3 : ℚ) (by norm_num),
    yes 1 (2 : ZMod 5) (by decide),yes 6 (2 : ℤ) (by decide)⟩
  · let e : A ≃+ ℤ := zmultiplesEquivInt (by decide : (3:ℤ) ≠ 0)
    refine ⟨e.toAddMonoidHom,?_⟩
    change e three = 1
    apply e.eq_symm_apply.mp
    apply Subtype.ext
    rw [show e = zmultiplesEquivInt (by decide : (3:ℤ) ≠ 0) from rfl,coe_zmultiplesEquivInt_symm_apply,one_smul]
    rfl
  rintro ⟨w,hw,h⟩
  obtain ⟨c,hc⟩ := (restriction w).mp h
  rw [hw,zsmul_eq_mul] at hc
  change 3 * c = (1:ℤ) at hc
  omega

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Extend
