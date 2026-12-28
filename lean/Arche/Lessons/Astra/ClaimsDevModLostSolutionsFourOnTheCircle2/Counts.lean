import Mathlib
import Arche.Lessons.Next.N9Lost.Clock

namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Counts
noncomputable section
open Arche.Lessons.Next.N9Lost Arche.Lessons.Next.N9Lost.Clock

private lemma cyclic (n : ℕ) (A : Type) [AddCommGroup A] :
    Nat.card (ZMod n →+ A) = Nat.card {x : A // n • x = 0} := by
  obtain ⟨e,_⟩ := Solutions.cyclic n A
  exact Nat.card_congr e.toEquiv

private def pair (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    (A × B →+ C) ≃ (A →+ C) × (B →+ C) where
  toFun f := (f.comp (AddMonoidHom.inl _ _),f.comp (AddMonoidHom.inr _ _))
  invFun p := p.1.coprod p.2
  left_inv f := by
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change f (x,0) + f (0,y) = f (x,y)
    rw [← map_add]
    simp
  right_inv p := by
    apply Prod.ext
    · ext x
      change p.1 x + p.2 0 = p.1 x
      simp
    · ext y
      change p.1 0 + p.2 y = p.2 y
      simp

private lemma circle : Nat.card {x : QZ // 6 • x = 0} = 6 := by
  let a := cls (1 / 6)
  have ha : (zmultiplesHom QZ a) (6 : ℕ) = 0 := by
    unfold a
    rw [zmultiplesHom_apply,← map_zsmul,cls_zero]
    exact ⟨1,by norm_num [zsmul_eq_mul]⟩
  let f : ZMod 6 →+ QZ := ZMod.lift 6 ⟨zmultiplesHom QZ a,ha⟩
  have act (j : ℤ) : f j = cls (j / 6) := by
    unfold f
    rw [ZMod.lift_coe]
    change j • cls (1/6) = _
    rw [← map_zsmul,zsmul_eq_mul]
    congr 1
    ring
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x e
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
    rw [act,cls_zero] at e
    obtain ⟨k,hk⟩ := e
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have eq : (j : ℚ) = 6 * k := by linarith
    exact ⟨k,by exact_mod_cast eq⟩
  let g : ZMod 6 → {x : QZ // 6 • x = 0} := fun z => ⟨f z, by
    rw [← map_nsmul,show 6 • z = 0 by revert z; decide,map_zero]⟩
  have onto : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := Clock.exact.2.2 x
    rw [← map_nsmul,cls_zero] at hx
    obtain ⟨j,hj⟩ := hx
    refine ⟨j,Subtype.ext ((act j).trans (congrArg cls ?_))⟩
    rw [hj,nsmul_eq_mul]
    push_cast
    ring
  let e := Equiv.ofBijective g ⟨fun _ _ h => inj (congrArg Subtype.val h),onto⟩
  exact (Nat.card_congr e.symm).trans (Nat.card_zmod 6)

theorem certificate :
    Nat.card (ZMod 4 →+ ZMod 10) = 2 ∧
    Nat.card (ZMod 6 →+ QZ) = 6 ∧
    Nat.card (ZMod 6 →+ ℚ) = 1 ∧
    Nat.card (ZMod 2 × ZMod 4 →+ ZMod 8) = 8 := by
  refine ⟨?_,(cyclic 6 QZ).trans circle,?_,?_⟩
  · rw [cyclic,Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide
  · rw [cyclic,Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩,⟨⟨0,smul_zero _⟩⟩⟩
    exact (show x.val = 0 by simpa using x.property).trans
      (show y.val = 0 by simpa using y.property).symm
  · rw [Nat.card_congr (pair (ZMod 2) (ZMod 4) (ZMod 8)),Nat.card_prod,
      cyclic,cyclic,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype,Fintype.card_subtype]
    decide

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Counts
