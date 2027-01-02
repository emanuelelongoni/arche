import Arche.Lessons.Astra.FreeTietze1.Trefoil

namespace Arche.Lessons.Astra.FreeTietze1.TrefoilModels
open Trefoil Multiplicative Equiv
abbrev Z := Multiplicative ℤ
abbrev S := Perm (Fin 3)
def ξ : S := swap 0 1
def η : S := swap 1 2
def cycle : S := c[0,1,2]

lemma onto (f : B →* S) (hx : f x = ξ) (hy : f y = η) : Function.Surjective f := by
  have dvd (g : B) : orderOf (f g) ∣ Nat.card f.range := by
    exact (orderOf_injective f.range.subtype Subtype.coe_injective (f.rangeRestrict g)) ▸
      orderOf_dvd_natCard (f.rangeRestrict g)
  have h2 := dvd x
  have h3 := dvd (x*y)
  have two : orderOf ξ = 2 := orderOf_eq_prime (by decide) (by decide)
  have three : orderOf (ξ*η) = 3 := orderOf_eq_prime (by decide) (by decide)
  rw [hx,two] at h2
  rw [map_mul,hx,hy,three] at h3
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  have card : Nat.card S = 6 := by simp [S,Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  exact le_antisymm (Nat.card_le_card_of_injective _ f.range.subtype_injective) (card.symm ▸
    Nat.le_of_dvd Nat.card_pos ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3) :
    Nat.card S ≤ Nat.card f.range)

-- Adding xy⁻¹, then deleting both original relations, preserves the normal closure.
def X := FreeGroup.of false
def Y := FreeGroup.of true
def extra := X * Y * (Y * X)⁻¹
def old : Set (FreeGroup Bool) := {braid X Y,extra}
def single : Set (FreeGroup Bool) := {X * Y⁻¹}

lemma simplifyRelators : Subgroup.normalClosure old = Subgroup.normalClosure single := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    let f := PresentedGroup.mk single
    have eq : f X = f Y := PresentedGroup.mk_eq_mk_of_mul_inv_mem (Set.mem_singleton _)
    intro u hu
    apply PresentedGroup.mk_eq_one_iff.mp
    change f u = 1
    rcases hu with rfl | h
    · simp [braid,eq]
    · obtain rfl : u = extra := h
      simp [extra,eq]
  · apply Subgroup.normalClosure_le_normal
    let f := PresentedGroup.mk old
    have br : f (braid X Y) = 1 := PresentedGroup.one_of_mem (Set.mem_insert _ _)
    have cm : f extra = 1 := PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ rfl)
    simp only [braid,map_mul,map_inv,mul_inv_eq_one] at br
    simp only [extra,map_mul,map_inv,mul_inv_eq_one] at cm
    rw [cm] at br
    rw [single, Set.singleton_subset_iff]
    apply PresentedGroup.mk_eq_one_iff.mp
    change f (X*Y⁻¹) = 1
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact mul_left_cancel br

lemma identify : Group.Abelianization.of x = Group.Abelianization.of y := by
  let h := Group.Abelianization.of.comp (PresentedGroup.mk ({braid X Y} : Set (FreeGroup Bool)))
  have inc : Subgroup.normalClosure old ≤ h.ker := by
    apply Subgroup.normalClosure_le_normal
    intro u hu
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    rcases hu with rfl | he
    · change Group.Abelianization.of ((PresentedGroup.mk _) (braid X Y)) = 1
      rw [PresentedGroup.one_of_mem (Set.mem_singleton _),map_one]
    · obtain rfl : u = extra := he
      rw [extra,map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one,mul_comm]
  rw [simplifyRelators] at inc
  have eq : h (X * Y⁻¹) = 1 := inc (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [map_mul,map_inv,mul_inv_eq_one] at eq
  exact eq

-- Eliminate x and use the free homomorphism on the remaining generator y.
lemma eliminate (p : B →* Z) (px : p x = ofAdd 1) (py : p y = ofAdd 1) :
    ∃ i : Group.Abelianization B ≃* Z, ∀ g, i (Group.Abelianization.of g) = p g := by
  let f := Group.Abelianization.lift p
  let g := zpowersHom _ (Group.Abelianization.of y)
  have left : g.comp p = Group.Abelianization.of := by
    apply PresentedGroup.ext
    rintro (_|_)
    · change g (p x) = Group.Abelianization.of x
      simp [px,identify,g]
    · change g (p y) = Group.Abelianization.of y
      simp [py,g]
  have li : Function.LeftInverse g f := by
    intro u
    obtain ⟨z,rfl⟩ := Group.Abelianization.surjective_of B u
    exact DFunLike.congr_fun left z
  have ri : f.comp g = MonoidHom.id _ := by
    apply (zpowersHom Z).symm.injective
    simp [f,g,py]
  exact ⟨{ toFun := f, invFun := g, left_inv := li,
           right_inv := DFunLike.congr_fun ri, map_mul' := map_mul f },
    Group.Abelianization.lift_apply_of p⟩

theorem certificate :
    ∃ (e : B ≃* T) (p : B →* Z) (q : B →* S),
      Pair e ∧ Function.Surjective p ∧ p x = ofAdd 1 ∧ p y = ofAdd 1 ∧
      p (e.symm a) = ofAdd 3 ∧ p (e.symm b) = ofAdd 2 ∧ Infinite B ∧
      Function.Surjective q ∧ q x = ξ ∧ q y = η ∧
      q (e.symm a) = swap 0 2 ∧ q (e.symm b) = cycle ∧ x*y ≠ y*x ∧
      ∃ i : Group.Abelianization B ≃* Z, ∀ g, i (Group.Abelianization.of g) = p g := by
  obtain ⟨e,he⟩ := isomorphism
  obtain ⟨p,px,py⟩ := fromB (ofAdd (1 : ℤ)) (ofAdd 1) rfl
  obtain ⟨q,qx,qy⟩ := fromB ξ η (by decide)
  have sur : Function.Surjective p := by
    intro z
    refine ⟨y ^ z.toAdd, ?_⟩
    rw [map_zpow,py]
    exact MonoidHom.apply_mint Z (MonoidHom.id Z) z |>.symm
  refine ⟨e,p,q,he,sur,px,py,?_,?_,Infinite.of_surjective _ sur,
    onto q qx qy,qx,qy,?_,?_,?_,eliminate p px py⟩
  · rw [he.2.2.1,map_mul,map_mul,px,py]
    rfl
  · rw [he.2.2.2,map_mul,px,py]
    rfl
  · rw [he.2.2.1,map_mul,map_mul,qx,qy]
    decide
  · rw [he.2.2.2,map_mul,qx,qy]
    decide
  · intro h
    have bad := congrArg q h
    rw [map_mul,map_mul,qx,qy] at bad
    exact (by decide : ξ*η ≠ η*ξ) bad

end Arche.Lessons.Astra.FreeTietze1.TrefoilModels
