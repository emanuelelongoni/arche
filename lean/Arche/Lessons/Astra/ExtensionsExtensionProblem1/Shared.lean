import Mathlib

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.Shared
open Subgroup
noncomputable section

variable {N G Q F : Type*} [Group N] [Group G] [Group Q] [Group F]

def stab (K : Subgroup G) : Subgroup (MulAut G) where
  carrier := {u | K.map u.toMonoidHom = K}
  one_mem' := by change K.map (MonoidHom.id G) = K; simp
  mul_mem' {u v} hu hv := by
    change K.map u.toMonoidHom = K at hu
    change K.map v.toMonoidHom = K at hv
    change K.map (u.toMonoidHom.comp v.toMonoidHom) = K
    rw [← map_map,hv,hu]
  inv_mem' {u} hu := (map_symm_eq_iff_map_eq K (e := u)).mpr (show K.map u.toMonoidHom = K from hu)

variable (K : Subgroup G) [K.Normal]

abbrev P := MulAut K × MulAut (G ⧸ K)
abbrev Names (N Q : Type*) [Group N] [Group Q] := (N ≃* K) × (Q ≃* G ⧸ K)

def rho : stab K →* P K where
  toFun u := ((u.val.subgroupMap K).trans (MulEquiv.subgroupCongr u.property),
    QuotientGroup.congr K K u.val u.property)
  map_one' := by
    apply Prod.ext
    · ext; rfl
    · apply MulEquiv.ext
      intro q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K q
      rfl
  map_mul' u v := by
    apply Prod.ext
    · ext; rfl
    · apply MulEquiv.ext
      intro q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K q
      rfl

variable {K}

def labelled (j : Names K N Q) : GroupExtension N G Q where
  inl := K.subtype.comp j.1.toMonoidHom
  rightHom := j.2.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  inl_injective := K.subtype_injective.comp j.1.injective
  rightHom_surjective := j.2.symm.surjective.comp (QuotientGroup.mk'_surjective K)
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr j.1.surjective, Subgroup.map_top,range_subtype,
      MonoidHom.ker_comp_of_injective _ _ j.2.symm.injective,QuotientGroup.ker_mk']

lemma image (j : Names K N Q) : (labelled j).inl.range = K := by
  ext g
  exact ⟨fun ⟨x,hx⟩ => hx ▸ (j.1 x).property,fun h => ⟨j.1.symm ⟨g,h⟩,by
    change (j.1 (j.1.symm ⟨g,h⟩)).val = g
    simp⟩⟩

lemma allNames (E : GroupExtension N G Q) (h : E.inl.range = K) :
    ∃ j : Names K N Q, labelled j = E := by
  let i := (MonoidHom.ofInjective E.inl_injective).trans (MulEquiv.subgroupCongr h)
  let t := (QuotientGroup.quotientMulEquivOfEq (h.symm.trans E.range_inl_eq_ker_rightHom)).trans
    (QuotientGroup.quotientKerEquivOfSurjective E.rightHom E.rightHom_surjective)
  refine ⟨(i,t.symm),?_⟩
  have a : (labelled (K := K) (i,t.symm)).inl = E.inl := by ext; rfl
  have b : (labelled (K := K) (i,t.symm)).rightHom = E.rightHom := by ext; rfl
  exact (show ∀ S T : GroupExtension N G Q, S.inl = T.inl → S.rightHom = T.rightHom → S = T by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h1 h2
    cases h1; cases h2; rfl) _ _ a b

def move (j : Names K N Q) (p : P K) : Names K N Q := (j.1.trans p.1,j.2.trans p.2)

def orbit (j : Names K N Q) : P K ≃ Names K N Q where
  toFun := move j
  invFun k := (j.1.symm.trans k.1,j.2.symm.trans k.2)
  left_inv p := by apply Prod.ext <;> ext <;> simp [move]
  right_inv k := by apply Prod.ext <;> ext <;> simp [move]

lemma carry {E : GroupExtension N G Q} {D : GroupExtension N F Q} (f : E.Equiv D) :
    E.inl.range.map f.toMulEquiv.toMonoidHom = D.inl.range := by
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(f.map_inl x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,f.map_inl x⟩

lemma transport (D : GroupExtension N F Q) (u : F ≃* G) :
    ∃ E : GroupExtension N G Q, ∃ f : D.Equiv E, f.toMulEquiv = u := by
  let E : GroupExtension N G Q :=
    { inl := u.toMonoidHom.comp D.inl
      rightHom := D.rightHom.comp u.symm.toMonoidHom
      inl_injective := u.injective.comp D.inl_injective
      rightHom_surjective := D.rightHom_surjective.comp u.symm.surjective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.range_comp,D.range_inl_eq_ker_rightHom,← MonoidHom.comap_ker,
          map_equiv_eq_comap_symm'] }
  refine ⟨E,⟨u,rfl,funext fun x => ?_⟩,rfl⟩
  change D.rightHom (u.symm (u x)) = _
  rw [u.symm_apply_apply]

def rel (N G Q : Type*) [Group N] [Group G] [Group Q] : Setoid (GroupExtension N G Q) where
  r E D := Nonempty (E.Equiv D)
  iseqv := ⟨fun E => ⟨GroupExtension.Equiv.refl E⟩,fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev Classes (N G Q : Type*) [Group N] [Group G] [Group Q] := Quotient (rel N G Q)

def cls (E : GroupExtension N G Q) : Classes N G Q := Quotient.mk _ E

lemma cls_eq (E D : GroupExtension N G Q) : cls E = cls D ↔ Nonempty (E.Equiv D) :=
  ⟨Quotient.exact,Quotient.sound (s := rel N G Q) (a := E) (b := D)⟩

abbrev Cosets (K : Subgroup G) [K.Normal] := P K ⧸ (rho K).range

end
end Arche.Lessons.Astra.ExtensionsExtensionProblem1.Shared
