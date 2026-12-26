import Arche.Lessons.Astra.ExtensionsExtensionProblem1.Total

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.Count
open Shared Subgroup
noncomputable section

variable {N G Q : Type*} [Group N] [Group G] [Group Q] {K : Subgroup G} [K.Normal]

lemma acts (u : stab K) (j k : Names K N Q) :
    (∃ f : (labelled j).Equiv (labelled k), f.toMulEquiv = u.val) ↔
      move j (rho K u) = k := by
  constructor
  · rintro ⟨f,h⟩
    apply Prod.ext
    · apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change u.val ((labelled j).inl x) = (labelled k).inl x
      rw [← h]
      exact f.map_inl x
    · apply MulEquiv.ext
      intro q
      obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective K (j.2 q)
      change (rho K u).2 (j.2 q) = k.2 q
      rw [← hg, ← k.2.symm_apply_eq]
      change k.2.symm (QuotientGroup.mk' K (u.val g)) = q
      rw [← h]
      exact (f.rightHom_map g).trans (show j.2.symm (QuotientGroup.mk' K g) = q by simp [hg])
  · rintro rfl
    refine ⟨⟨u.val,rfl,funext fun g => ?_⟩,rfl⟩
    change j.2.symm ((rho K u).2.symm ((rho K u).2 (QuotientGroup.mk' K g))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl

lemma self (E : GroupExtension N G Q) (h : E.inl.range = K) (u : stab K) :
    (∃ f : E.Equiv E, f.toMulEquiv = u.val) ↔ u ∈ (rho K).ker := by
  obtain ⟨j,rfl⟩ := allNames E h
  rw [acts,MonoidHom.mem_ker]
  exact ⟨fun eq => (orbit j).injective (show move j (rho K u) = move j 1 from eq),
    fun eq => by rw [eq]; rfl⟩

lemma same (j : Names K N Q) (p r : P K) :
    cls (labelled (move j p)) = cls (labelled (move j r)) ↔
      (QuotientGroup.mk r⁻¹ : Cosets K) = QuotientGroup.mk p⁻¹ := by
  rw [cls_eq,QuotientGroup.eq,inv_inv]
  constructor
  · rintro ⟨f⟩
    have t := carry f
    rw [image,image] at t
    let u : stab K := ⟨f.toMulEquiv,t⟩
    have m := (acts u (move j p) (move j r)).mp ⟨f,rfl⟩
    have e : rho K u * p = r := (orbit j).injective m
    exact ⟨u,eq_mul_inv_iff_mul_eq.mpr e⟩
  · rintro ⟨u,hu⟩
    obtain ⟨f,_⟩ := (acts u (move j p) (move j r)).mpr (by
      change move j (rho K u * p) = move j r
      rw [eq_mul_inv_iff_mul_eq.mp hu])
    exact ⟨f⟩

abbrev Fibre (N Q : Type*) [Group N] [Group Q] (K : Subgroup G) :=
  {c : Classes N G Q // ∃ E : GroupExtension N G Q, E.inl.range = K ∧ cls E = c}

lemma localCount (j : Names K N Q) : Nonempty (Cosets K ≃ Fibre N Q K) := by
  let f : Cosets K → Fibre N Q K := fun c =>
    ⟨cls (labelled (move j c.out⁻¹)),_,image _,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro c d h
    have e := (same j c.out⁻¹ d.out⁻¹).mp (congrArg Subtype.val h)
    simpa only [inv_inv,QuotientGroup.out_eq'] using e.symm
  · rintro ⟨_,E,h,rfl⟩
    obtain ⟨k,rfl⟩ := allNames E h
    obtain ⟨p,hp⟩ := (orbit j).surjective k
    change move j p = k at hp
    subst k
    refine ⟨QuotientGroup.mk p⁻¹,Subtype.ext ((same j _ _).mpr ?_)⟩
    rw [inv_inv,QuotientGroup.out_eq']

def rename {A B : Type*} [Group A] [Group B] (i : A ≃* B) : MulAut A ≃ MulAut B where
  toFun p := (i.symm.trans p).trans i
  invFun r := (i.trans r).trans i.symm
  left_inv p := by ext; simp
  right_inv r := by ext; simp

lemma finiteCount [Finite G] (j : Names K N Q) :
    Nat.card (Fibre N Q K) = Nat.card (MulAut N) * Nat.card (MulAut Q) /
      Nat.card (rho K).range := by
  obtain ⟨e⟩ := localCount j
  rw [← Nat.card_congr e, ← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    ← Nat.card_prod, Nat.card_congr (Equiv.prodCongr (rename j.1) (rename j.2))]

theorem combined {ι : Type*} (R : ι → Subgroup G) [∀ i, (R i).Normal]
    (j : ∀ i, Names (R i) N Q)
    (cover : ∀ E : GroupExtension N G Q, ∃ i, ∃ u : MulAut G, E.inl.range.map u.toMonoidHom = R i)
    (apart : ∀ i k, ∀ u : MulAut G, (R i).map u.toMonoidHom = R k → i = k) :
    Nonempty ((Σ i, Cosets (R i)) ≃ Classes N G Q) :=
  Total.total R j cover apart (fun i => localCount (j i))

theorem certificate :
    (type_of% (@localCount)) ∧ (type_of% (@finiteCount)) ∧ (type_of% (@self)) ∧
    (type_of% (@Total.realise)) ∧ (type_of% (@carry)) ∧ (type_of% (@combined)) :=
  ⟨@localCount,@finiteCount,@self,@Total.realise,@carry,@combined⟩

end
end Arche.Lessons.Astra.ExtensionsExtensionProblem1.Count
