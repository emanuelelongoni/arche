import Arche.Lessons.CertFour.LinIwasawa.Line

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Shared

open Equiv Arche.Lessons.CertFour.LinIwasawa
open scoped MatrixGroups

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F := ZMod 5
abbrev L := OnePoint F
abbrev G := Perm (Fin 6)
abbrev M := PGL(2, F)

lemma numbered : Nonempty (L ≃ Fin 6) := by
  have : Finite L := inferInstanceAs (Finite (Option F))
  apply Finite.card_eq.mp
  rw [Line.card_line,Nat.card_fin]
  simp [F,Nat.card_eq_fintype_card]

noncomputable def act (e : L ≃ Fin 6) : M →* G :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom M L)

lemma at_point (e : L ≃ Fin 6) (g : M) (x : L) :
    act e g (e x) = e (g • x) := by
  change e (g • (e.symm (e x))) = _
  rw [e.symm_apply_apply]

lemma faithful (e : L ≃ Fin 6) : Function.Injective (act e) := by
  intro g k eq
  apply Line.smul_left_cancel (T := Line.std F)
  ext i
  apply e.injective
  change e (g • Line.std F i) = e (k • Line.std F i)
  rw [← at_point,← at_point,eq]

noncomputable abbrev H (e : L ≃ Fin 6) := (act e).range
abbrev X (e : L ≃ Fin 6) := G ⧸ H e
noncomputable abbrev theta (e : L ≃ Fin 6) := MulAction.toPermHom G (X e)

lemma transitive (e : L ≃ Fin 6) : MulAction.IsPretransitive (H e) (Fin 6) := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨a,_,ha⟩ := Line.from_infty x
  obtain ⟨b,_,hb⟩ := Line.from_infty y
  refine ⟨⟨act e (b*a⁻¹),_,rfl⟩,?_⟩
  change act e (b*a⁻¹) (e x) = e y
  rw [at_point,← ha,mul_smul,inv_smul_smul,hb]

lemma size (e : L ≃ Fin 6) : Nat.card (H e) = 120 := by
  let t : M ≃* H e := MulEquiv.ofBijective (act e).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (faithful e), MonoidHom.rangeRestrict_surjective _⟩
  rw [← Nat.card_congr t.toEquiv,Line.card_pgl]
  simp [F,Nat.card_eq_fintype_card]

lemma idx (e : L ≃ Fin 6) : (H e).index = 6 := by
  have h := (H e).index_mul_card
  rw [size,Nat.card_perm,Nat.card_fin] at h
  norm_num at h
  omega

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Shared
