import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport

open Arche.Lessons.GroupSeries
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion

variable {G : Type*} {H : Type*} [Group G] [Group H]

private lemma composition (e : G ≃* H) (s : CS G) :
    (Tools.transport s.val e).IsComposition := by
  apply factorsHave_iff.mpr
  intro i hi
  obtain ⟨n,m,⟨f⟩⟩ := transport_factor (isSubnormal_of_factorsHave s.property) e (i := i) hi
  obtain ⟨_,h⟩ := factorsHave_iff.mp s.property i hi
  refine ⟨m,?_⟩
  have : Nontrivial (Factor (tm (Tools.transport s.val e) i)
      (tm (Tools.transport s.val e) (i+1))) := f.symm.toEquiv.nontrivial
  exact IsSimpleGroup.isSimpleGroup_of_surjective f.toMonoidHom f.surjective

private lemma undo (e : G ≃* H) (s : Series G) :
    Tools.transport (Tools.transport s e) e.symm = s := by
  refine series_ext rfl ?_
  intro i _
  rw [tm_transport,tm_transport]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩

/-- Applying an isomorphism to every term and applying its inverse back. -/
noncomputable def transport (e : G ≃* H) : CS G ≃ CS H where
  toFun s := ⟨Tools.transport s.val e,composition e s⟩
  invFun s := ⟨Tools.transport s.val e.symm,composition e.symm s⟩
  left_inv s := Subtype.ext (undo e s.val)
  right_inv s := Subtype.ext (undo e.symm s.val)

theorem term (e : G ≃* H) (s : CS G) (i : ℕ) :
    tm (transport e s).val i = (tm s.val i).map e.toMonoidHom :=
  tm_transport s.val e i

theorem length_eq (e : G ≃* H) (s : CS G) :
    (transport e s).val.length = s.val.length := rfl

theorem len_eq [Finite G] [Finite H] (e : G ≃* H) : len G = len H :=
  (length (chosen G)).symm.trans (length (transport e (chosen G)))

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport
