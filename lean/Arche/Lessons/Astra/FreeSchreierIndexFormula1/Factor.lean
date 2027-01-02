import Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index
import Arche.Lessons.Astra.FreeSchreierIndexFormula1.Completion
import Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian

namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Factor

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian
open Arche.Lessons.Astra.FreeSchreierIndexFormula1.Completion

universe u
variable {X : Type u} {N K : Subgroup (FreeGroup X)}

private lemma missing {I J : Type u} (f : I ↪ J) (i : I) (j : J) (hj : j ∉ Set.range f)
    (w : FreeGroup I) : FreeGroup.map f w ≠ of j * of (f i) * (of j)⁻¹ := by
  classical
  intro he
  let l := w.toWord.map fun p => (f p.1,p.2)
  have hl : IsReduced l :=
    (List.isChain_map _).mpr ((isReduced_toWord (x := w)).imp fun _ _ hab h => hab (f.injective h))
  have hr : IsReduced [(j,true),(f i,true),(j,false)] := by
    have hh : f i ≠ j := fun h => hj ⟨i,h⟩
    simp [FreeGroup.IsReduced,hh]
  have hmk : mk l = mk [(j,true),(f i,true),(j,false)] := by
    unfold l
    rw [← FreeGroup.map.mk, mk_toWord, he, ← mk_eq_inv_of]
    rw [of, of, mul_mk, mul_mk]
    rfl
  have hh : (j,true) ∈ l := by rw [eq_of_mk hl hr hmk]; simp
  obtain ⟨p,_,hp⟩ := List.mem_map.mp hh
  exact hj ⟨p.1, congrArg Prod.fst hp⟩

theorem whole [N.Normal] (hne : N ≠ ⊥) (h : Factor N K) : N = K := by
  classical
  obtain ⟨hle,I,J,a,b,f,hf⟩ := h
  let inc := Subgroup.inclusion hle
  have eq : b.repr.toMonoidHom.comp inc = (FreeGroup.map f).comp a.repr.toMonoidHom := by
    suffices he : (b.repr.toMonoidHom.comp inc).comp a.repr.symm.toMonoidHom = FreeGroup.map f by
      exact MonoidHom.ext fun x => by
        have := DFunLike.congr_fun he (a.repr x)
        simpa [MonoidHom.comp_apply] using this
    ext i
    change b.repr (inc (a i)) = FreeGroup.map f (of i)
    rw [FreeGroup.map.of, show inc (a i) = b (f i) from Subtype.ext (hf i)]
    exact b.repr.apply_symm_apply _
  have nx : Nonempty I := by
    by_contra! h
    apply hne
    refine eq_bot_iff.mpr fun x hx => ?_
    have he : a.repr ⟨x,hx⟩ = 1 := by
      rw [← mk_toWord (x := a.repr ⟨x,hx⟩)]
      cases (a.repr ⟨x,hx⟩).toWord with
      | nil => rfl
      | cons p _ => exact isEmptyElim p.1
    exact congrArg Subtype.val (a.repr.injective (he.trans (map_one a.repr).symm))
  obtain ⟨i⟩ := nx
  have hs : Function.Surjective f := by
    intro j
    by_contra hj
    let x := b j * b (f i) * (b j)⁻¹
    have hx : (x : FreeGroup X) ∈ N := by
      have ha : (b (f i) : FreeGroup X) ∈ N := (hf i) ▸ (a i).2
      exact Subgroup.Normal.conj_mem _ ha (b j)
    let y : N := ⟨x,hx⟩
    apply missing f i j hj (a.repr y)
    change ((FreeGroup.map f).comp a.repr.toMonoidHom) y = _
    rw [← eq]
    change b.repr (b j * b (f i) * (b j)⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    simp
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨w, hw⟩ := FreeGroup.map_surjective hs (b.repr ⟨x,hx⟩)
  let y := a.repr.symm w
  have he : inc y = ⟨x,hx⟩ := by
    apply b.repr.injective
    change (b.repr.toMonoidHom.comp inc) y = _
    rw [eq]
    change FreeGroup.map f (a.repr (a.repr.symm w)) = _
    rw [MulEquiv.apply_symm_apply, hw]
  exact (show (y : FreeGroup X) = x from congrArg Subtype.val he) ▸ y.2

private lemma finite_basis (h : N.FG) {I : Type u} (a : FreeGroupBasis I N) : Finite I := by
  classical
  have := (Group.fg_iff_subgroup_fg N).mpr h
  have := finite_homs (G := N) (Equiv.Perm Bool)
  have := Finite.of_injective _ (a.lift (H := Equiv.Perm Bool)).injective
  refine Finite.of_injective (fun i j : I => if i = j then Equiv.swap true false else 1) ?_
  intro i j e
  by_contra hn
  have he := DFunLike.congr_fun (congrFun e j) true
  simp [hn] at he

theorem certificate [N.Normal] (h : N.FG) (hne : N ≠ ⊥) : N.FiniteIndex ∧ Finite X := by
  obtain ⟨K,hf,hi,_⟩ := exact_index h
  have hn : N.FiniteIndex := (whole hne hf).symm ▸ hi
  refine ⟨hn, ?_⟩
  obtain ⟨I,⟨a⟩,_,hr⟩ := Index.byWords N
  have := finite_basis h a
  rcases finite_or_infinite X with hx | hx
  · exact hx
  · exact Finite.of_injective _ (hr hx).some.symm.injective

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Factor
