import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Shared
import Arche.Lessons.Permutations.AutOfS6

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Stabilizer

open Shared Equiv Arche.Lessons.Permutations.AutOfS6

lemma moves (e : L ≃ Fin 6) (p : Fin 6) : H e ≠ MulAction.stabilizer G p := by
  intro eq
  let := transitive e
  obtain ⟨q,ne⟩ := exists_ne p
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (H e) p q
  have fix : g.val ∈ MulAction.stabilizer G p := eq ▸ g.property
  exact ne (hg.symm.trans (show g.val p = p from fix))

/-- The index-six action lemma uses the normal core as kernel and the fact
that every nontrivial normal subgroup contains the alternating group. -/
theorem certificate :
    Nonempty (L ≃ Fin 6) ∧ ∀ e : L ≃ Fin 6,
    Function.Injective (act e) ∧ Nat.card (H e) = 120 ∧ (H e).index = 6 ∧
    Nonempty (Perm (Fin 5) ≃* H e) ∧ MulAction.IsPretransitive (H e) (Fin 6) ∧
    (∀ p : Fin 6, H e ≠ MulAction.stabilizer G p) ∧
    Function.Bijective (theta e) ∧ Nonempty (X e ≃ Fin 6) ∧
    ∀ b : X e ≃ Fin 6, ∃ α : MulAut G,
      α.toMonoidHom = b.permCongrHom.toMonoidHom.comp (theta e) ∧
      (H e).map α.toMonoidHom =
        MulAction.stabilizer G (b ((1 : G) : X e)) ∧
      α ∉ MonoidHom.range MulAut.conj := by
  refine ⟨numbered,fun e => ?_⟩
  obtain ⟨bij,num,stab⟩ := indexNCosetActionFromFive (by decide : 5 ≤ 6) (H e) (idx e)
  refine ⟨faithful e,size e,idx e,indexSixSubgroupIsoS5 _ (idx e),transitive e,
    moves e,bij,num,fun b => ?_⟩
  obtain ⟨α,hα,image⟩ := stab b
  refine ⟨α,hα,image,?_⟩
  rintro ⟨σ,rfl⟩
  apply moves e (σ.symm (b ((1 : G) : X e)))
  apply Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective
  rw [conjugationMapsPointStabilizer,image,σ.apply_symm_apply]

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Stabilizer
