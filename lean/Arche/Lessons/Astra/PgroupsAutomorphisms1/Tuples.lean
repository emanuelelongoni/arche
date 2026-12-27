import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Mathlib
namespace Arche.Lessons.Astra.PgroupsAutomorphisms1.Tuples
open Equiv Subgroup Arche.Lessons.PGroups.AutOnFrattiniQuotient
open scoped MatrixGroups
variable {G : Type*} [Group G] {d p n : ℕ}
def Generating (G : Type*) [Group G] (d : ℕ) :=
  {x : Fin d → G // closure (Set.range x) = ⊤}

instance [Finite G] : Finite (Generating G d) := by unfold Generating; infer_instance

instance : MulAction (MulAut G) (Generating G d) where
  smul α x := ⟨fun i => α (x.1 i), by
    have h := congrArg (Subgroup.map α.toMonoidHom) x.2
    rw [MonoidHom.map_closure, ← Set.range_comp, map_top_of_surjective _ α.surjective] at h
    exact h⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem free (x : Generating G d) : MulAction.stabilizer (MulAut G) x = ⊥ := by
  refine (eq_bot_iff_forall _).2 fun α h => MulEquiv.toMonoidHom_injective ?_
  refine MonoidHom.eq_of_eqOn_dense x.2 ?_
  rintro _ ⟨i,rfl⟩
  exact congrArg (fun t : Generating G d => t.1 i) (show α • x = x from h)

variable [Finite G]
theorem bases [Fact p.Prime] (c : G ≃* Multiplicative (Fin d → ZMod p)) :
    Nat.card (Generating G d) = Nat.card (GL (Fin d) (ZMod p)) := by
  let x : Generating G d := ⟨_,closure_unit_vectors c⟩
  obtain ⟨e,_⟩ := linear c
  let f : MulAut G → Generating G d := fun α => α • x
  have bi : Function.Bijective f := by
    constructor
    · intro a b h
      apply MulEquiv.toMonoidHom_injective
      refine MonoidHom.eq_of_eqOn_dense x.2 ?_
      rintro _ ⟨i,rfl⟩
      exact congrArg (fun y : Generating G d => y.1 i) h
    intro y
    let v := fun i => (c (y.1 i)).toAdd
    let L := (Pi.basisFun (ZMod p) (Fin d)).constr (ZMod p) v
    let T := c.symm.toMonoidHom.comp
      ((AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp c.toMonoidHom)
    have onX (i : Fin d) : T (x.1 i) = y.1 i := by
      change c.symm (.ofAdd (L (c (c.symm (.ofAdd (Pi.single i 1)))).toAdd)) = _
      rw [c.apply_symm_apply]
      change c.symm (.ofAdd (L (Pi.single i 1))) = _
      rw [← Pi.basisFun_apply,show L ((Pi.basisFun (ZMod p) (Fin d)) i) = v i from
        Module.Basis.constr_basis _ _ _ i]
      exact c.symm_apply_apply _
    have sur : Function.Surjective T := by
      apply MonoidHom.range_eq_top.mp
      rw [← top_le_iff,← y.2,closure_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨_,onX i⟩
    exact ⟨MulEquiv.ofBijective T ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,
      Subtype.ext (funext onX)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bi)).symm.trans (Nat.card_congr e.toEquiv)


end Arche.Lessons.Astra.PgroupsAutomorphisms1.Tuples
