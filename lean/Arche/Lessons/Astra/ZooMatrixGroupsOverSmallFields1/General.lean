import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLClasses
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.GLNormal
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lifts
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Totals


namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.General

open Lines Matrix.SpecialLinearGroup
lemma preimage : (Subgroup.zpowers Lifts.s).comap π = Subgroup.zpowers (-(toGL Special.u)) ∧ Nat.card ((Subgroup.zpowers Lifts.s).comap π) = 6 := by
  have m : (Subgroup.zpowers (-(toGL Special.u))).map π = Subgroup.zpowers Lifts.s := by
    rw [MonoidHom.map_zpowers,Lifts.neg,GLClasses.pi_u]
    rfl
  have h : (-1:L) ∈ Subgroup.zpowers (-(toGL Special.u)) := by
    rw [show (-1:L) = (-(toGL Special.u))^3 by decide +kernel]
    exact pow_mem (Subgroup.mem_zpowers _) _
  have e := Subgroup.comap_map_eq_self (Totals.contains _ h)
  rw [m] at e
  refine ⟨e,?_⟩
  rw [e,Totals.double_order _ h,m,Nat.card_zpowers,← Equiv.Perm.lcm_cycleType]
  decide +kernel

theorem certificate : GLClasses.Data ∧ GLNormal.Claim ∧ Totals.Claim := by
  refine ⟨GLClasses.data, GLNormal.certificate, Totals.totals ?_⟩
  exact Lifts.fibers GLNormal.avoids (toGL Special.u) GLClasses.d (by decide +kernel) (by decide +kernel) (by decide +kernel) GLClasses.pi_u GLClasses.pi_d

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.General
