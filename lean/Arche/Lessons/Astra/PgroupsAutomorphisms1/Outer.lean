import Arche.Lessons.PGroups.AutomorphismOfOrderP

namespace Arche.Lessons.Astra.PgroupsAutomorphisms1.Outer
open Arche.Lessons.PGroups.AutomorphismOfOrderP

theorem certificate {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G] [Finite G]
    (pg : IsPGroup p G) (size : p ^ 2 ≤ Nat.card G) :
    (MulAut.conj : G →* MulAut G).range = ⊥ ∧
      ∃ α : MulAut G, orderOf α = p ∧ α ∉ (MulAut.conj : G →* MulAut G).range := by
  have trivial : (MulAut.conj : G →* MulAut G).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨g,rfl⟩
    apply Subgroup.mem_bot.mpr
    exact MulEquiv.ext fun x => by
      rw [MulAut.conj_apply, mul_comm g x, mul_inv_cancel_right, MulAut.one_apply]
  obtain ⟨α,hα⟩ := (abelian_and_non_abelian_cases hp pg size).1.1
  refine ⟨trivial,α,hα,fun h => ?_⟩
  rw [trivial,Subgroup.mem_bot] at h
  rw [h,orderOf_one] at hα
  exact hp.one_lt.ne hα

end Arche.Lessons.Astra.PgroupsAutomorphisms1.Outer
