import Arche.Lessons.CertFour.PermSmall.A5Simple


namespace Arche.Lessons.Astra.ZooA5AndS51.Normal

open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall
open Shared
universe u

def Result : Prop :=
  (∀ N : Subgroup (A 5), N.Normal ↔ N = ⊥ ∨ N = ⊤) ∧ commutator (A 5) = ⊤ ∧
  ∀ (H : Type u) [Group H] (f : A 5 →* H), Function.Injective f ∨ ∀ a, f a = 1

lemma consequences (h : A5Simple.Claim) : Result.{u} := by
  refine ⟨h.1, ?_, ?_⟩
  · refine ((h.1 _).mp (inferInstance : (commutator (A 5)).Normal)).resolve_left fun e => ?_
    let a : A 5 := ⟨c[0,1,2], by rw [mem_alternatingGroup]; decide⟩
    let b : A 5 := ⟨c[2,3,4], by rw [mem_alternatingGroup]; decide⟩
    have hc : a ∈ Subgroup.center (A 5) := by
      rw [(commutator_eq_bot_iff_center_eq_top _).mp e]; trivial
    exact (by decide +kernel : b * a ≠ a * b) (Subgroup.mem_center_iff.mp hc b)
  · intro H _ f
    rcases (h.1 f.ker).mp inferInstance with he | he
    · exact Or.inl ((MonoidHom.ker_eq_bot_iff f).mp he)
    · exact Or.inr fun a => f.mem_ker.mp (by rw [he]; trivial)

-- normal_sum, all sixteen subset sums and the divisibility test
theorem sizes : Result.{u} := consequences A5Simple.byClassSizes

-- The imported double-transposition case uses the inverse of the displayed
-- product, also in N. The five-cycle case uses the same commutator.
theorem three : Result.{u} := consequences A5Simple.byThreeCycle

end Arche.Lessons.Astra.ZooA5AndS51.Normal
