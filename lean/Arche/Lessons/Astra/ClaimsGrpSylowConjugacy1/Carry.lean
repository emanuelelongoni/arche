import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Carry
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem oneCyclic (S : Sylow p G) (h : IsCyclic S) (T : Sylow p G) : IsCyclic T :=
  isCyclic_of_surjective (S.equiv T) (S.equiv T).surjective

theorem inside (S T : Sylow p G) (H : Subgroup G) (a : S.toSubgroup ≤ H)
    (b : T.toSubgroup ≤ H) :
    ∃ g ∈ H, S.toSubgroup.map (MulAut.conj g).toMonoidHom = T.toSubgroup := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H (S.subtype a) (T.subtype b)
  rw [Sylow.smul_subtype] at hg
  exact ⟨g,g.property,congrArg Sylow.toSubgroup (Sylow.subtype_injective hg)⟩

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Carry
