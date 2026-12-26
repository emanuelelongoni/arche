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

open DihedralGroup

theorem element :
    (∀ (S : Sylow p G) (x : G) (k : ℕ), orderOf x = p^k → ∃ g : G, g*x*g⁻¹ ∈ S) ∧
    ∃ S : Sylow 2 (DihedralGroup 5), S.toSubgroup = zpowers (sr 0) ∧
      orderOf (sr (1 : ZMod 5)) = 2 ∧ sr 1 ∉ S := by
  constructor
  · intro S x k hx
    have h : IsPGroup p (zpowers x) := IsPGroup.of_card (n := k) (by rwa [Nat.card_zpowers])
    obtain ⟨T,ht⟩ := h.exists_le_sylow
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G T S
    rw [← hg]
    exact ⟨g,show g*x*g⁻¹ ∈ T.toSubgroup.map (MulAut.conj g).toMonoidHom from
      ⟨x,ht (mem_zpowers x),rfl⟩⟩
  · let y := sr (0 : ZMod 5)
    have hc : Nat.card (zpowers y) = 2 ^ (Nat.card (DihedralGroup 5)).factorization 2 := by
      rw [Nat.card_zpowers,orderOf_sr,Nat.card_eq_fintype_card,DihedralGroup.card]
      norm_num [Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 5 ≠ 0),
        Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 5)]
    refine ⟨Sylow.ofCard (zpowers y) hc,rfl,orderOf_sr _,?_⟩
    change sr 1 ∉ zpowers y
    intro hm
    have le : zpowers y ≤ centralizer ({y} : Set (DihedralGroup 5)) :=
      zpowers_le.mpr (mem_centralizer_iff.mpr (by simp))
    have e := mem_centralizer_iff.mp (le hm) y (Set.mem_singleton _)
    exact (by decide : y * sr 1 ≠ sr 1 * y) e

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Carry
