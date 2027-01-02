import Arche.Lessons.Nilpotent.SevenCharacterisations
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Arche.Lessons.Astra.NilpotentNormaliserCondition1.Powers

open Subgroup Equiv Equiv.Perm
open Arche.Lessons.Nilpotent.SevenCharacterisations

variable {G : Type*} [Group G]

/-- At each step raise the power already in K to the order of the quotient
K/(H ∩ K). The argument even works with the convention that infinite index
is zero. -/
lemma down {H : Subgroup G} (h : H.IsSubnormal) (x : G) : x ^ H.index ∈ H := by
  induction h with
  | top => exact mem_top _
  | step H K le _ hn ih =>
    rw [← relIndex_mul_index le,mul_comm,pow_mul]
    exact (H.subgroupOf K).pow_index_mem (⟨_,ih⟩ : K)

abbrev Three := Perm (Fin 3)
def H : Subgroup Three := zpowers (swap 0 1)
def x : Three := swap 0 2

lemma witness : H.index = 3 ∧ x^3 = x ∧ x ∉ H ∧ x^H.index ∉ H ∧ ¬ H.IsSubnormal ∧
    normalClosure (H : Set Three) = ⊤ := by
  have idx : H.index = 3 := by
    have e := H.card_mul_index
    have c : Nat.card H = 2 := by
      rw [H,Nat.card_zpowers]
      exact IsSwap.orderOf ⟨0,1,by decide,rfl⟩
    rw [c,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at e
    norm_num [Nat.factorial] at e
    omega
  have cube : x^3 = x := by decide
  have miss : x ∉ H := by
    rintro ⟨i,hi⟩
    have comm : Commute (swap 0 1 : Three) x := hi ▸ (Commute.refl _).zpow_right i
    exact (by decide : (swap 0 1 : Three) * x ≠ x * (swap 0 1 : Three)) comm.eq
  refine ⟨idx,cube,miss,by rwa [idx,cube],fun h => miss (by simpa only [idx,cube] using down h x),?_⟩
  apply top_unique
  rw [← closure_isSwap,closure_le]
  rintro _ ⟨a,b,ne,rfl⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (isConj_swap (by decide : (0 : Fin 3) ≠ 1) ne)
  rw [← hg]
  have h : (swap 0 1 : Three) ∈ normalClosure (H : Set Three) :=
    subset_normalClosure (mem_zpowers _)
  exact Subgroup.Normal.conj_mem _ h _

theorem certificate :
    (∀ (G : Type*) [Group G] (J : Subgroup G) [J.FiniteIndex],
      J.IsSubnormal → ∀ g : G, g ^ J.index ∈ J) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] (J : Subgroup G) [J.FiniteIndex],
      ∀ g : G, g ^ J.index ∈ J) ∧
    (H.index = 3 ∧ x^3 = x ∧ x ∉ H ∧ x^H.index ∉ H ∧ ¬ H.IsSubnormal ∧ normalClosure (H : Set Three) = ⊤) ∧
    (∀ (G : Type*) [Group G] (J : Subgroup G) [J.FiniteIndex],
      J.normalCore.index ∣ J.index.factorial ∧ ∀ g : G, g ^ J.normalCore.index ∈ J) :=
  ⟨fun _ _ _ _ h => down h,fun _ _ _ J _ => down (subnormal_of_nilpotent J),witness,
    fun _ _ J _ => ⟨J.index_normalCore_dvd_factorial_index,
      fun g => J.normalCore_le (J.normalCore.pow_index_mem g)⟩⟩

end Arche.Lessons.Astra.NilpotentNormaliserCondition1.Powers
