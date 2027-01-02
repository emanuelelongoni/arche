import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct

open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.GroupProofs.Order.SubgroupLatticeAndProducts

variable {A B : Type*} [Group A] [Group B]

private theorem maxQuot (M : Subgroup A) [M.Normal] :
    MaximalNormal M ↔ IsSimpleGroup (A ⧸ M) := by
  rw [isSimpleGroup_iff]
  exact Arche.Lessons.Homomorphisms.SimpleGroups.maximalNormalIffSimpleQuotient M

private theorem trivialRight (h : Subsingleton B) :
    IsSimpleGroup (A × B) ↔ IsSimpleGroup A :=
  (MulEquiv.ofBijective (MonoidHom.fst A B) ⟨fun _ _ e => Prod.ext e (h.elim _ _),
    fun a => ⟨(a,1),rfl⟩⟩).isSimpleGroup_congr

theorem simpleProduct : IsSimpleGroup (A × B) ↔
    (IsSimpleGroup A ∧ Subsingleton B) ∨ (Subsingleton A ∧ IsSimpleGroup B) := by
  have left (h : Subsingleton A) : IsSimpleGroup (A × B) ↔ IsSimpleGroup B :=
    (MulEquiv.prodComm : (A × B) ≃* (B × A)).isSimpleGroup_congr.trans (trivialRight h)
  constructor
  · intro s
    rcases Subgroup.Normal.eq_bot_or_eq_top ((⊤ : Subgroup A).prod (⊥ : Subgroup B)) with h|h
    · have t : Subsingleton A := by
        have one (x : A) : x = 1 := by
          have m : (x,(1:B)) ∈ (⊤ : Subgroup A).prod (⊥ : Subgroup B) :=
            ⟨Subgroup.mem_top _,Subgroup.one_mem _⟩
          rw [h,Subgroup.mem_bot] at m
          exact congrArg Prod.fst m
        exact ⟨fun a b => (one a).trans (one b).symm⟩
      exact Or.inr ⟨t,(left t).mp s⟩
    · have t : Subsingleton B := by
        have one (y : B) : y = 1 := by
          have m : ((1:A),y) ∈ (⊤ : Subgroup A).prod (⊥ : Subgroup B) := h.symm ▸ Subgroup.mem_top _
          exact Subgroup.mem_bot.mp m.2
        exact ⟨fun a b => (one a).trans (one b).symm⟩
      exact Or.inl ⟨(trivialRight t).mp s,t⟩
  · rintro (⟨s,t⟩|⟨t,s⟩)
    · exact (trivialRight t).mpr s
    · exact (left t).mpr s

lemma maximal (M : Subgroup A) (N : Subgroup B) [M.Normal] [N.Normal] :
    MaximalNormal (M.prod N) ↔ (MaximalNormal M ∧ N = ⊤) ∨ (M = ⊤ ∧ MaximalNormal N) := by
  rw [maxQuot, (quotientProductByFirstIso M N).isSimpleGroup_congr, simpleProduct,
    QuotientGroup.subsingleton_iff, QuotientGroup.subsingleton_iff,maxQuot,maxQuot]

theorem classify [Finite A] [Finite B] (cp : Nat.Coprime (Nat.card A) (Nat.card B))
    (K : Subgroup (A × B)) : MaximalNormal K ↔
    (∃ M : Subgroup A, MaximalNormal M ∧ K = M.prod ⊤) ∨
    (∃ N : Subgroup B, MaximalNormal N ∧ K = (⊤ : Subgroup A).prod N) := by
  constructor
  · intro h
    obtain ⟨M,N,rfl⟩ : ∃ M : Subgroup A, ∃ N : Subgroup B, K = M.prod N :=
      ⟨_,_,(a_power_isolates_each_coordinate cp).1 K⟩
    have : M.Normal := ⟨fun x hx a =>
      (h.1.conj_mem (x,1) ⟨hx,N.one_mem⟩ (a,1)).1⟩
    have : N.Normal := ⟨fun x hx b =>
      (h.1.conj_mem (1,x) ⟨M.one_mem,hx⟩ (1,b)).2⟩
    rcases (maximal M N).mp h with ⟨hm,rfl⟩ | ⟨rfl,hn⟩
    · exact Or.inl ⟨_,hm,rfl⟩
    · exact Or.inr ⟨_,hn,rfl⟩
  · rintro (⟨M,hm,rfl⟩|⟨N,hn,rfl⟩)
    · have := hm.1
      exact (maximal _ _).mpr (Or.inl ⟨hm,rfl⟩)
    · have := hn.1
      exact (maximal _ _).mpr (Or.inr ⟨rfl,hn⟩)

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct
