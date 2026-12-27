import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Peel

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1 Recursion Subgroup
open Arche.Lessons.GroupSeries.Defs
noncomputable section

variable {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]

omit [Finite A] [Finite B] in
lemma prod_inj {M M' : Subgroup A} {N N' : Subgroup B} (e : M.prod N = M'.prod N') :
    M = M' ∧ N = N' := by
  constructor
  · ext x
    simpa only [mem_prod,one_mem,and_true] using SetLike.ext_iff.mp e (x,1)
  · ext y
    simpa only [mem_prod,one_mem,true_and] using SetLike.ext_iff.mp e (1,y)

def branch (cp : Nat.Coprime (Nat.card A) (Nat.card B)) : MN A ⊕ MN B ≃ MN (A × B) := by
  let f : MN A ⊕ MN B → MN (A × B) := Sum.elim
    (fun M => ⟨M.val.prod ⊤,(MaxProduct.classify cp _).mpr (.inl ⟨_,M.property,rfl⟩)⟩)
    (fun N => ⟨(⊤ : Subgroup A).prod N.val,(MaxProduct.classify cp _).mpr (.inr ⟨_,N.property,rfl⟩)⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (m|n) (m'|n') e
    · exact congrArg Sum.inl (Subtype.ext (prod_inj (congrArg Subtype.val e :
        m.val.prod (⊤ : Subgroup B) = m'.val.prod ⊤)).1)
    · exact (m.property.2.1 (prod_inj (congrArg Subtype.val e :
        m.val.prod ⊤ = (⊤ : Subgroup A).prod n'.val)).1).elim
    · exact (n.property.2.1 (prod_inj (congrArg Subtype.val e :
        (⊤ : Subgroup A).prod n.val = m'.val.prod ⊤)).2).elim
    · exact congrArg Sum.inr (Subtype.ext (prod_inj (congrArg Subtype.val e :
        (⊤ : Subgroup A).prod n.val = (⊤ : Subgroup A).prod n'.val)).2)
  · rintro ⟨K,h⟩
    rcases (MaxProduct.classify cp _).mp h with ⟨M,m,rfl⟩ | ⟨N,n,rfl⟩
    · exact ⟨.inl ⟨M,m⟩,rfl⟩
    · exact ⟨.inr ⟨N,n⟩,rfl⟩

def peel (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] [Nontrivial A] [Nontrivial B]
    (cp : Nat.Coprime (Nat.card A) (Nat.card B)) :
    CS (A × B) ≃ ((Σ M : MN A, CS (M.val × B)) ⊕ (Σ N : MN B, CS (A × N.val))) :=
  (Recursion.split (A × B)).trans <|
    (Equiv.sigmaCongrLeft (β := fun K : MN (A × B) => CS K.val) (branch cp)).symm.trans <|
    (Equiv.sumSigmaDistrib _).trans <|
    Equiv.sumCongr
      (Equiv.sigmaCongrRight fun M : MN A => Transport.transport
        ((M.val.prodEquiv (⊤ : Subgroup B)).trans ((MulEquiv.refl _).prodCongr topEquiv)))
      (Equiv.sigmaCongrRight fun N : MN B => Transport.transport
        (((⊤ : Subgroup A).prodEquiv N.val).trans (topEquiv.prodCongr (MulEquiv.refl _))))

end

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Peel
