import Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct
import Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower

namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Cyclic

open Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.FreeQuotient
open Arche.Lessons.Astra.ExtensionsFactorSets1.Factor
open Arche.Lessons.Astra.ExtensionsSplitExtensions1.Retractions (Direct)
open scoped Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct
open Multiplicative

noncomputable section
universe u v w
variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] {t : Q}

abbrev multiples (n : ℕ) (A : Type*) [AddCommGroup A] := (nsmulAddMonoidHom (α := A) n).range

section Finite
variable [Finite Q]

private theorem norm_formula (t : Q) (b : A) : norm t b = Nat.card Q • b := by
  rw [show norm t b = ∑ _i ∈ Finset.range (Nat.card Q), b from partialNorm_apply t _ b,
    Finset.sum_const,Finset.card_range]

def forget (t : Q) : fixed A t ≃+ A where
  toFun := Subtype.val
  invFun a := ⟨a,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem norm_map (t : Q) :
    (normRange A t).map (forget t).toAddMonoidHom = multiples (Nat.card Q) A := by
  ext a
  constructor
  · rintro ⟨x, ⟨b,hb⟩, rfl⟩
    exact ⟨b, (norm_formula t b).symm.trans hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨Nat.card Q • b,rfl⟩,⟨b,norm_formula t b⟩,rfl⟩

private theorem iso (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    ∃ e : H2 Q A ≃+ A ⧸ multiples (Nat.card Q) A,
      ∀ {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
        (g : G) (a : A), S.rightHom g = t → g ^ Nat.card Q = inc S a →
          e (cls S) = QuotientAddGroup.mk a := by
  obtain ⟨e,_,he,_⟩ := (h2_of_cyclic.{u,v,w,0,0} (A := A) ht).1.iso
  refine ⟨e.trans (QuotientAddGroup.congr _ _ (forget t) (norm_map t)), ?_⟩
  intro G _ S _ g a hg ha
  rw [AddEquiv.trans_apply,he S g ⟨a,rfl⟩ hg ha]
  rfl

#check h2_of_cyclic
#check norm
#check zpowersHom
#check QuotientGroup.quotientKerEquivOfSurjective
#check Multiplicative.toAdd_zpow
#check Multiplicative.ofAdd_zsmul
#check orderOf_dvd_iff_zpow_eq_one
#check IsMulCommutative.of_surjective
#check basis_of_infinite_cyclic
#check free_quotient_splits
end Finite
end
end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Cyclic
