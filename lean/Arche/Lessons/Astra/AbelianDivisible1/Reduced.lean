import Arche.Lessons.Astra.AbelianDivisible1.Closure
import Arche.Lessons.Astra.AbelianDivisible1.Extension

namespace Arche.Lessons.Astra.AbelianDivisible1.Reduced
open Shared AddSubgroup

def part (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  ⨆ D : {D : AddSubgroup G // Divisible D}, D.val

def reduced (G : Type*) [AddCommGroup G] : Prop :=
  ∀ S : AddSubgroup G, Divisible S → S = ⊥

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma divPart (G : Type*) [AddCommGroup G] : Divisible (part G) :=
  Closure.generated (fun D : {D : AddSubgroup G // Divisible D} => D.val) fun D => D.property

lemma largest (D : AddSubgroup G) (h : Divisible D) : D ≤ part G :=
  le_iSup (fun D : {D : AddSubgroup G // Divisible D} => D.val) ⟨D,h⟩

lemma rangeDiv (f : G →+ H) (h : Divisible G) : Divisible f.range :=
  Closure.image f.rangeRestrict f.rangeRestrict_surjective h

lemma intoReduced (h : Divisible G) (r : reduced H) (f : G →+ H) (x : G) : f x = 0 := by
  have hx : f x ∈ f.range := ⟨x,rfl⟩
  rw [r _ (rangeDiv f h),mem_bot] at hx
  exact hx

lemma reducedCompl (R : AddSubgroup G) (h : IsCompl (part G) R) : reduced R := by
  intro S ds
  apply eq_bot_iff.mpr
  intro x hx
  let f := R.subtype.comp S.subtype
  have he : x.val ∈ part G := largest f.range (rangeDiv f ds) ⟨⟨x,hx⟩,rfl⟩
  exact mem_bot.mpr (Subtype.ext (AddSubgroup.disjoint_def.mp h.disjoint he x.property))

lemma reducedQuot (D R : AddSubgroup G) (c : IsCompl D R) (hr : reduced R) :
    reduced (G ⧸ D) := by
  obtain ⟨e⟩ := Extension.identify D R c
  intro S ds
  apply eq_bot_iff.mpr
  intro x hx
  apply mem_bot.mpr
  apply e.symm.injective
  rw [map_zero]
  exact intoReduced ds hr (e.symm.toAddMonoidHom.comp S.subtype) ⟨x,hx⟩

theorem decomposition (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    Divisible (part G) ∧ (∀ D : AddSubgroup G, Divisible D → D ≤ part G) ∧
    (∃ R, IsCompl (part G) R) ∧
    (∀ R : AddSubgroup G, IsCompl (part G) R →
      reduced R ∧ Nonempty (R ≃+ (G ⧸ part G))) ∧
    reduced (G ⧸ part G) ∧
    (∀ D R : AddSubgroup G, IsCompl D R → Divisible D → reduced R → D = part G) ∧
    ∀ f : G →+ H, (part G).map f ≤ part H := by
  obtain ⟨⟨R,c⟩,_,iso⟩ := Extension.summand (part G) (divPart G)
  refine ⟨divPart G,largest,⟨R,c⟩,fun S h => ⟨reducedCompl S h,iso S h⟩,
    reducedQuot _ _ c (reducedCompl R c),?_,?_⟩
  · intro D S h d r
    refine le_antisymm (largest D d) ?_
    intro x hx
    exact (QuotientAddGroup.eq_zero_iff x).mp (intoReduced (divPart G) (reducedQuot D S h r)
      ((QuotientAddGroup.mk' D).comp (part G).subtype) ⟨x,hx⟩)
  · intro f x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact largest _ (rangeDiv (f.comp (part G).subtype) (divPart G)) ⟨⟨y,hy⟩,rfl⟩

end Arche.Lessons.Astra.AbelianDivisible1.Reduced
