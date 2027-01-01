import Arche.Lessons.First.W4Topology.GluedCircle
import Arche.Lessons.Astra.ClaimsDevTopBuiltQuotientMapTheSuperfluousPoint1.Affine
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopBuiltQuotientMapTheSuperfluousPoint1.Quotients
open Set
open Arche.Lessons.First.W4Topology.GluedCircle (I glued quotient_of_compact)

noncomputable abbrev Half := Icc (0:ℝ) (1/2)

def mirror : Setoid I := Relation.EqvGen.setoid fun x y => (x:ℝ) = 1 - (y:ℝ)
def band (x : I) := (x:ℝ) ∈ Icc (1/4:ℝ) (3/4)
def collapse : Setoid I := Relation.EqvGen.setoid fun x y => band x ∧ band y

lemma identify (R : I → I → Prop) (f : I → Half) (hf : Continuous f)
    (hs : Function.Surjective f) (he : ∀ x y, f x = f y ↔ x = y ∨ R x y) :
    Nonempty (Quotient (Relation.EqvGen.setoid R) ≃ₜ Half) := by
  refine (glued (quotient_of_compact hf hs) (Relation.EqvGen.setoid R) ?_).nonempty
  intro x y
  constructor
  · intro h
    induction h with
    | rel x y h => exact (he _ _).mpr (.inr h)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  · intro h
    rcases (he x y).mp h with rfl|r
    · exact .refl _
    · exact .rel _ _ r

lemma reflected : Nonempty (Quotient mirror ≃ₜ Half) := by
  let f : I → Half := fun x => ⟨min (x:ℝ) (1-x), by
    have := x.property
    constructor
    · exact le_min this.1 (sub_nonneg.mpr this.2)
    · rcases le_total (x:ℝ) (1-x) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith⟩
  refine identify _ f (by unfold f; fun_prop) ?_ ?_
  · rintro ⟨t,a,b⟩
    exact ⟨⟨t,a,by linarith⟩,Subtype.ext (min_eq_left (by change t ≤ 1-t; linarith))⟩
  · intro x y
    rw [Subtype.ext_iff, Subtype.ext_iff (a1 := x)]
    change min (x:ℝ) (1-x) = min (y:ℝ) (1-y) ↔ _ ∨ (x:ℝ) = 1-y
    simp only [min_def]
    split_ifs <;> grind

lemma collapsed : Nonempty (Quotient collapse ≃ₜ Half) := by
  let f : I → Half := fun x => ⟨min (x:ℝ) (1/4) + max 0 ((x:ℝ)-3/4), by
    obtain ⟨a,b⟩ := x.property
    simp only [mem_Icc,min_def,max_def]
    split_ifs <;> constructor <;> linarith⟩
  refine identify _ f (by unfold f; fun_prop) ?_ ?_
  · rintro ⟨t,a,b⟩
    by_cases h : t ≤ 1/4
    · refine ⟨⟨t,a,by linarith⟩,Subtype.ext ?_⟩
      change min t (1/4) + max 0 (t-3/4) = t
      rw [min_eq_left h,max_eq_left (by linarith),add_zero]
    · refine ⟨⟨t+1/2,by linarith,by linarith⟩,Subtype.ext ?_⟩
      change min (t+1/2) (1/4) + max 0 (t+1/2-3/4) = t
      rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
  · intro x y
    simp only [Subtype.ext_iff,f,band,mem_Icc,min_def,max_def]
    split_ifs <;> grind

theorem certificate :
    Nonempty (Quotient mirror ≃ₜ Half) ∧ Nonempty (Quotient collapse ≃ₜ Half) ∧
    ∀ f : ℝ → ℝ, Affine.Pieces f →
      ((∀ t ∈ Icc (0:ℝ) 1, f t = f (1-t)) ↔ f 0 = f 1 ∧ f (1/4) = f (3/4)) ∧
      ((∀ t ∈ Icc (1/4:ℝ) (3/4), f t = f (1/2)) ↔
        f (1/4) = f (1/2) ∧ f (1/2) = f (3/4)) :=
  ⟨reflected,collapsed,Affine.certificate⟩
end Arche.Lessons.Astra.ClaimsDevTopBuiltQuotientMapTheSuperfluousPoint1.Quotients
