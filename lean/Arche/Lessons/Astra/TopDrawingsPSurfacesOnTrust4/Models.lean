import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Descent
import Arche.Lessons.VectorFields.FalseField
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Models
noncomputable section
open Descent Set
open Arche.Lessons.VectorFields.FalseField (q)

abbrev T := AddCircle (1:ℝ)
def torus (p : P) : T × T := (p.1,p.2)

lemma modOne (x y : ℝ) : (x : T) = (y : T) ↔ ∃ k : ℤ, y+k = x := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  apply exists_congr
  intro k
  rw [zsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

theorem both : exhibits torus ∧ exhibits q := by
  constructor
  · apply descent torus _ (fun _ => 1) rfl (fun _ => Or.inl rfl)
    · intro p t
      simp only [torus,Prod.mk.injEq,modOne,one_mul]
      grind
    · rintro ⟨x,y⟩
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨(a,b),rfl⟩
  · apply descent q (fun x => Quotient.exists_rep x)
      (fun k => (Arche.Lessons.VectorFields.FalseField.sg k : ℝ))
    · simp
    · intro k
      have h := Arche.Lessons.VectorFields.FalseField.sg_sqR k
      exact or_iff_not_imp_left.mpr fun hn =>
        (mul_eq_zero.mp (show ((Arche.Lessons.VectorFields.FalseField.sg k:ℝ)-1) *
          ((Arche.Lessons.VectorFields.FalseField.sg k:ℝ) - -1) = 0 by linarith)).resolve_left
          (sub_ne_zero.mpr hn) |> sub_eq_zero.mp
    · exact Arche.Lessons.VectorFields.FalseField.q_eq
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Models
