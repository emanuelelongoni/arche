import Arche.Lessons.Astra.FreePresentations1.Largest
import Arche.Lessons.GroupProofs.FreePresentations2.Shared

namespace Arche.Lessons.Astra.FreePresentations1.Table

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Subgroup
variable {X G : Type*} [Group G]

def row (p : G × G) : Word G := [(p.1,true), (p.2,true), (p.1*p.2,false)]
def table (G : Type*) [Group G] := Set.range (row (G := G))

lemma collapse (g h : G) :
    gen (table G) g * gen (table G) h = gen (table G) (g*h) := by
  have hr := Largest.holds (R := table G) (r := row (g,h)) ⟨(g,h),rfl⟩
  apply eq_of_mul_inv_eq_one
  simpa [bar,val,row,← mul_assoc] using hr

lemma letters (G : Type*) [Group G] : Function.Surjective (gen (table G)) := by
  let x := gen (table G)
  have one : x 1 = 1 := by
    apply mul_left_cancel (a := x 1)
    simpa [x] using collapse (1 : G) 1
  have inv (g : G) : x g⁻¹ = (x g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [show x g⁻¹ * x g = x _ from collapse g⁻¹ g, inv_mul_cancel,one]
  let T : Subgroup (Pres (table G)) := {
    carrier := Set.range x
    one_mem' := ⟨1,one⟩
    mul_mem' := by
      rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨_,(collapse g h).symm⟩
    inv_mem' := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_,inv g⟩ }
  have full : ⊤ ≤ T := by
    rw [← Largest.generate (table G), closure_le]
    exact Set.Subset.refl _
  exact fun y => full (mem_top y)

universe u

theorem certificate (G : Type u) [Group G] :
    (∃ e : Pres (table G) ≃* G, ∀ g : G, e (gen (table G) g) = g) ∧
    (Finite G → (table G).Finite ∧ (table G).ncard = Nat.card G ^ 2 ∧
      ∃ (X : Type u) (_ : Finite X) (R : Set (Word X)), R.Finite ∧ Nonempty (Pres R ≃* G)) := by
  have h : ∀ r ∈ table G, val (id : G → G) r = 1 := by
    rintro _ ⟨⟨g,h⟩,rfl⟩
    simp [row,val,← mul_assoc]
  obtain ⟨f,fg,sur,_⟩ := Largest.onto id (by simp) h
  have inj : Function.Injective f := by
    intro u v
    obtain ⟨g,rfl⟩ := letters G u
    obtain ⟨k,rfl⟩ := letters G v
    rw [fg,fg]
    exact congrArg _
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  refine ⟨⟨e,fg⟩, fun fin => ?_⟩
  have finite : (table G).Finite := Set.finite_range _
  refine ⟨finite,?_,G,fin,table G,finite,⟨e⟩⟩
  have distinct : Function.Injective (row (G := G)) := by
    rintro ⟨g,h⟩ ⟨u,v⟩ eq
    simp [row] at eq
    exact Prod.ext eq.1 eq.2.1
  rw [table, Set.ncard_range_of_injective distinct, Nat.card_prod, sq]

end Arche.Lessons.Astra.FreePresentations1.Table
