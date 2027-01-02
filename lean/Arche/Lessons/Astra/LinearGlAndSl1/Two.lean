import Mathlib

namespace Arche.Lessons.Astra.LinearGlAndSl1.Two

open Matrix

noncomputable section

variable {F : Type*} [Field F]

def upper (a d : Fˣ) (b : F) : Matrix (Fin 2) (Fin 2) F := !![a.val,b;0,d.val]
def unip (x : F) : Matrix (Fin 2) (Fin 2) F := !![1,x;0,1]

lemma inverse (a d : Fˣ) (b : F) :
    (upper a d b)⁻¹ = !![1/a.val, -b/(a.val*d.val);0,1/d.val] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

lemma conjugate (a d : Fˣ) (b x : F) :
    upper a d b * unip x * (upper a d b)⁻¹ = unip (a.val*x/d.val) := by
  rw [inverse]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,unip,Matrix.mul_apply,Fin.sum_univ_two]
  field_simp
  ring

lemma times (x y : F) : unip x * unip y = unip (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unip,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

lemma zero : unip (0:F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unip]

def U (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) where
  carrier := {g | ∃ x : F, g.val = unip x}
  one_mem' := ⟨0,zero.symm⟩
  mul_mem' := by
    rintro g h ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [Units.val_mul,hx,hy,times]⟩
  inv_mem' := by
    rintro g ⟨x,hx⟩
    refine ⟨-x,?_⟩
    have e : g.val * unip (-x) = 1 := by rw [hx,times,add_neg_cancel,zero]
    exact Matrix.right_inv_eq_right_inv g.mul_inv e

theorem mem (g : GL (Fin 2) F) :
    g ∈ U F ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [hx]; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h0,h1,h2⟩
    refine ⟨g.val 0 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,unip]

def unit (x : F) : U F :=
  ⟨⟨unip x,unip (-x),by rw [times,add_neg_cancel,zero],by rw [times,neg_add_cancel,zero]⟩,
    x,rfl⟩

lemma shape (g : U F) : g.val.val = unip (g.val.val 0 1) := by
  obtain ⟨x,hx⟩ := g.property
  rw [hx]
  rfl

def entry (F : Type*) [Field F] : U F ≃* Multiplicative F where
  toFun g := Multiplicative.ofAdd (g.val.val 0 1)
  invFun x := unit x.toAdd
  left_inv g := Subtype.ext (Units.ext (shape g).symm)
  right_inv _ := rfl
  map_mul' g h := by
    change Multiplicative.ofAdd ((g.val.val * h.val.val) 0 1) = _
    rw [shape g,shape h,times]
    rfl

def Statement (F : Type*) [Field F] : Prop :=
  (∀ (a d : Fˣ) (b x : F),
    !![a.val,b;0,d.val] * !![1,x;0,1] * (!![a.val,b;0,d.val])⁻¹ =
      !![1,a.val*x/d.val;0,1]) ∧
  (∀ g : GL (Fin 2) F, g ∈ U F ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1) ∧
  ∃ e : U F ≃* Multiplicative F, (∀ g, (e g).toAdd = g.val.val 0 1) ∧
    ∀ (a d : Fˣ) (b : F) (g : U F), upper a d b * g.val.val * (upper a d b)⁻¹ =
      (e.symm (Multiplicative.ofAdd ((a.val/d.val) * (e g).toAdd))).val.val

theorem certificate (F : Type*) [Field F] : Statement F := by
  refine ⟨conjugate,mem,entry F,fun g => rfl,fun a d b g => ?_⟩
  change _ = unip ((a.val/d.val) * g.val.val 0 1)
  rw [shape g,conjugate,div_mul_eq_mul_div]
  rfl


end
end Arche.Lessons.Astra.LinearGlAndSl1.Two
