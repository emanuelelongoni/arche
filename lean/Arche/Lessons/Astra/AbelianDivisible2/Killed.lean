import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Killed
open AddSubgroup
universe u
variable {A : Type u} [AddCommGroup A] {p : ℕ}

def S (p : ℕ) (A : Type u) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} (hx : p • x = 0) (hy : p • y = 0) => by
    change p • (x+y) = 0
    rw [smul_add,hx,hy,zero_add]
  neg_mem' := fun {x} (hx : p • x = 0) => by
    change p • (-x) = 0
    rw [smul_neg,hx,neg_zero]

instance socle_module : Module (ZMod p) (S p A) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.2)

lemma scalar (x : S p A) (a : ℤ) : ((a : ZMod p) • x : S p A).val = a • x.val := by
  rw [Int.cast_smul_eq_zsmul]
  rfl

end Arche.Lessons.Astra.AbelianDivisible2.Killed
