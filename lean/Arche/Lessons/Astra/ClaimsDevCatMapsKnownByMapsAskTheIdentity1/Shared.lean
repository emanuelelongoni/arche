
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared

abbrev P := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
abbrev R := QuaternionGroup 2 × Multiplicative (ZMod 2)

structure Q where
  i : ZMod 4
  j : ZMod 4
  deriving DecidableEq, Fintype

def sign (j : ZMod 4) := (-1 : ZMod 4)^j.val

lemma sign_add : ∀ x y, sign (x+y) = sign x * sign y := by decide

instance : One Q := ⟨⟨0,0⟩⟩
instance : Mul Q := ⟨fun x y => ⟨x.i + sign x.j * y.i, x.j + y.j⟩⟩
instance : Inv Q := ⟨fun x => ⟨-(sign (-x.j)*x.i), -x.j⟩⟩

instance : Group Q where
  mul_assoc x y z := by
    change Q.mk (x.i + sign x.j*y.i + sign (x.j+y.j)*z.i) (x.j+y.j+z.j) =
      Q.mk (x.i + sign x.j*(y.i+sign y.j*z.i)) (x.j+(y.j+z.j))
    simp only [sign_add,add_assoc,mul_add,mul_assoc]
  one_mul x := by revert x; decide
  mul_one x := by revert x; decide
  inv_mul_cancel x := by revert x; decide

def r : Q := ⟨1,0⟩
def s : Q := ⟨0,1⟩

lemma presentation : Nat.card Q = 16 ∧ r^4 = 1 ∧ s^4 = 1 ∧ s*r*s⁻¹ = r⁻¹ ∧
    Subgroup.closure ({r,s} : Set Q) = ⊤ := by
  rw [Nat.card_eq_fintype_card]
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  have eq : ∀ x : Q, x = r^x.i.val * s^x.j.val := by decide
  apply top_unique
  intro x _
  rw [eq x]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared
