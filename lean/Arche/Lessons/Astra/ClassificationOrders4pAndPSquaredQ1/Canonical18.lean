import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Split18
import Mathlib.Algebra.Module.ZMod

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Canonical18

open Models Models.Label Split18 Arche.Drills.Items.TwoRunsPSquaredQ

variable {P : Type*} [CommGroup P]

lemma twist (A : MulAut (C 9)) (h : ∀ v, A (A v) = v) :
    (∀ v, A v = v) ∨ ∀ v, A v = v⁻¹ := by
  let f : ZMod 9 →+ ZMod 9 :=
    { toFun := fun x => (A (Multiplicative.ofAdd x)).toAdd
      map_zero' := map_one A
      map_add' := fun x y => map_mul A _ _ }
  let t := f 1
  have eq (x : ZMod 9) : f x = x*t := by
    have e := map_nsmul f 1 x.val
    simpa [nsmul_eq_mul,t] using e
  have sqt : t^2 = 1 := (sq t).trans ((eq t).symm.trans (h (Multiplicative.ofAdd 1)))
  rcases (by decide : ∀ z : ZMod 9, z^2 = 1 → z = 1 ∨ z = -1) t sqt with a|a
  · exact .inl (fun v => show f v.toAdd = v.toAdd by rw [eq,a,mul_one])
  · exact .inr (fun v => show f v.toAdd = -v.toAdd by rw [eq,a,mul_neg_one])

abbrev R := ZMod 3
abbrev V := R × R

def linear (A : MulAut Plane) : V →ₗ[R] V :=
  AddMonoidHom.toZModLinearMap 3
    { toFun := fun v => ((A (Multiplicative.ofAdd v.1,Multiplicative.ofAdd v.2)).1.toAdd,
          (A (Multiplicative.ofAdd v.1,Multiplicative.ofAdd v.2)).2.toAdd)
      map_zero' := congrArg (fun x : Plane => (x.1.toAdd,x.2.toAdd)) (map_one A)
      map_add' := fun x y => congrArg (fun x : Plane => (x.1.toAdd,x.2.toAdd))
        (map_mul A (Multiplicative.ofAdd x.1,Multiplicative.ofAdd x.2)
          (Multiplicative.ofAdd y.1,Multiplicative.ofAdd y.2)) }

def pos (L : V →ₗ[R] V) (x : V) := (2 : R) • (x + L x)
def neg (L : V →ₗ[R] V) (x : V) := (2 : R) • (x - L x)

lemma projections (L : V →ₗ[R] V) (h : ∀ v, L (L v) = v) (x : V) :
    pos L x + neg L x = x ∧ L (pos L x) = pos L x ∧ L (neg L x) = -neg L x := by
  unfold pos neg
  refine ⟨?_,?_,?_⟩
  · rw [← smul_add,show x + L x + (x - L x) = (2 : R) • x by rw [two_smul]; abel,
      smul_smul,show (2 : R)*2 = 1 by decide,one_smul]
  · rw [map_smul,map_add,h,add_comm]
  · rw [map_smul,map_sub,h,← neg_sub x,smul_neg]

lemma bothZero {x y : V} (L : V →ₗ[R] V) (hx : L x = x) (hy : L y = -y)
    (e : x+y = 0) : x = 0 ∧ y = 0 := by
  have e' := congrArg L e
  rw [map_add,hx,hy,map_zero] at e'
  have z : y = 0 := by
    have yz : (2 : R) • y = 0 := by
      rw [two_smul]
      calc
        _ = (x+y) - (x + -y) := by abel
        _ = _ := by rw [e,e',sub_zero]
    exact (smul_eq_zero.mp yz).resolve_left (by decide)
  exact ⟨by simpa [z] using e,z⟩

#check LinearEquiv.ofBijective
#check Finite.injective_iff_bijective
#check injective_iff_map_eq_zero
#check MulAut.congr_apply
#check MulAut.congr_apply_apply
end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Canonical18
