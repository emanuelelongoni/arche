import Arche.Lessons.Linear.AffineLineSubgroups

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine
open Arche.Lessons.Linear.AffineLineSubgroups SemidirectProduct Multiplicative
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def f (c : (ZMod p)ˣ) (k : ZMod p) : G p := ⟨ofAdd k,c⟩

lemma prod (c d : (ZMod p)ˣ) (k l : ZMod p) :
    f c k * f d l = f (c*d) (c*l+k) := by
  rw [add_comm]
  rfl

lemma inverse (c : (ZMod p)ˣ) (k : ZMod p) :
    (f c k)⁻¹ = f c⁻¹ (-(↑c⁻¹ : ZMod p)*k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [prod, mul_inv_cancel, neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
  rfl

def perm : G p →* Equiv.Perm (ZMod p) where
  toFun g := { toFun := act g
               invFun := act g⁻¹
               left_inv := fun x => by rw [← compose,inv_mul_cancel]; change (1 : ZMod p)*x+0=x; simp
               right_inv := fun x => by rw [← compose,mul_inv_cancel]; change (1 : ZMod p)*x+0=x; simp }
  map_one' := by ext x; change (1 : ZMod p)*x+0=x; simp
  map_mul' g h := Equiv.ext (compose g h)

lemma faithful : Function.Injective (perm (p := p)) := by
  intro g h e
  have L (x : ZMod p) : act g x = act h x := DFunLike.congr_fun e x
  have k := L 0
  have c := L 1
  simp only [act,mul_zero,zero_add,mul_one] at k c
  rw [k] at c
  exact SemidirectProduct.ext (congrArg ofAdd k) (Units.ext (add_right_cancel c))

lemma trans (c : (ZMod p)ˣ) (k s : ZMod p) :
    f c k * tr s * (f c k)⁻¹ = tr (c*s) := by
  change f c k * f 1 s * _ = f 1 _
  rw [inverse,prod,prod,mul_one,mul_inv_cancel,neg_mul,mul_neg,← mul_assoc,Units.mul_inv,one_mul]
  congr 1
  ring

lemma shift (c : (ZMod p)ˣ) (k s : ZMod p) :
    tr s * f c k * (tr s)⁻¹ = f c (k+(1-(c : ZMod p))*s) := by
  change f 1 s * f c k * (f 1 s)⁻¹ = _
  rw [inverse,prod,prod,one_mul,mul_one,inv_one,Units.val_one]
  congr 1
  ring

def fixed (c : (ZMod p)ˣ) (k : ZMod p) := k*(1-(c : ZMod p))⁻¹

lemma point (c : (ZMod p)ˣ) (k : ZMod p) (h : c ≠ 1) :
    (∀ x, perm (f c k) x = x ↔ x = fixed c k) ∧
    tr (fixed c k) * inr c * (tr (fixed c k))⁻¹ = f c k ∧ orderOf (f c k) = orderOf c := by
  have hn : 1 - (c : ZMod p) ≠ 0 := sub_ne_zero.mpr (fun e => h (Units.ext e.symm))
  have key : (1-(c : ZMod p))*fixed c k = k := by
    unfold fixed
    rw [mul_comm, mul_assoc,inv_mul_cancel₀ hn,mul_one]
  have e : tr (fixed c k) * inr c * (tr (fixed c k))⁻¹ = f c k := by
    change tr _ * f c 0 * _ = _
    rw [shift,key,zero_add]
  refine ⟨fun x => ?_,e,?_⟩
  · change (c : ZMod p)*x+k = x ↔ _
    rw [← mul_right_inj' hn (a := x) (b := fixed c k),key]
    constructor <;> intro eq <;> linear_combination -eq
  · rw [← e]
    exact ((MulAut.conj (tr (fixed c k))).orderOf_eq (inr c)).trans
      (orderOf_injective _ inr_injective c)

lemma nonabelian (U : Subgroup (ZMod p)ˣ) :
    (∃ x ∈ liftU U, ∃ y ∈ liftU U, x*y ≠ y*x) ↔ 1 < Nat.card U := by
  rw [U.one_lt_card_iff_ne_bot]
  constructor
  · rintro ⟨x,hx,y,hy,n⟩ rfl
    have a : x.right = 1 := hx
    have b : y.right = 1 := hy
    apply n
    rw [← inl_left_mul_inr_right x,← inl_left_mul_inr_right y,a,b,map_one,mul_one,mul_one,
      ← map_mul, ← map_mul, mul_comm]
  · intro h
    obtain ⟨c,hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
    refine ⟨f c 0,c.property,f 1 1,U.one_mem,?_⟩
    rw [prod,prod,mul_one,one_mul,mul_one,add_zero,mul_zero,zero_add]
    intro e
    exact hc (Subtype.ext (Units.ext (congrArg (fun g : G p => g.left.toAdd) e)))

