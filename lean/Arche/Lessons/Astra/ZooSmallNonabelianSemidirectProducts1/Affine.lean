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
    f c k * tr s * (f c k)⁻¹ = tr ((c : ZMod p)*s) := by
  change f c k * f 1 s * _ = f 1 _
  rw [inverse,prod,prod,mul_one,mul_inv_cancel,neg_mul,mul_neg,← mul_assoc,Units.mul_inv,one_mul]
  congr 1
  ring

lemma shift (c : (ZMod p)ˣ) (k s : ZMod p) :
    tr s * f c k * (tr s)⁻¹ = f c (k+(1-(c : ZMod p))*s) := by
  change f 1 s * f c k * (f 1 s)⁻¹ = _
  rw [inverse,prod,prod,one_mul,inv_one,mul_one,Units.val_one]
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
    rw [← mul_right_inj' hn (b := x) (c := fixed c k),key]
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

lemma size (U : Subgroup (ZMod p)ˣ) : Nat.card (liftU U) = p * Nat.card U := by
  let e : liftU U ≃ ZMod p × U :=
    { toFun := fun g => (g.val.left.toAdd, ⟨g.val.right, g.property⟩)
      invFun := fun z => ⟨f z.2.val z.1,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_zmod]

lemma units : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

lemma allSize : Nat.card (G p) = p*(p-1) := by
  rw [Nat.card_congr (equivProd (φ := scalar p)), Nat.card_prod,units,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p), Nat.card_zmod]

lemma splitU (U : Subgroup (ZMod p)ˣ) : Split U (Nat.card U) := by
  let e : U ≃* M U := U.equivMapOfInjective _ inr_injective
  refine ⟨cardT,isCyclic_of_prime_card cardT,inferInstance,?_,?_,
    isCyclic_of_surjective e e.surjective, Nat.card_congr e.symm.toEquiv,?_,?_⟩
  · intro g hg
    change mult g ∈ U
    rw [show mult g = 1 from hg]
    exact U.one_mem
  · rintro _ ⟨c,hc,rfl⟩
    exact hc
  · rintro _ ⟨c,_,rfl⟩ ht
    exact SemidirectProduct.ext rfl (show c = 1 from ht)
  · intro g hg
    exact ⟨inl g.left,rfl,inr g.right,⟨g.right,hg,rfl⟩,inl_left_mul_inr_right g⟩

def two : (ZMod 7)ˣ := ⟨2,4,by decide,by decide⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma seven :
    (∀ c : (ZMod 7)ˣ, c ∈ rootsU 7 3 ↔ c.val = 1 ∨ c.val = 2 ∨ c.val = 4) ∧
    liftU (rootsU 7 3) = Subgroup.closure {tr 1, inr two} := by
  constructor
  · change ∀ c : (ZMod 7)ˣ, c^3 = 1 ↔ c.val = 1 ∨ c.val = 2 ∨ c.val = 4
    decide
  · apply le_antisymm
    · intro g hg
      have hc : ∀ c : (ZMod 7)ˣ, c^3 = 1 → ∃ i : Fin 3, c = two^i.val := by decide
      obtain ⟨i, hi⟩ := hc g.right hg
      have ht : tr (1 : ZMod 7) ^ g.left.toAdd.val = (inl g.left : G 7) := by
        unfold tr
        rw [← map_pow,← ofAdd_nsmul,nsmul_one,ZMod.natCast_zmod_val]
        rfl
      rw [← inl_left_mul_inr_right g,← ht,hi,map_pow]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    · rw [Subgroup.closure_le]
      rintro x (rfl|h)
      · exact (rootsU 7 3).one_mem
      · have : x = inr two := h
        rw [this]
        exact (show two^3 = 1 by decide)

theorem certificate :
    Function.Injective (perm (p := p)) ∧ Nat.card (G p) = p*(p-1) ∧
    (∀ c : (ZMod p)ˣ, ∀ k x, perm (f c k) x = c.val*x+k) ∧
    (∀ c d : (ZMod p)ˣ, ∀ k l, f c k * f d l = f (c*d) (c.val*l+k)) ∧
    (∀ c : (ZMod p)ˣ, ∀ k, (f c k)⁻¹ = f c⁻¹ (-(↑c⁻¹ : ZMod p)*k)) ∧
    (∀ c : (ZMod p)ˣ, ∀ k, mult (f c k) = c) ∧ Function.Surjective (mult (p := p)) ∧
    (∀ g : G p, g ∈ mult.ker ↔ ∃ s, g = tr s) ∧ (T p).Normal ∧
    IsCyclic (T p) ∧ Nat.card (T p) = p ∧ Nonempty (G p ⧸ T p ≃* (ZMod p)ˣ) ∧
    (∀ c : (ZMod p)ˣ, ∀ k s, f c k * tr s * (f c k)⁻¹ = tr (c.val*s)) ∧
    (∀ c : (ZMod p)ˣ, ∀ k s, tr s * f c k * (tr s)⁻¹ = f c (k+(1-c.val)*s)) ∧
    (∀ U : Subgroup (ZMod p)ˣ, Nat.card (liftU U) = p * Nat.card U ∧
      Split U (Nat.card U) ∧ Nonempty (U ≃* M U) ∧
      ((∃ x ∈ liftU U, ∃ y ∈ liftU U, x*y ≠ y*x) ↔ 1 < Nat.card U)) ∧
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p-1 ∧
    (∀ d, d ∣ p-1 → (∃! U : Subgroup (ZMod p)ˣ, Nat.card U = d) ∧
      ∃! K : Subgroup (G p), (∃ U, K = liftU U) ∧ Nat.card K = p*d) ∧
    (∀ c : (ZMod p)ˣ, ∀ k, c ≠ 1 →
      (∀ x, perm (f c k) x = x ↔ x = fixed c k) ∧
      tr (fixed c k) * inr c * (tr (fixed c k))⁻¹ = f c k ∧ orderOf (f c k) = orderOf c) ∧
    ((∀ c : (ZMod 7)ˣ, c ∈ rootsU 7 3 ↔ c.val = 1 ∨ c.val = 2 ∨ c.val = 4) ∧
      liftU (rootsU 7 3) = Subgroup.closure {tr 1, inr two}) ∧
    liftU (⊤ : Subgroup (ZMod 5)ˣ) = ⊤ ∧ Nat.card (G 5) = 20 := by
  refine ⟨faithful,allSize,fun _ _ _ => rfl,prod,inverse,fun _ _ => rfl,
    rightHom_surjective,?_,inferInstance,isCyclic_of_prime_card cardT,cardT,
    ⟨QuotientGroup.quotientKerEquivOfSurjective mult rightHom_surjective⟩,trans,shift,
    fun U => ⟨size U,splitU U,⟨U.equivMapOfInjective _ inr_injective⟩,nonabelian U⟩,
    inferInstance,units,?_,point,seven,rfl,allSize⟩
  · intro g
    constructor
    · intro h
      exact ⟨g.left.toAdd,SemidirectProduct.ext rfl h⟩
    · rintro ⟨s,rfl⟩
      rfl
  · intro d hd
    have h : Nat.card (rootsU p d) = d := by
      rw [rootsU,IsCyclic.card_powMonoidHom_ker,units,Nat.gcd_eq_right hd]
    have u : ∀ U : Subgroup (ZMod p)ˣ, Nat.card U = d → U = rootsU p d :=
      fun _ e => IsCyclic.subgroup_eq_iff_card_eq.mpr (e.trans h.symm)
    refine ⟨⟨_,h,u⟩,liftU (rootsU p d),⟨⟨_,rfl⟩,by rw [size,h]⟩,?_⟩
    rintro _ ⟨⟨U,rfl⟩,e⟩
    rw [size] at e
    exact congrArg liftU (u U (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos e))

end
end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Affine
