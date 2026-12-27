import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ChemShapes3.Distinct
open Equiv Function SemidirectProduct

/-- Number opposite pairs by the three axes and distinguish their two ends.
For the polygon and prism these are the residues modulo three and the parity. -/
abbrev V := Fin 3 × ℤˣ

lemma six : Nat.card V = 6 := by
  simp [V,Nat.card_eq_fintype_card,Fintype.card_units_int]

/-- A labelling is a bijection from places to labels. Moving the places
precomposes that bijection, so its form is a left coset. -/
def forms (H : Subgroup (Perm V)) := Nat.card (Perm V ⧸ H)

theorem free (H : Subgroup (Perm V)) (x : Perm V) :
    (∀ g : H, x * g.val = x → g = 1) ∧
    Nat.card {y : Perm V // (y : Perm V ⧸ H) = (x : Perm V ⧸ H)} = Nat.card H := by
  refine ⟨fun g h => Subtype.ext (mul_left_cancel (h.trans (mul_one x).symm)),?_⟩
  symm
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨x*g.val, Eq.symm (QuotientGroup.eq.mpr (by simp))⟩
    invFun := fun y => ⟨x⁻¹*y.val,QuotientGroup.eq.mp y.property.symm⟩
    left_inv := fun g => Subtype.ext (inv_mul_cancel_left _ _)
    right_inv := fun y => Subtype.ext (mul_inv_cancel_left _ _) }

lemma count {G : Type} [Group G] (f : G →* Perm V) (hf : Injective f) :
    forms f.range * Nat.card G = 720 := by
  have e := MulEquiv.ofInjective f hf
  rw [forms,Nat.card_congr e.toEquiv,← Subgroup.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_perm,six]
  decide

lemma half {G : Type} [Group G] (o : G →* ℤˣ) (h : Surjective o) :
    Nat.card o.ker * 2 = Nat.card G := by
  have m := o.ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr h,Subgroup.card_top,
    Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int] at m
  exact m

abbrev D := Perm (Fin 3) × ℤˣ

/-- All axis permutations and a simultaneous choice whether to swap the ends. -/
def ringAction : D →* Perm V where
  toFun a := a.1.prodCongr (Equiv.mulLeft a.2)
  map_one' := by ext x <;> simp
  map_mul' := by intros a b; ext x <;> simp [mul_assoc]

lemma ringInj : Injective ringAction := by
  intro a b h
  have t (i : Fin 3) : (a.1 i,a.2 * 1) = (b.1 i,b.2 * 1) :=
    DFunLike.congr_fun h (i,1)
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (t i))
    (by simpa using congrArg Prod.snd (t 0))

def prismSign : D →* ℤˣ where
  toFun a := Perm.sign a.1 * a.2
  map_one' := by simp
  map_mul' := by intros; simp; ac_rfl

def shift : Perm (Fin 3) →* MulAut (Fin 3 → ℤˣ) where
  toFun p := {
    toFun f i := f (p.symm i)
    invFun f i := f (p i)
    left_inv := by intro f; funext i; simp
    right_inv := by intro f; funext i; simp
    map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev W := SemidirectProduct _ _ shift

/-- Independent flips of the ends, indexed by the output axis. -/
def octAction : W →* Perm V where
  toFun a := {
    toFun x := (a.right x.1, a.left (a.right x.1) * x.2)
    invFun x := (a.right.symm x.1,(a.left x.1)⁻¹ * x.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp }
  map_one' := by ext x <;> simp
  map_mul' := by intros a b; ext x <;> simp [shift,mul_assoc]

lemma octInj : Injective octAction := by
  intro a b h
  have t (i : Fin 3) : (a.right i,a.left (a.right i) * 1) =
      (b.right i,b.left (b.right i) * 1) := DFunLike.congr_fun h (i,1)
  have p : a.right = b.right := Equiv.ext fun i => congrArg Prod.fst (t i)
  refine SemidirectProduct.ext ?_ p
  funext i
  simpa [p] using congrArg Prod.snd (t (b.right.symm i))

/-- Orientation of a signed axis permutation. -/
def octSign : W →* ℤˣ where
  toFun a := Perm.sign a.right * ∏ i, a.left i
  map_one' := by simp
  map_mul' := by
    intro a b
    have e : ∏ i, (shift a.right b.left) i = ∏ i, b.left i :=
      Equiv.prod_comp a.right.symm b.left
    simp only [mul_right,map_mul,mul_left,Pi.mul_apply,Finset.prod_mul_distrib,e]
    ac_rfl

