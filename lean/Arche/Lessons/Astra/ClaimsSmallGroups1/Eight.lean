import Mathlib

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Eight
set_option autoImplicit false

abbrev Rule := Bool × Bool × Bool

structure State (r : Rule) where
  x : Bool
  y : Bool
  lamp : Bool
deriving DecidableEq, Fintype

variable {r : Rule}

/-- The third bit records pressing x while y is up. -/
def carry (u v : State r) : Bool :=
  (r.1 && u.x && v.x) ^^ (r.2.1 && u.y && v.y) ^^ (r.2.2 && u.y && v.x)

instance : Mul (State r) :=
  ⟨fun u v => ⟨u.x ^^ v.x, u.y ^^ v.y, u.lamp ^^ v.lamp ^^ carry u v⟩⟩
instance : One (State r) := ⟨⟨false,false,false⟩⟩
instance : Inv (State r) := ⟨fun u => ⟨u.x,u.y,u.lamp ^^ carry u u⟩⟩

private theorem laws : ∀ r : Rule,
    (∀ u v w : State r, (u*v)*w = u*(v*w)) ∧
    ∀ u : State r, 1*u = u ∧ u*1 = u ∧ u⁻¹*u = 1 := by decide +kernel

instance : Group (State r) where
  mul_assoc := (laws r).1
  one_mul u := ((laws r).2 u).1
  mul_one u := ((laws r).2 u).2.1
  inv_mul_cancel u := ((laws r).2 u).2.2

abbrev Cube := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
abbrev Clock := Multiplicative (ZMod 4 × ZMod 2)
abbrev Square := DihedralGroup 4
abbrev Quat := QuaternionGroup 2

def word {G : Type} [Group G] (X Y L : G) (v : State r) : G :=
  (if v.x then X else 1) * (if v.y then Y else 1) * (if v.lamp then L else 1)

private theorem test {G : Type} [Group G] [Fintype G] (r : Rule) (X Y L : G)
    (inj : Function.Injective (word (r := r) X Y L))
    (card : Fintype.card (State r) = Fintype.card G)
    (mul : ∀ a b : State r, word X Y L (a*b) = word X Y L a * word X Y L b) :
    Nonempty (State r ≃* G) :=
  ⟨⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩),mul⟩⟩

open Multiplicative DihedralGroup QuaternionGroup

theorem cube : Nonempty (State (false,false,false) ≃* Cube) := by
  apply test _ (ofAdd (1,0,0)) (ofAdd (0,1,0)) (ofAdd (0,0,1))
  all_goals decide +kernel

theorem clock :
    Nonempty (State (true,false,false) ≃* Clock) ∧
    Nonempty (State (false,true,false) ≃* Clock) ∧
    Nonempty (State (true,true,false) ≃* Clock) := by
  refine ⟨test _ (ofAdd (1,0)) (ofAdd (0,1)) (ofAdd (2,0)) ?_ ?_ ?_,
    test _ (ofAdd (0,1)) (ofAdd (1,0)) (ofAdd (2,0)) ?_ ?_ ?_,
    test _ (ofAdd (1,0)) (ofAdd (1,1)) (ofAdd (2,0)) ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem square :
    Nonempty (State (false,false,true) ≃* Square) ∧
    Nonempty (State (true,false,true) ≃* Square) ∧
    Nonempty (State (false,true,true) ≃* Square) := by
  refine ⟨test _ (sr 0) (sr 1) (DihedralGroup.r 2) ?_ ?_ ?_,
    test _ (DihedralGroup.r 1) (sr 0) (DihedralGroup.r 2) ?_ ?_ ?_,
    test _ (sr 0) (DihedralGroup.r 1) (DihedralGroup.r 2) ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem quat : Nonempty (State (true,true,true) ≃* Quat) := by
  apply test _ (a 1) (xa 0) (a 2)
  all_goals decide +kernel

def invol (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  (univ.filter fun g : G => g*g = 1).card

lemma invariant {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) : invol G = invol H := by
  unfold invol
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun g => by
    change g*g = 1 ↔ e g * e g = 1
    rw [← map_mul, map_eq_one_iff e e.injective]))

theorem certificate :
    Fintype.card Rule = 8 ∧
    Nonempty (State (false,false,false) ≃* Cube) ∧
    (Nonempty (State (true,false,false) ≃* Clock) ∧
     Nonempty (State (false,true,false) ≃* Clock) ∧
     Nonempty (State (true,true,false) ≃* Clock)) ∧
    (Nonempty (State (false,false,true) ≃* Square) ∧
     Nonempty (State (true,false,true) ≃* Square) ∧
     Nonempty (State (false,true,true) ≃* Square)) ∧
    Nonempty (State (true,true,true) ≃* Quat) ∧
    (¬ Nonempty (Cube ≃* Clock) ∧ ¬ Nonempty (Cube ≃* Square) ∧
     ¬ Nonempty (Cube ≃* Quat) ∧ ¬ Nonempty (Clock ≃* Square) ∧
     ¬ Nonempty (Clock ≃* Quat) ∧ ¬ Nonempty (Square ≃* Quat)) ∧
    (∀ r : Rule, (∀ v : State r, v^4 = 1) ∧
      ¬ Nonempty (State r ≃* Multiplicative (ZMod 8))) ∧
    (∀ r : Rule, let X : State r := ⟨true,false,false⟩
                 let Y : State r := ⟨false,true,false⟩
                 X^2 = ⟨false,false,r.1⟩ ∧ Y^2 = ⟨false,false,r.2.1⟩ ∧
                 (X*Y)^2 = ⟨false,false,r.1 ^^ r.2.1 ^^ r.2.2⟩ ∧
                 ((∀ a b : State r, a*b = b*a) ↔ r.2.2 = false)) := by
  refine ⟨by decide,cube,clock,square,quat,?_,?_,by decide +kernel⟩
  · have a : invol Cube = 8 := by decide +kernel
    have b : invol Clock = 4 := by decide +kernel
    have c : invol Square = 6 := by decide +kernel
    have d : invol Quat = 2 := by decide +kernel
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rintro ⟨e⟩ <;> have := invariant e <;> omega
  · have fourth : ∀ r : Rule, ∀ v : State r, v^4 = 1 := by decide +kernel
    intro r
    refine ⟨fourth r, ?_⟩
    rintro ⟨e⟩
    obtain ⟨v,hv⟩ := e.surjective (ofAdd 1)
    have h := congrArg e (fourth r v)
    rw [map_pow, map_one, hv] at h
    exact (by decide : (ofAdd 1 : Multiplicative (ZMod 8))^4 ≠ 1) h

end Arche.Lessons.Astra.ClaimsSmallGroups1.Eight
