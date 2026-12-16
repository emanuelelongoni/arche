import Mathlib.Algebra.Algebra.Bilinear
import Arche.Lessons.Balance

/-! Mapping cones in degrees −1, 0, 1. A two-term cochain complex of
abelian groups, in degrees 0 and 1, has exactly one differential. -/
noncomputable section
namespace Arche.Cone
open LinearMap (ker range)
open Submodule.Quotient (mk)

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

structure Square (a : A →ₗ[ℤ] B) (b : C →ₗ[ℤ] D) where
  low : A →ₗ[ℤ] C
  high : B →ₗ[ℤ] D
  commute : ∀ x, high (a x) = b (low x)

variable {a : A →ₗ[ℤ] B} {b : C →ₗ[ℤ] D} (f : Square a b)

def enter : A →ₗ[ℤ] B × C := (-a).prod f.low
def leave : B × C →ₗ[ℤ] D := f.high.coprod b

theorem cancel : (leave f).comp (enter f) = 0 := by
  apply LinearMap.ext
  intro x
  change f.high (-a x) + b (f.low x) = 0
  rw [map_neg, f.commute, neg_add_cancel]

def times (n : ℤ) : ℤ →ₗ[ℤ] ℤ := LinearMap.mul ℤ ℤ n
def bridge : Square (times 3) (times 6) where
  low := LinearMap.id
  high := times 2
  commute x := by change 2 * (3*x) = 6*x; ring

theorem fold : (∀ x, enter bridge x = (-3*x,x)) ∧
    (∀ y z, leave bridge (y,z) = 2*y + 6*z) ∧
    (leave bridge).comp (enter bridge) = 0 := by
  refine ⟨?_, fun _ _ => rfl, cancel bridge⟩
  intro x
  change (-(3*x),x) = (-3*x,x)
  rw [neg_mul]

def wrong := (times 3).prod bridge.low
theorem slip : wrong 1 = (3,1) ∧ leave bridge (wrong 1) = 12 ∧
    (leave bridge).comp wrong ≠ 0 := by
  have hit : leave bridge (wrong 1) = 12 := rfl
  refine ⟨rfl, hit, ?_⟩
  intro e
  have h : leave bridge (wrong 1) = 0 := LinearMap.congr_fun e 1
  omega

abbrev Middle := ker (leave bridge) ⧸
  Balance.boundaries (enter bridge) (leave bridge) fold.2.2

theorem lower : (∀ x : ker (enter bridge), x = 0) ∧ (∀ x : Middle, x = 0) := by
  constructor
  · intro x
    exact Subtype.ext (congrArg Prod.snd (show enter bridge x = 0 from x.property))
  · apply (Balance.vanishing _ _ fold.2.2).mpr
    apply le_antisymm ((Balance.test _ _).mp fold.2.2)
    rintro ⟨y,z⟩ h
    change 2*y + 6*z = 0 at h
    refine ⟨z, ?_⟩
    rw [fold.1]
    exact Prod.ext (show -3*z = y by omega) rfl

theorem even (t : ℤ) : t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t := by
  constructor
  · rintro ⟨⟨y,z⟩, rfl⟩
    exact ⟨y+3*z, by rw [fold.2.1]; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k,0), by rw [fold.2.1]; ring⟩

def red (n : ℕ) := (Int.castAddHom (ZMod n)).toIntLinearMap

theorem label (P : Submodule ℤ ℤ) (n : ℕ) (description : ∀ t, t ∈ P ↔ (n : ℤ) ∣ t) :
    ∃ e : (ℤ ⧸ P) ≃ₗ[ℤ] ZMod n, ∀ t : ℤ, e (mk t) = t := by
  have zeroTest (t : ℤ) : red n t = 0 ↔ t ∈ P :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t n).trans (description t).symm
  let L := P.liftQ (red n) (fun {x} h => (zeroTest x).mpr h)
  have hits : Function.Surjective L := by
    intro w
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective w
    exact ⟨mk k,rfl⟩
  have unique : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨k,rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact (Submodule.Quotient.mk_eq_zero P).mpr ((zeroTest k).mp hw)
  exact ⟨LinearEquiv.ofBijective L ⟨unique,hits⟩, fun _ => rfl⟩

theorem parity : (∀ x : ker (enter bridge), x = 0) ∧
    (∀ x : Middle, x = 0) ∧
    (∀ t, t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t) ∧
    (∃ e : (ℤ ⧸ range (leave bridge)) ≃ₗ[ℤ] ZMod 2, ∀ t : ℤ, e (mk t) = t) ∧
    (mk 1 : ℤ ⧸ range (leave bridge)) ≠ 0 := by
  refine ⟨lower.1, lower.2, even, label _ 2 even, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, even]
  decide
def base : ker a →ₗ[ℤ] ker b :=
  (f.low.comp (ker a).subtype).codRestrict (ker b) fun x => by
    change b (f.low x) = 0
    rw [← f.commute, show a x = 0 from x.property, map_zero]

def upper : (B ⧸ range a) →ₗ[ℤ] (D ⧸ range b) :=
  (range a).mapQ (range b) f.high (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.low x,(f.commute x).symm⟩)

def Quasi := Function.Bijective (base f) ∧ Function.Bijective (upper f)

/-- At the two ends of the cone the only nonzero map of the short row
is an identity. At the middle use inclusion of C and projection to B. -/
theorem row :
    Function.Injective (fun c : C => ((0 : B),c)) ∧
    (∀ p : B × C, p.1 = 0 ↔ ∃ c : C, p = (0,c)) ∧
    Function.Surjective (@Prod.fst B C) ∧
    (∀ c, leave f (0,c) = b c) ∧
    (∀ x, (enter f x).1 = -a x) ∧ ker (-a) = ker a ∧ range (-a) = range a := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, ?_, fun y => ⟨(y,0),rfl⟩, ?_,
    fun _ => rfl, ?_, ?_⟩
  · rintro ⟨y,z⟩
    exact ⟨fun h => ⟨z, Prod.ext h rfl⟩, by rintro ⟨c,h⟩; exact congrArg Prod.fst h⟩
  · intro c
    change f.high 0 + b c = b c
    rw [map_zero, zero_add]
  · ext x
    simp
  · ext y
    constructor <;> rintro ⟨x,rfl⟩ <;> exact ⟨-x, by simp⟩

theorem lift :
    (∀ x : ker a, enter f x = (0, (base f x).val)) ∧
    (∀ y z, (mk (leave f (y,z)) : D ⧸ range b) = upper f (mk y)) := by
  constructor
  · intro x
    refine Prod.ext ?_ rfl
    change -a x = 0
    rw [show a x = 0 from x.property, neg_zero]
  · intro y z
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨z, by change b z = f.high y + b z - f.high y; rw [add_sub_cancel_left]⟩

theorem misses (c : ℤ ⧸ range (times 3)) : upper bridge c ≠ mk 1 := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  intro h
  obtain ⟨k,hk⟩ := (Submodule.Quotient.eq _).mp
    (show (mk (2*y) : ℤ ⧸ range (times 6)) = mk 1 from h)
  change 6*k = 2*y - 1 at hk
  omega

theorem connect : (∀ x : ker (times 3), enter bridge x = (0, (x : ℤ))) ∧
    (∀ y z : ℤ, (mk (leave bridge (y,z)) : ℤ ⧸ range (times 6)) =
      upper bridge (mk y)) ∧
    (∀ y : ℤ, upper bridge (mk y) = mk (2*y)) ∧
    upper bridge (mk 1) ≠ mk (-2) ∧ (∀ c, upper bridge c ≠ mk 1) ∧
    ¬ Quasi bridge := by
  refine ⟨(lift bridge).1,(lift bridge).2,fun _ => rfl,?_,misses,?_⟩
  · intro h
    obtain ⟨k,hk⟩ := (Submodule.Quotient.eq _).mp
      (show (mk 2 : ℤ ⧸ range (times 6)) = mk (-2) from h)
    change 6*k = 2 - -2 at hk
    omega
  · intro h
    obtain ⟨c,hc⟩ := h.2.2 (mk 1)
    exact misses c hc
