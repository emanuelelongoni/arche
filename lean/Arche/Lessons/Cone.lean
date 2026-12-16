import Arche.Lessons.Balance
import Arche.Lessons.CyclicTor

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

/-- The output label is a map on the quotient, not just a residue test. -/
theorem parity : (∀ x : ker (enter bridge), x = 0) ∧
    (∀ x : Middle, x = 0) ∧
    (∀ t, t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t) ∧
    (∃ e : (ℤ ⧸ range (leave bridge)) ≃ₗ[ℤ] ZMod 2, ∀ t : ℤ, e (mk t) = t) ∧
    (mk 1 : ℤ ⧸ range (leave bridge)) ≠ 0 := by
  refine ⟨lower.1, lower.2, even, label _ 2 even, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, even]
  decide

theorem cycles (x : ker a) : f.low x ∈ ker b := by
  change b (f.low x) = 0
  rw [← f.commute, show a x = 0 from x.property, map_zero]

def base : ker a →ₗ[ℤ] ker b :=
  (f.low.comp (ker a).subtype).codRestrict (ker b) (cycles f)

theorem boundaries : range a ≤ (range b).comap f.high := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f.low x,(f.commute x).symm⟩

def upper : (B ⧸ range a) →ₗ[ℤ] (D ⧸ range b) :=
  (range a).mapQ (range b) f.high (boundaries f)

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

theorem integerRow : Function.Injective (times 3) ∧ range (times 3) = ker (red 3) ∧
    Function.Surjective (red 3) :=
  CyclicTor.row 3 (by decide)

theorem firstZero (x : ker (times 3)) : x = 0 := by
  apply Subtype.ext
  have hx : times 3 x = 0 := x.property
  exact integerRow.1 (hx.trans (map_zero _).symm)

theorem connect : (∀ x : ker (times 3), x = 0) ∧
    (∀ x : ker (times 3), enter bridge x = (0, (x : ℤ))) ∧
    (∀ y z : ℤ, (mk (leave bridge (y,z)) : ℤ ⧸ range (times 6)) =
      upper bridge (mk y)) ∧
    (∀ y : ℤ, upper bridge (mk y) = mk (2*y)) ∧
    upper bridge (mk 1) ≠ mk (-2) ∧ (∀ c, upper bridge c ≠ mk 1) ∧
    ¬ Quasi bridge := by
  refine ⟨firstZero,(lift bridge).1,(lift bridge).2,fun _ => rfl,?_,misses,?_⟩
  · intro h
    obtain ⟨k,hk⟩ := (Submodule.Quotient.eq _).mp
      (show (mk 2 : ℤ ⧸ range (times 6)) = mk (-2) from h)
    change 6*k = 2 - -2 at hk
    omega
  · intro h
    obtain ⟨c,hc⟩ := h.2.2 (mk 1)
    exact misses c hc

/-- The two reverse-composite tests, one at each row. -/
def Reverses (g : Square b a) :=
  (∀ x, g.low (f.low x) = x) ∧ (∀ y, g.high (f.high y) = y)

def Corrects (g : Square b a) :=
  ∃ h : B →ₗ[ℤ] A, (∀ x, x - g.low (f.low x) = h (a x)) ∧
    (∀ y, y - g.high (f.high y) = a (h y))

def Strict := ∃ g : Square b a, Reverses f g ∧ Reverses g f
def UpTo := ∃ g : Square b a, Corrects f g ∧ Corrects g f

theorem zeroCorrection (g : Square b a) (h : Reverses f g) : Corrects f g := by
  refine ⟨0,fun x => ?_,fun y => ?_⟩
  · rw [h.1,sub_self]; rfl
  · rw [h.2,sub_self,LinearMap.zero_apply,map_zero]

theorem onClasses (g : Square b a) (h : Corrects f g) :
    Function.LeftInverse (base g) (base f) ∧ Function.LeftInverse (upper g) (upper f) := by
  obtain ⟨k,low,high⟩ := h
  constructor
  · intro x
    have e := low x
    rw [show a x = 0 from x.property,map_zero] at e
    exact Subtype.ext (sub_eq_zero.mp e).symm
  · intro c
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    symm
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨k y,(high y).symm⟩

theorem implications : (Strict f → UpTo f) ∧ (UpTo f → Quasi f) := by
  constructor
  · rintro ⟨g,h,l⟩
    exact ⟨g,zeroCorrection f g h,zeroCorrection g f l⟩
  · rintro ⟨g,h,l⟩
    obtain ⟨h₀,h₁⟩ := onClasses f g h
    obtain ⟨l₀,l₁⟩ := onClasses g f l
    exact ⟨⟨h₀.injective,l₀.surjective⟩,⟨h₁.injective,l₁.surjective⟩⟩

def blank : Square (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
  ⟨0,0,fun _ => rfl⟩

theorem erase : ¬ Strict blank ∧ UpTo blank ∧ Quasi blank := by
  have fail : ¬ Strict blank := by
    rintro ⟨g,h,_⟩
    have e : g.low 0 = 1 := h.1 1
    rw [map_zero] at e
    exact zero_ne_one e
  have fix : Corrects blank blank :=
    ⟨LinearMap.id,fun x => sub_zero x,fun y => sub_zero y⟩
  have yes : UpTo blank := ⟨blank,fix,fix⟩
  exact ⟨fail,yes,(implications blank).2 yes⟩

theorem noInverse : ¬ Strict bridge ∧ ¬ UpTo bridge ∧ ¬ Quasi bridge := by
  have miss := connect.2.2.2.2.2.2
  have fail := mt (implications bridge).2 miss
  exact ⟨mt (implications bridge).1 fail,fail,miss⟩


/-- Present the zero module as the bottom submodule of ℤ. -/
abbrev Trivial := ↥(⊥ : Submodule ℤ ℤ)
def bottom : Trivial →ₗ[ℤ] ZMod 3 := 0

theorem reduces (x : ℤ) : red 3 (times 3 x) = 0 := by
  have e : times 3 x ∈ range (times 3) := ⟨x,rfl⟩
  rw [integerRow.2.1] at e
  exact e

def projection : Square (times 3) bottom where
  low := 0
  high := red 3
  commute := reduces

theorem projected : Quasi projection := by
  constructor
  · have all (x : ker bottom) : x = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact ⟨fun x y _ => (firstZero x).trans (firstZero y).symm,
      fun y => ⟨0,(map_zero _).trans (all y).symm⟩⟩
  · constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro c hc
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change (mk (red 3 y) : ZMod 3 ⧸ range bottom) = 0 at hc
      obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      rw [Submodule.Quotient.mk_eq_zero,integerRow.2.1]
      exact hz.symm
    · intro c
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨y,rfl⟩ := integerRow.2.2 z
      exact ⟨mk y,rfl⟩

theorem impossible (g : ZMod 3 →ₗ[ℤ] ℤ) : g 1 = 0 ∧ red 3 (g 1) ≠ 1 := by
  have h : (3 : ℤ) • g 1 = 0 := by
    rw [← map_smul,show (3 : ℤ) • (1 : ZMod 3) = 0 by decide,map_zero]
  rw [zsmul_eq_mul] at h
  have h0 := (mul_eq_zero.mp h).resolve_left (by decide)
  exact ⟨h0, by rw [h0,map_zero]; exact zero_ne_one⟩

theorem project : Quasi projection ∧ ¬ UpTo projection ∧ ¬ Strict projection := by
  have fail : ¬ UpTo projection := by
    rintro ⟨g,_,k,_,h⟩
    have e : (1 : ZMod 3) - red 3 (g.high 1) = 0 := h 1
    exact (impossible g.high).2 (sub_eq_zero.mp e).symm
  exact ⟨projected,fail,mt (implications projection).1 fail⟩

theorem undo :
    (∀ {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
      {a : A →ₗ[ℤ] B} {b : C →ₗ[ℤ] D} (f : Square a b),
        (Strict f → UpTo f) ∧ (UpTo f → Quasi f)) ∧
    (¬ Strict blank ∧ UpTo blank ∧ Quasi blank) ∧
    (Quasi projection ∧ ¬ UpTo projection ∧ ¬ Strict projection) :=
  ⟨fun f => implications f,erase,project⟩


theorem reaches (n : ℤ) : (∃ x, upper bridge x = mk n) ↔ (2 : ℤ) ∣ n := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨k,hk⟩ := (Submodule.Quotient.eq _).mp
      (show (mk (2*y) : ℤ ⧸ range (times 6)) = mk n from h)
    change 6*k = 2*y - n at hk
    exact ⟨y-3*k,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨mk k,rfl⟩

theorem marks :
    ((List.range 3).map (fun n => (2 : ℤ)*n) = [0,2,4] ∧
      (∀ n : ℤ, (∃ x, upper bridge x = mk n) ↔ (2 : ℤ) ∣ n) ∧
      (∀ x : ker (times 3), x = 0)) ∧
    ((∀ x, enter bridge x = (-3*x,x)) ∧ (∀ y z, leave bridge (y,z) = 2*y + 6*z) ∧
      (leave bridge).comp (enter bridge) = 0) ∧
    (wrong 1 = (3,1) ∧ leave bridge (wrong 1) = 12 ∧ (leave bridge).comp wrong ≠ 0) ∧
    ((∀ x : ker (enter bridge), x = 0) ∧ (∀ x : Middle, x = 0) ∧
      (∀ t, t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t) ∧
      (∃ e : (ℤ ⧸ range (leave bridge)) ≃ₗ[ℤ] ZMod 2, ∀ t : ℤ, e (mk t) = t) ∧
      (mk 1 : ℤ ⧸ range (leave bridge)) ≠ 0) ∧
    (Function.Injective (fun c : ℤ => ((0 : ℤ),c)) ∧
      (∀ p : ℤ × ℤ, p.1 = 0 ↔ ∃ c : ℤ, p = (0,c)) ∧
      Function.Surjective (@Prod.fst ℤ ℤ) ∧
      (∀ c, leave bridge (0,c) = times 6 c) ∧
      (∀ x, (enter bridge x).1 = -(times 3 x)) ∧
      ker (-(times 3)) = ker (times 3) ∧ range (-(times 3)) = range (times 3)) ∧
    ((∀ x : ker (times 3), enter bridge x = (0, (x : ℤ))) ∧
      (∀ y z : ℤ, (mk (leave bridge (y,z)) : ℤ ⧸ range (times 6)) =
        upper bridge (mk y)) ∧
      (∀ y : ℤ, upper bridge (mk y) = mk (2*y)) ∧
      upper bridge (mk 1) ≠ mk (-2) ∧ (∀ c, upper bridge c ≠ mk 1) ∧
      ¬ Quasi bridge) :=
  ⟨⟨by decide,reaches,firstZero⟩,fold,slip,parity,row bridge,connect.2⟩

end Arche.Cone
