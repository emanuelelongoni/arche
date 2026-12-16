import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-! Two integer counters and an account transfer, following Aluffi III §7.
The two neighbouring arrows are all the data used at the middle term. -/

namespace Arche.Balance

open LinearMap (ker range)
open Submodule.Quotient (mk)

section
variable {R U V W : Type*} [Ring R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (a : U →ₗ[R] V) (b : V →ₗ[R] W)

theorem test : b.comp a = 0 ↔ range a ≤ ker b := by
  constructor
  · rintro e _ ⟨u, rfl⟩
    exact LinearMap.congr_fun e u
  · intro inside
    exact LinearMap.ext fun u => inside (show a u ∈ range a from ⟨u, rfl⟩)

variable (e : b.comp a = 0)

/-- Only after the inclusion is available can we change the codomain. -/
def boundaries : Submodule R (ker b) :=
  range (a.codRestrict (ker b) fun u => (test a b).mp e ⟨u, rfl⟩)

theorem memBoundaries (x : ker b) : x ∈ boundaries a b e ↔ (x : V) ∈ range a := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Subtype.ext hu⟩

theorem sameClass (x y : ker b) :
    (mk x : ker b ⧸ boundaries a b e) = mk y ↔ x.val - y.val ∈ range a :=
  (Submodule.Quotient.eq _).trans (memBoundaries a b e (x - y))

theorem zeroClass (x : ker b) :
    (mk x : ker b ⧸ boundaries a b e) = 0 ↔ (x : V) ∈ range a :=
  (Submodule.Quotient.mk_eq_zero _).trans (memBoundaries a b e x)

theorem vanishing : (∀ c : ker b ⧸ boundaries a b e, c = 0) ↔ range a = ker b := by
  constructor
  · intro allZero
    refine le_antisymm ((test a b).mp e) ?_
    intro x hx
    exact (zeroClass a b e ⟨x, hx⟩).mp (allZero _)
  · intro exactAt c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (zeroClass a b e x).mpr (exactAt.symm ▸ x.property)

end

/-- A signed number of clicks, the lamp test, and the altered knob. -/
def f : ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun n := (2*n, 2*n)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm r]

def g : ℤ × ℤ →ₗ[ℤ] ℤ where
  toFun v := v.1 - v.2
  map_add' v w := by simp; ring
  map_smul' r v := by simp [mul_sub]

def h : ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun n := (2*n, n)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm r]

theorem lit (x y : ℤ) : (x,y) ∈ ker g ↔ x = y := sub_eq_zero

theorem reached (x y : ℤ) :
    (x,y) ∈ range f ↔ ∃ k : ℤ, (x,y) = (2*k,2*k) := by
  constructor <;> rintro ⟨k, e⟩ <;> exact ⟨k, e.symm⟩

theorem still : g.comp f = 0 := LinearMap.ext fun n => sub_self (2*n)

theorem missed (n x y : ℤ) :
    ((x,y) ∈ ker g ↔ x = y) ∧
    ((x,y) ∈ range f ↔ ∃ k : ℤ, (x,y) = (2*k,2*k)) ∧
    g ((x,y) + f n) = g (x,y) ∧ g.comp f = 0 ∧ range f < ker g ∧
    (1,1) ∈ ker g ∧ (1,1) ∉ range f := by
  have preserve : g ((x,y) + f n) = g (x,y) := by
    rw [map_add, show g (f n) = 0 from LinearMap.congr_fun still n, add_zero]
  have ok := (lit 1 1).mpr rfl
  have no : (1,1) ∉ range f := by
    intro hit
    obtain ⟨k, e⟩ := (reached 1 1).mp hit
    have : 1 = 2*k := congrArg Prod.fst e
    omega
  exact ⟨lit x y, reached x y, preserve, still,
    ⟨(test f g).mp still, fun back => no (back ok)⟩, ok, no⟩

theorem changed (n : ℤ) : g (h n) = n ∧ (2,1) ∈ range h ∧ (2,1) ∉ ker g ∧
    g.comp h ≠ 0 ∧ ¬ range h ≤ ker g := by
  have reading (k : ℤ) : g (h k) = k := by change 2*k - k = k; ring
  have one : (2,1) ∈ range h := ⟨1, rfl⟩
  have outside : (2,1) ∉ ker g := by
    change g (h 1) ≠ 0
    rw [reading]
    exact one_ne_zero
  have fails : ¬ range h ≤ ker g := fun incl => outside (incl one)
  exact ⟨reading n, one, outside, fun e => fails ((test h g).mp e), fails⟩

abbrev H := (ker g) ⧸ boundaries f g still

def pair (t : ℤ) : ker g := ⟨(t,t), (lit t t).mpr rfl⟩
def recordOf (t : ℤ) : H := mk (pair t)

theorem labels (t s : ℤ) :
    (recordOf t = recordOf s ↔ ∃ n : ℤ, t - s = 2*n) ∧
    (recordOf t = recordOf s ↔ (t : ZMod 2) = s) := by
  have turns : recordOf t = recordOf s ↔ ∃ n : ℤ, t - s = 2*n := by
    refine (sameClass f g still (pair t) (pair s)).trans ?_
    change (t - s,t - s) ∈ range f ↔ _
    rw [reached]
    simp
  refine ⟨turns, turns.trans ?_⟩
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub s t 2).symm.trans eq_comm

theorem everyLit (v : ker g) : ∃ t, v = pair t := by
  obtain ⟨⟨x,y⟩, hxy⟩ := v
  obtain rfl := (lit x y).mp hxy
  exact ⟨x, rfl⟩

/-- Agreement of labels follows from agreement of classes. -/
def label : H → ZMod 2 :=
  Quotient.lift (fun v : ker g => (v.val.1 : ZMod 2)) (by
    intro x y same
    have e : (mk x : H) = mk y := Quotient.sound same
    obtain ⟨t, rfl⟩ := everyLit x
    obtain ⟨s, rfl⟩ := everyLit y
    exact (labels t s).2.mp e)

theorem everyRecord (c : H) : ∃ t, c = recordOf t := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨t, rfl⟩ := everyLit v
  exact ⟨t, rfl⟩

theorem parity : (∃ e : H ≃+ ZMod 2, (∀ t, e (recordOf t) = t) ∧
    (∀ t s, e (recordOf t + recordOf s) = (t : ZMod 2) + s)) ∧ recordOf 1 ≠ 0 := by
  have unique : Function.Injective label := by
    intro x y
    obtain ⟨t, rfl⟩ := everyRecord x
    obtain ⟨s, rfl⟩ := everyRecord y
    exact (labels t s).2.mpr
  have all : Function.Surjective label := by
    intro r
    refine ⟨recordOf r.val, ?_⟩
    change ((r.val : ℤ) : ZMod 2) = r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have adds (t s : ℤ) : label (recordOf t + recordOf s) = (t : ZMod 2) + s :=
    Int.cast_add t s
  let L : H →+ ZMod 2 :=
    { toFun := label
      map_zero' := Int.cast_zero
      map_add' := by
        intro x y
        obtain ⟨t, rfl⟩ := everyRecord x
        obtain ⟨s, rfl⟩ := everyRecord y
        exact adds t s }
  refine ⟨⟨AddEquiv.ofBijective L ⟨unique, all⟩, fun _ => rfl, adds⟩, ?_⟩
  intro lost
  have one : L (recordOf 1) = 1 := Int.cast_one
  rw [lost, map_zero] at one
  exact one_ne_zero one.symm

theorem turn (s t n : ℤ) : (s,s) + f n = (t,t) ↔ t - s = 2*n := by
  change (s + 2*n, s + 2*n) = (t,t) ↔ _
  simp only [Prod.mk.injEq, and_self]
  omega

theorem fromHome (t n : ℤ) : f n = (t,t) ↔ 2*n = t := by
  change (2*n, 2*n) = (t,t) ↔ _
  simp

/-- Practice. The first entry recovers the signed transfer. -/
def p : ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun n := (n,-n)
  map_add' x y := by simp [add_comm]
  map_smul' r x := by simp

def q : ℤ × ℤ →ₗ[ℤ] ℤ where
  toFun v := v.1 + v.2
  map_add' v w := by simp; ring
  map_smul' r v := by simp [mul_add]

theorem balanced : q.comp p = 0 := LinearMap.ext fun n => add_neg_cancel n

theorem negative (x y : ℤ) : (x,y) ∈ ker q ↔ y = -x := by
  change x + y = 0 ↔ _
  omega

theorem recover (x y : ℤ) (ok : (x,y) ∈ ker q) : p x = (x,y) :=
  Prod.ext rfl ((negative x y).mp ok).symm

theorem transfer (x y : ℤ) :
    q.comp p = 0 ∧ ((x,y) ∈ ker q ↔ y = -x) ∧
    ((x,y) ∈ ker q → p x = (x,y)) ∧ range p = ker q ∧
    (∀ c : ker q ⧸ boundaries p q balanced, c = 0) := by
  have inside := (test p q).mp balanced
  have back : ker q ≤ range p := by
    rintro ⟨a,b⟩ ok
    exact ⟨a, recover a b ok⟩
  have equality := le_antisymm inside back
  exact ⟨balanced, negative x y, recover x y, equality,
    (vanishing p q balanced).mpr equality⟩

/-- Any adjacent pair involving a zero arrow causes no further condition. -/
theorem tails {R U V W : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a : U →ₗ[R] V) (b : V →ₗ[R] W) :
    b.comp (0 : U →ₗ[R] V) = 0 ∧ (0 : V →ₗ[R] W).comp a = 0 :=
  ⟨LinearMap.ext fun _ => map_zero b, rfl⟩

/-- All conclusions of the intact challenge, including the changed arrow. -/
theorem counters (n x y t s : ℤ) :
    ((x,y) ∈ ker g ↔ x = y) ∧ ((x,y) ∈ range f ↔ ∃ k : ℤ, (x,y) = (2*k,2*k)) ∧
    g ((x,y) + f n) = g (x,y) ∧ g.comp f = 0 ∧ range f < ker g ∧
    (1,1) ∈ ker g ∧ (1,1) ∉ range f ∧
    ((s,s) + f n = (t,t) ↔ t - s = 2*n) ∧
    (recordOf t = recordOf s ↔ ∃ k : ℤ, t - s = 2*k) ∧
    (recordOf t = recordOf s ↔ (t : ZMod 2) = s) ∧
    (∃ e : H ≃+ ZMod 2, (∀ a, e (recordOf a) = a) ∧
      (∀ a b, e (recordOf a + recordOf b) = (a : ZMod 2) + b)) ∧
    recordOf 1 ≠ 0 ∧ g (h n) = n ∧ (2,1) ∈ range h ∧ (2,1) ∉ ker g ∧
    g.comp h ≠ 0 ∧ ¬ range h ≤ ker g := by
  obtain ⟨K, B, stays, composite, strict, good, missing⟩ := missed n x y
  obtain ⟨steps, same⟩ := labels t s
  obtain ⟨iso, survives⟩ := parity
  exact ⟨K, B, stays, composite, strict, good, missing, turn s t n, steps, same,
    iso, survives, changed n⟩

end Arche.Balance
