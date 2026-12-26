import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The group on `A × W` made from a biadditive map `β : A × A → W`, its commutators, its centre and
its derived subgroup. A biadditive map is given as `β : A →+ A →+ W`. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.GroupFromBilinearMap

open Subgroup CommutatorSubgroupBasics
open scoped commutatorElement

/-- The set `A × W`, which will carry the product twisted by `β`. -/
@[ext] structure Twisted {A W : Type*} [AddCommGroup A] [AddCommGroup W] (β : A →+ A →+ W) where
  fst : A
  snd : W

namespace Twisted

variable {A W : Type*} [AddCommGroup A] [AddCommGroup W] {β : A →+ A →+ W}

instance : Mul (Twisted β) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd + β x.fst y.fst⟩⟩
instance : One (Twisted β) := ⟨⟨0, 0⟩⟩
instance : Inv (Twisted β) := ⟨fun x => ⟨-x.fst, -x.snd + β x.fst x.fst⟩⟩

theorem mk_mul (a a' : A) (w w' : W) :
    (⟨a, w⟩ * ⟨a', w'⟩ : Twisted β) = ⟨a + a', w + w' + β a a'⟩ := rfl
theorem one_eq : (1 : Twisted β) = ⟨0, 0⟩ := rfl
theorem mk_inv (a : A) (w : W) : (⟨a, w⟩ : Twisted β)⁻¹ = ⟨-a, -w + β a a⟩ := rfl

/-- Part 1: the axioms, from biadditivity. -/
instance : Group (Twisted β) where
  mul_assoc := by
    rintro ⟨a, w⟩ ⟨a', w'⟩ ⟨a'', w''⟩
    simp only [mk_mul, map_add, AddMonoidHom.add_apply, Twisted.mk.injEq]
    exact ⟨add_assoc _ _ _, by abel⟩
  one_mul := by
    rintro ⟨a, w⟩
    simp [one_eq, mk_mul]
  mul_one := by
    rintro ⟨a, w⟩
    simp [one_eq, mk_mul]
  inv_mul_cancel := by
    rintro ⟨a, w⟩
    simp [one_eq, mk_mul, mk_inv]

/-- Two elements with the same first coordinate differ by an element of `0 × W`. -/
theorem inv_mul_same (s : A) (t t' : W) :
    (⟨s, t⟩ : Twisted β)⁻¹ * ⟨s, t'⟩ = ⟨0, t' - t⟩ := by
  rw [mk_inv, mk_mul]
  ext
  · simp
  · simp only [map_neg, AddMonoidHom.neg_apply]
    abel

/-- Part 2: `[g, h] = (hg)⁻¹(gh)`. -/
theorem rcomm_mk (a a' : A) (w w' : W) :
    rcomm (⟨a, w⟩ : Twisted β) ⟨a', w'⟩ = ⟨0, β a a' - β a' a⟩ := by
  have : rcomm (⟨a, w⟩ : Twisted β) ⟨a', w'⟩ = 
      (⟨a', w'⟩ * ⟨a, w⟩ : Twisted β)⁻¹ * (⟨a, w⟩ * ⟨a', w'⟩ : Twisted β) := by
    simp [rcomm, mul_assoc]
  rw [this, mk_mul a' a, mk_mul a a', add_comm a' a, inv_mul_same]
  exact Twisted.ext rfl (show w + w' + β a a' - (w' + w + β a' a) = β a a' - β a' a by abel)

/-- The formula is the same for the other convention `ghg⁻¹h⁻¹`. -/
theorem commutatorElement_mk (a a' : A) (w w' : W) :
    ⁅(⟨a, w⟩ : Twisted β), (⟨a', w'⟩ : Twisted β)⁆ = ⟨0, β a a' - β a' a⟩ := by
  have := comm_eq (⟨a, w⟩ : Twisted β)⁻¹ ⟨a', w'⟩⁻¹
  rw [inv_inv, inv_inv] at this
  rw [← this, mk_inv, mk_inv, rcomm_mk]
  simp

variable (β) in
/-- The subgroup `0 × W`. -/
def vertical : Subgroup (Twisted β) where
  carrier := {x | x.fst = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.fst + y.fst = 0
    rw [show x.fst = 0 from hx, show y.fst = 0 from hy, add_zero]
  inv_mem' {x} hx := by
    change -x.fst = 0
    rw [show x.fst = 0 from hx, neg_zero]

theorem mem_vertical {x : Twisted β} : x ∈ vertical β ↔ x.fst = 0 := Iff.rfl

theorem vertical_le_center : vertical β ≤ center (Twisted β) := by
  rintro ⟨a, v⟩ (rfl : a = 0)
  refine mem_center_iff.2 ?_
  rintro ⟨a, w⟩
  simp [mk_mul, add_comm]

theorem mem_center_iff' (a : A) (w : W) :
    (⟨a, w⟩ : Twisted β) ∈ center (Twisted β) ↔ ∀ a', β a a' = β a' a := by
  have key (a' : A) (w' : W) :
      Commute (⟨a, w⟩ : Twisted β) ⟨a', w'⟩ ↔ β a a' = β a' a := by
    rw [← comm_eq_one_iff, rcomm_mk, one_eq, Twisted.mk.injEq, sub_eq_zero]
    simp
  rw [mem_center_iff]
  exact ⟨fun h a' => (key a' 0).1 (h ⟨a', 0⟩).symm, fun h y => ((key y.fst y.snd).2 (h _)).symm⟩

theorem commutator_eq : _root_.commutator (Twisted β) =
    Subgroup.closure {x | ∃ a a' : A, x = (⟨0, β a a' - β a' a⟩ : Twisted β)} := by
  rw [_root_.commutator_def, CommutatorSubgroupBasics.commutator_eq_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨g, -, h, -, rfl⟩
    exact ⟨g.fst, h.fst, rcomm_mk _ _ _ _⟩
  · rintro ⟨a, a', rfl⟩
    exact ⟨⟨a, 0⟩, mem_top _, ⟨a', 0⟩, mem_top _, rcomm_mk _ _ _ _⟩

theorem commutator_le_vertical : _root_.commutator (Twisted β) ≤ vertical β := by
  rw [commutator_eq, closure_le]
  rintro _ ⟨a, a', rfl⟩
  exact mem_vertical.2 rfl

theorem class_le_two : Group.IsNilpotent (Twisted β) ∧ Group.nilpotencyClass (Twisted β) ≤ 2 := by
  have h : (⊤ : Subgroup (Twisted β)).lowerCentralSeries 2 = ⊥ := by
    have one : (⊤ : Subgroup (Twisted β)).lowerCentralSeries 1 = _root_.commutator (Twisted β) := by
      simp [lowerCentralSeries_succ, _root_.commutator_def]
    rw [lowerCentralSeries_succ, one, eq_bot_iff, commutator_le]
    intro x hx y _
    refine mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 ?_)
    exact (mem_center_iff.1 (vertical_le_center (commutator_le_vertical hx)) y).symm
  have hn : Group.IsNilpotent (Twisted β) := nilpotent_iff_lowerCentralSeries.2 ⟨2, h⟩
  exact ⟨hn, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h⟩

end Twisted

open Twisted

/-- The biadditive map `((u, v), (u', v')) ↦ b(u, v')` on `U × V`. -/
def corner {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (b : U →+ V →+ W) :
    (U × V) →+ (U × V) →+ W :=
  ((AddMonoidHom.compHom).flip (AddMonoidHom.snd U V)).comp (b.comp (AddMonoidHom.fst U V))

theorem corner_apply {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (b : U →+ V →+ W) (x y : U × V) : corner b x y = b x.1 y.2 := rfl

/-- The matrix with rows `(1, u, w)`, `(0, 1, v)`, `(0, 0, 1)`. -/
def heisenbergMatrix {R : Type*} [Ring R] (x : Twisted (corner (AddMonoidHom.mul (R := R)))) :
    Matrix (Fin 3) (Fin 3) R :=
  !![1, x.fst.1, x.snd; 0, 1, x.fst.2; 0, 0, 1]

/-- grp.nilpotent.generalised-heisenberg.proof-check-the-axioms.
The three parts of the theorem, the case `U × V × W`, and the Heisenberg group over a ring. -/
theorem checkTheAxioms :
    (∀ (A W : Type*) [AddCommGroup A] [AddCommGroup W] (β : A →+ A →+ W),
      -- 1. the group
      ((∀ (a a' : A) (w w' : W),
          (⟨a, w⟩ * ⟨a', w'⟩ : Twisted β) = ⟨a + a', w + w' + β a a'⟩) ∧
        (1 : Twisted β) = ⟨0, 0⟩ ∧
        ∀ (a : A) (w : W), (⟨a, w⟩ : Twisted β)⁻¹ = ⟨-a, -w + β a a⟩) ∧
      -- 2. commutators `g⁻¹h⁻¹gh`; the value is the same for `ghg⁻¹h⁻¹`
      (∀ (a a' : A) (w w' : W),
        rcomm (⟨a, w⟩ : Twisted β) ⟨a', w'⟩ = ⟨0, β a a' - β a' a⟩ ∧
        ⁅(⟨a, w⟩ : Twisted β), (⟨a', w'⟩ : Twisted β)⁆ = ⟨0, β a a' - β a' a⟩) ∧
      -- 3. `0 × W` is central and contains `G'`; the class, the centre and `G'`
      (∃ V : Subgroup (Twisted β), (∀ x, x ∈ V ↔ x.fst = 0) ∧
        V ≤ center (Twisted β) ∧ _root_.commutator (Twisted β) ≤ V) ∧
      (Group.IsNilpotent (Twisted β) ∧ Group.nilpotencyClass (Twisted β) ≤ 2) ∧
      (∀ (a : A) (w : W),
        (⟨a, w⟩ : Twisted β) ∈ center (Twisted β) ↔ ∀ a', β a a' = β a' a) ∧
      _root_.commutator (Twisted β) =
        Subgroup.closure {x | ∃ a a' : A, x = (⟨0, β a a' - β a' a⟩ : Twisted β)}) ∧
    -- the case `U × V × W`
    (∀ (U V W : Type*) [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (b : U →+ V →+ W)
      (u u' : U) (v v' : V) (w w' : W),
      (⟨(u, v), w⟩ * ⟨(u', v'), w'⟩ : Twisted (corner b)) =
          ⟨(u + u', v + v'), w + w' + b u v'⟩ ∧
        rcomm (⟨(u, v), w⟩ : Twisted (corner b)) ⟨(u', v'), w'⟩ =
          ⟨(0, 0), b u v' - b u' v⟩) ∧
    -- the Heisenberg group over a ring
    ∀ (R : Type*) [Ring R], Function.Injective (heisenbergMatrix (R := R)) ∧
      heisenbergMatrix (R := R) 1 = 1 ∧
      ∀ x y, heisenbergMatrix (R := R) (x * y) = heisenbergMatrix x * heisenbergMatrix y := by
  refine ⟨fun A W _ _ β => ⟨⟨mk_mul, one_eq, mk_inv⟩,
    fun a a' w w' => ⟨rcomm_mk a a' w w', commutatorElement_mk a a' w w'⟩,
    ⟨vertical β, fun _ => mem_vertical, vertical_le_center, commutator_le_vertical⟩,
    class_le_two, mem_center_iff', commutator_eq⟩,
    fun U V W _ _ _ b u u' v v' w w' => ⟨rfl, rcomm_mk _ _ _ _⟩, fun R _ => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩ h
    have h₁ : u = u' := congrFun (congrFun h 0) 1
    have h₂ : w = w' := congrFun (congrFun h 0) 2
    have h₃ : v = v' := congrFun (congrFun h 1) 2
    rw [h₁, h₂, h₃]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heisenbergMatrix, mk_mul, corner_apply, Matrix.mul_apply, Fin.sum_univ_three,
        add_comm, add_assoc]

end Arche.Lessons.Nilpotent.GroupFromBilinearMap
