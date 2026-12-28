import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Which solutions come from above (`x.mod.lost.fixed-points`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.FixedPoints

open Function
open scoped ComplexConjugate

/-! ### Step 1 -/

/-- `ℤ → ℤ`, `x ↦ 4x`. -/
def four : ℤ →+ ℤ := AddMonoidHom.mulLeft 4

/-- `ℤ → ℤ/4`. -/
def mod4 : ℤ →+ ZMod 4 := Int.castAddHom (ZMod 4)

theorem exactA : Injective four ∧ Exact four mod4 ∧ Surjective mod4 := by
  refine ⟨fun a b h => ?_, fun y => ?_, ZMod.intCast_surjective⟩
  · have : 4 * a = 4 * b := h
    omega
  · change (y : ZMod 4) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

theorem six_int (x : ℤ) : 6 • x = 0 ↔ x = 0 := by simp

/-- In `ℤ/4` the equation `6x = 0` says `2x = 0`. -/
theorem six_mod (y : ZMod 4) : (6 • y = 0 ↔ 2 • y = 0) ∧ (6 • y = 0 ↔ y = 0 ∨ y = 2) := by
  revert y
  decide

theorem comeA (y : ZMod 4) : (∃ x : ℤ, 6 • x = 0 ∧ mod4 x = y) ↔ y = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(six_int x).mp hx, map_zero]
  · rintro rfl
    exact ⟨0, by simp, map_zero _⟩

/-! ### Step 2 -/

/-- `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def incl : ZMod 2 →+ ZMod 4 where
  toFun := ![0, 2]
  map_zero' := rfl
  map_add' := by decide

/-- `ℤ/4 → ℤ/2`, `1 ↦ 1`. -/
def proj : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem exactB : Injective incl ∧ Exact incl proj ∧ Surjective proj := by
  refine ⟨by decide, ?_, by decide⟩
  unfold Function.Exact
  decide

theorem two_first (x : ZMod 2) : 2 • x = 0 := by
  revert x
  decide

theorem two_middle (y : ZMod 4) : 2 • y = 0 ↔ y = 0 ∨ y = 2 := by
  revert y
  decide

/-- Both solutions of the middle go to `0`; so only `0` is reached. -/
theorem comeB (z : ZMod 2) : (∃ y : ZMod 4, 2 • y = 0 ∧ proj y = z) ↔ z = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (two_middle y).mp hy with rfl | rfl <;> decide
  · rintro rfl
    exact ⟨0, by simp, map_zero _⟩

/-- The identity cannot be extended along `ℤ/2 → ℤ/4`: `1 = v(2) = 2 v(1) = 0`. -/
theorem no_extension : ¬ ∃ v : ZMod 4 →+ ZMod 2, ∀ x, v (incl x) = AddMonoidHom.id (ZMod 2) x := by
  rintro ⟨v, hv⟩
  have h1 : v 2 = 1 := hv 1
  have h2 : v 2 = 2 • v 1 := by rw [← map_nsmul]; rfl
  rw [two_first] at h2
  exact absurd (h1.symm.trans h2) (by decide)

/-! ### Step 3 -/

/-- `X^σ`, the elements that `σ` fixes. -/
def fixed {X : Type*} [AddCommGroup X] (σ : X ≃+ X) : AddSubgroup X where
  carrier := {x | σ x = x}
  zero_mem' := map_zero σ
  add_mem' {x y} hx hy := by
    change σ (x + y) = x + y
    rw [map_add, show σ x = x from hx, show σ y = y from hy]
  neg_mem' {x} hx := by
    change σ (-x) = -x
    rw [map_neg, show σ x = x from hx]

/-- The restriction to the fixed elements of a map that commutes with `σ`. -/
def onFixed {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (σ : X ≃+ X) (τ : Y ≃+ Y) (f : X →+ Y)
    (h : ∀ x, f (σ x) = τ (f x)) : fixed σ →+ fixed τ :=
  (f.comp (fixed σ).subtype).codRestrict (fixed τ) fun x =>
    (h x).symm.trans (congrArg f x.2)

theorem fixed_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (σA : A ≃+ A) (σB : B ≃+ B) (σC : C ≃+ C) (f : A →+ B) (g : B →+ C)
    (hf : ∀ a, f (σA a) = σB (f a)) (hg : ∀ b, g (σB b) = σC (g b))
    (inj : Injective f) (ex : Exact f g) :
    Injective (onFixed σA σB f hf) ∧ Exact (onFixed σA σB f hf) (onFixed σB σC g hg) := by
  refine ⟨fun a a' h => Subtype.ext (inj (congrArg Subtype.val h)), fun b => ⟨fun hb => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := (ex b).mp (congrArg Subtype.val hb)
    have : σA a = a := inj (by rw [hf, ha]; exact b.2)
    exact ⟨⟨a, this⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext ((ex _).mpr ⟨a, rfl⟩)

/-- Complex conjugation on `ℂ^*`. -/
noncomputable def conjUnits : ℂˣ ≃* ℂˣ := Units.mapEquiv (starRingAut : ℂ ≃+* ℂ).toMulEquiv

theorem conjUnits_val (z : ℂˣ) : (conjUnits z : ℂ) = conj (z : ℂ) := rfl

/-- `1 → {1, -1} → ℂ^* → ℂ^* → 1` with `z ↦ z²` is exact. -/
theorem squares_exact :
    (∀ z : ℂˣ, z ^ 2 = 1 ↔ z = 1 ∨ z = -1) ∧ ∀ w : ℂˣ, ∃ z : ℂˣ, z ^ 2 = w := by
  refine ⟨fun z => ?_, fun w => ?_⟩
  · rw [Units.ext_iff, Units.ext_iff, Units.ext_iff]
    push_cast
    rw [← sub_eq_zero, show (z : ℂ) ^ 2 - 1 = (z - 1) * (z + 1) by ring, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) (by norm_num : 0 < 2)
    have h0 : z ≠ 0 := by
      rintro rfl
      exact w.ne_zero (by rw [← hz]; norm_num)
    exact ⟨Units.mk0 z h0, Units.ext hz⟩

/-- The fixed elements of `ℂ^*` are the real numbers other than `0`. -/
theorem fixed_real (z : ℂˣ) : conjUnits z = z ↔ ∃ r : ℝ, r ≠ 0 ∧ (z : ℂ) = r := by
  rw [Units.ext_iff, conjUnits_val, Complex.conj_eq_iff_real]
  refine exists_congr fun r => ⟨fun h => ⟨?_, h⟩, And.right⟩
  rintro rfl
  simp at h

/-- The squares of the fixed elements are the positive real numbers. -/
theorem reached (w : ℂˣ) :
    (∃ z : ℂˣ, conjUnits z = z ∧ z ^ 2 = w) ↔ ∃ r : ℝ, 0 < r ∧ (w : ℂ) = r := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, h⟩ := (fixed_real z).mp hz
    exact ⟨r ^ 2, by positivity, by push_cast; rw [h]⟩
  · rintro ⟨r, hr, h⟩
    have hs : (√r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
    refine ⟨Units.mk0 (√r : ℂ) hs, (fixed_real _).mpr ⟨√r, (Real.sqrt_pos.mpr hr).ne', rfl⟩,
      Units.ext ?_⟩
    rw [h]
    push_cast
    rw [Units.val_mk0]
    exact_mod_cast Real.sq_sqrt hr.le

/-- What is lost: the fixed elements that are not reached are the negative real numbers. -/
theorem lost (w : ℂˣ) :
    (conjUnits w = w ∧ ¬ ∃ z : ℂˣ, conjUnits z = z ∧ z ^ 2 = w) ↔
      ∃ r : ℝ, r < 0 ∧ (w : ℂ) = r := by
  rw [reached, fixed_real]
  constructor
  · rintro ⟨⟨r, hr, h⟩, n⟩
    exact ⟨r, lt_of_le_of_ne (not_lt.mp fun p => n ⟨r, p, h⟩) hr, h⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨r, hr.ne, h⟩, fun ⟨s, hs, h'⟩ => ?_⟩
    have : r = s := by exact_mod_cast h.symm.trans h'
    linarith

/-- `i` as an element of `ℂ^*`. -/
noncomputable def i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem at_i : i ^ 2 = -1 ∧ conjUnits i ≠ i ∧ conjUnits i = -i ∧ conjUnits i / i = -1 := by
  have h1 : i ^ 2 = -1 := Units.ext (by simp [i])
  have h3 : conjUnits i = -i := Units.ext (by rw [conjUnits_val]; simp [i])
  refine ⟨h1, fun h => ?_, h3, by rw [h3, neg_div, div_self']⟩
  obtain ⟨r, -, hr⟩ := (fixed_real i).mp h
  have := congrArg Complex.im hr
  simp [i] at this

/-- Certifies `x.mod.lost.fixed-points.solution`: parts (a), (b) and (c). -/
theorem solution :
    -- (a)
    (Injective four ∧ Exact four mod4 ∧ Surjective mod4) ∧
    (∀ x : ℤ, 6 • x = 0 ↔ x = 0) ∧
    (∀ y : ZMod 4, (6 • y = 0 ↔ 2 • y = 0) ∧ (6 • y = 0 ↔ y = 0 ∨ y = 2)) ∧
    (∀ y : ZMod 4, (∃ x : ℤ, 6 • x = 0 ∧ mod4 x = y) ↔ y = 0) ∧
    -- (b)
    (Injective incl ∧ Exact incl proj ∧ Surjective proj) ∧ incl 1 = 2 ∧
    (∀ x : ZMod 2, 2 • x = 0) ∧ (∀ y : ZMod 4, 2 • y = 0 ↔ y = 0 ∨ y = 2) ∧
    (∀ z : ZMod 2, (∃ y : ZMod 4, 2 • y = 0 ∧ proj y = z) ↔ z = 0) ∧
    (¬ ∃ v : ZMod 4 →+ ZMod 2, ∀ x, v (incl x) = AddMonoidHom.id (ZMod 2) x) ∧
    -- (c), for all sequences
    (∀ {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (σA : A ≃+ A) (σB : B ≃+ B) (σC : C ≃+ C) (f : A →+ B) (g : B →+ C)
      (hf : ∀ a, f (σA a) = σB (f a)) (hg : ∀ b, g (σB b) = σC (g b)),
      Injective f → Exact f g → Surjective g →
      Injective (onFixed σA σB f hf) ∧ Exact (onFixed σA σB f hf) (onFixed σB σC g hg)) ∧
    -- (c), for the conjugation
    ((∀ z : ℂˣ, z ^ 2 = 1 ↔ z = 1 ∨ z = -1) ∧ (∀ w : ℂˣ, ∃ z : ℂˣ, z ^ 2 = w) ∧
      (∀ z : ℂˣ, conjUnits (z ^ 2) = conjUnits z ^ 2) ∧ conjUnits 1 = 1 ∧ conjUnits (-1) = -1) ∧
    (∀ z : ℂˣ, conjUnits z = z ↔ ∃ r : ℝ, r ≠ 0 ∧ (z : ℂ) = r) ∧
    (∀ w : ℂˣ, (∃ z : ℂˣ, conjUnits z = z ∧ z ^ 2 = w) ↔ ∃ r : ℝ, 0 < r ∧ (w : ℂ) = r) ∧
    (∀ w : ℂˣ, (conjUnits w = w ∧ ¬ ∃ z : ℂˣ, conjUnits z = z ∧ z ^ 2 = w) ↔
      ∃ r : ℝ, r < 0 ∧ (w : ℂ) = r) ∧
    (i ^ 2 = -1 ∧ conjUnits i ≠ i ∧ conjUnits i = -i ∧ conjUnits i / i = -1) :=
  ⟨exactA, six_int, six_mod, comeA, exactB, rfl, two_first, two_middle, comeB, no_extension,
    fun σA σB σC f g hf hg inj ex _ => fixed_exact σA σB σC f g hf hg inj ex,
    ⟨squares_exact.1, squares_exact.2, fun z => map_pow conjUnits z 2, map_one conjUnits,
      Units.ext (by rw [conjUnits_val]; simp)⟩,
    fixed_real, reached, lost, at_i⟩

end Arche.Lessons.Next.N9Lost.FixedPoints
