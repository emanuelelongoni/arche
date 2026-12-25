import Arche.Lessons.QuadraticIdeals.Integers

set_option autoImplicit false

namespace Arche.Developments.HaveWeFoundAll.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.whole.discriminant.have-we-found-all`, stated in "The size
of a cell".

`√` is the real square root. `IsIntegral ℤ α` says that `α` is an algebraic integer.
`M.relIndex N` is the index of the group `M` in the group `N`, if `M` lies in `N`.
-/

open Arche.Lessons.QuadraticIdeals.Integers (K integers basis)

/-- The group of the numbers `a + b√5` with integers `a, b`. -/
def visible : AddSubgroup ℝ where
  carrier := {z | ∃ a b : ℤ, z = a + b * √5}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

/-- The group of the numbers `a + b (1 + √5)/2` with integers `a, b`. -/
def all : AddSubgroup ℝ where
  carrier := {z | ∃ a b : ℤ, z = a + b * ((1 + √5) / 2)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

theorem sq_five : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `1` and `√5` are independent over the rationals. -/
theorem independent {x y : ℚ} (h : (x : ℝ) + y * √5 = 0) : x = 0 ∧ y = 0 := by
  have irr : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have hy : y = 0 := by
    by_contra hne
    refine irr ⟨-x / y, ?_⟩
    have : (y : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast
    field_simp
    linear_combination -h
  subst hy
  exact ⟨by simpa using h, rfl⟩

/-- The algebraic integers among the numbers `x + y√5`. -/
theorem whole_iff (x y : ℚ) : IsIntegral ℤ ((x : ℝ) + y * √5) ↔
    ∃ a b : ℤ, (x : ℝ) + y * √5 = a + b * ((1 + √5) / 2) := by
  have hu : √(5 : ℝ) * √5 = ((5 : ℤ) : ℚ) • (1 : ℝ) + (0 : ℚ) • √5 := by
    simp [Algebra.smul_def]
  let f : K 5 →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨√5, hu⟩
  have hf (x y : ℚ) : f ⟨x, y⟩ = x + y * √5 := by
    simp [f, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    rw [hf] at h
    obtain ⟨rfl, rfl⟩ := independent h
    rfl
  have sf : Squarefree (5 : ℤ) := (by norm_num : Prime (5 : ℤ)).squarefree
  have h := integers 5 (by norm_num) sf x y
  have hw : IsIntegral ℤ (f ⟨x, y⟩) ↔ IsIntegral ℤ (⟨x, y⟩ : K 5) :=
    isIntegral_algHom_iff (f.restrictScalars ℤ) inj
  rw [← hf, hw, h.1.trans h.2.1, basis, ite_eq_left (by norm_num), hf]
  refine exists_congr fun a => exists_congr fun b => ⟨?_, fun e => ?_⟩
  · rintro ⟨rfl, rfl⟩
    push_cast; ring
  · have := independent (x := x - (a + b / 2)) (y := y - b / 2) (by
      push_cast; linear_combination e)
    exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

/-- A number `a + b (1 + √5)/2` with integers `a, b` is visible exactly if `b` is even. -/
theorem visible_iff (a b : ℤ) : (a : ℝ) + b * ((1 + √5) / 2) ∈ visible ↔ Even b := by
  constructor
  · rintro ⟨c, d, h⟩
    have := (independent (x := a + b / 2 - c) (y := b / 2 - d) (by
      push_cast; linear_combination h)).2
    have : (b : ℚ) = d + d := by linarith
    exact ⟨d, by exact_mod_cast this⟩
  · rintro ⟨d, rfl⟩
    exact ⟨a + d, d, by push_cast; ring⟩

/-- The claim `m2`. -/
theorem certificate :
    -- the two determinants, and their squares
    (!![1, √5; 1, -√5] : Matrix _ _ ℝ).det = -2 * √5 ∧
    (!![1, (1 + √5) / 2; 1, (1 - √5) / 2] : Matrix _ _ ℝ).det = -√5 ∧
    (-2 * √5) ^ 2 = 20 ∧ (-√5) ^ 2 = 5 ∧
    -- for rational `x, y` the number `x + y√5` is an algebraic integer if and only if it is
    -- `a + b (1 + √5)/2` with integers `a, b`
    (∀ x y : ℚ, IsIntegral ℤ ((x : ℝ) + y * √5) ↔
      ∃ a b : ℤ, (x : ℝ) + y * √5 = a + b * ((1 + √5) / 2)) ∧
    -- the numbers `a + b√5` with integers `a, b` lie in this group and have the index 2 in it
    visible ≤ all ∧ visible.relIndex all = 2 ∧
    -- if `f ≥ 2` is an integer, then `5/f²` is not an integer
    (∀ f : ℤ, 2 ≤ f → ¬ ∃ z : ℤ, (5 : ℚ) / f ^ 2 = z) := by
  refine ⟨?_, ?_, ?_, ?_, whole_iff, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; ring
  · rw [Matrix.det_fin_two_of]; ring
  · linear_combination 4 * sq_five
  · linear_combination sq_five
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨a - b, 2 * b, by push_cast; ring⟩
  · rw [AddSubgroup.relIndex_eq_two_iff]
    refine ⟨(1 + √5) / 2, ⟨0, 1, by simp⟩, ?_⟩
    rintro _ ⟨a, b, rfl⟩
    have e : (a : ℝ) + b * ((1 + √5) / 2) + (1 + √5) / 2 =
        a + (b + 1 : ℤ) * ((1 + √5) / 2) := by push_cast; ring
    rw [e, visible_iff, visible_iff, xor_iff_iff_not, Int.even_add_one]
  · rintro f hf ⟨z, hz⟩
    have : (f : ℚ) ≠ 0 := by exact_mod_cast (by omega : f ≠ 0)
    rw [div_eq_iff (pow_ne_zero 2 this)] at hz
    have hz : 5 = z * f ^ 2 := by exact_mod_cast hz
    have hz0 : 0 < z := by
      by_contra h
      nlinarith [mul_nonneg (by omega : 0 ≤ -z) (sq_nonneg f)]
    have hf2 : f ≤ 2 := by nlinarith [mul_nonneg (by omega : 0 ≤ z - 1) (sq_nonneg f)]
    obtain rfl : f = 2 := by omega
    omega

end Arche.Developments.HaveWeFoundAll.Claim2
