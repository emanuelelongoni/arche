import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Continuous multiplication does not make inverses continuous (`cat.looks.false-one-place`).
The counterexample is the real line in which the intervals `[x, x + ε)` are the neighbourhoods. -/

namespace Arche.Lessons.Next.N6Looks.OnePlace

open Set

/-- The set `ℝ`, with addition written as a multiplication, so that it is a `Group`. -/
def Line : Type := Multiplicative ℝ

instance : Group Line := inferInstanceAs (Group (Multiplicative ℝ))

/-- The real number `x` as a point of the line. -/
def pt (x : ℝ) : Line := Multiplicative.ofAdd x

/-- The point as a real number. -/
def num (x : Line) : ℝ := Multiplicative.toAdd x

theorem num_mul (x y : Line) : num (x * y) = num x + num y := rfl
theorem num_inv (x : Line) : num x⁻¹ = -num x := rfl

/-- The interval `[x, x + ε)`. -/
def right (x : Line) (ε : ℝ) : Set Line := {y | num x ≤ num y ∧ num y < num x + ε}

/-- A set `U` is open if for each `x ∈ U` there is an `ε > 0` with `[x, x + ε) ⊆ U`. -/
instance : TopologicalSpace Line where
  IsOpen U := ∀ x ∈ U, ∃ ε > 0, right x ε ⊆ U
  isOpen_univ _ _ := ⟨1, one_pos, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨a, ha, hU⟩ := hU x hx.1
    obtain ⟨b, hb, hV⟩ := hV x hx.2
    refine ⟨min a b, lt_min ha hb, fun y hy => ⟨hU ⟨hy.1, ?_⟩, hV ⟨hy.1, ?_⟩⟩⟩
    · linarith [hy.2, min_le_left a b]
    · linarith [hy.2, min_le_right a b]
  isOpen_sUnion C hC x hx := by
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨ε, hε, h⟩ := hC U hU x hxU
    exact ⟨ε, hε, h.trans (subset_sUnion_of_mem hU)⟩

theorem isOpen_line {U : Set Line} : IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, right x ε ⊆ U := Iff.rfl

theorem right_open (x : Line) (ε : ℝ) : IsOpen (right x ε) := fun y hy =>
  ⟨num x + ε - num y, by linarith [hy.2], fun z hz =>
    ⟨hy.1.trans hz.1, by linarith [hz.2]⟩⟩

/-- Step 1. Addition is continuous: `[x, x + ε/2) × [y, y + ε/2)` is sent into `[x+y, x+y+ε)`. -/
theorem add_continuous : Continuous fun p : Line × Line => p.1 * p.2 := by
  refine continuous_def.2 fun U hU => isOpen_prod_iff.2 fun x y hxy => ?_
  obtain ⟨ε, hε, h⟩ := isOpen_line.1 hU (x * y) hxy
  refine ⟨right x (ε / 2), right y (ε / 2), right_open _ _, right_open _ _,
    ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, fun p hp => h ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  constructor <;> rw [num_mul, num_mul] <;> linarith

/-- Step 2. The change of sign is not continuous: the inverse image of `[0, 1)` is `(-1, 0]`, which
contains `0` and no interval `[0, ε)`. -/
theorem neg_not_continuous : ¬ Continuous fun x : Line => x⁻¹ := by
  intro hc
  have hpre : (fun x : Line => x⁻¹) ⁻¹' right (pt 0) 1 = {x | -1 < num x ∧ num x ≤ 0} := by
    ext x
    change 0 ≤ -num x ∧ -num x < 0 + 1 ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have ho := (right_open (pt 0) 1).preimage hc
  rw [hpre] at ho
  obtain ⟨ε, hε, h⟩ := isOpen_line.1 ho (pt 0) ⟨by change (-1 : ℝ) < 0; norm_num, le_rfl⟩
  have hin : pt (ε / 2) ∈ right (pt 0) ε :=
    ⟨by change (0 : ℝ) ≤ ε / 2; linarith, by change ε / 2 < 0 + ε; linarith⟩
  have : ε / 2 ≤ 0 := (h hin).2
  linarith

/-- The remark: the identity of the line, as an arrow from it to itself, has no inverse among the
continuous maps, because the inverse would be the change of sign. -/
theorem identity_has_no_inverse : ¬ ∃ h : C(Line, Line), ∀ x, x * h x = 1 := by
  rintro ⟨h, hh⟩
  refine neg_not_continuous ?_
  have : (fun x : Line => x⁻¹) = h := funext fun x => inv_eq_of_mul_eq_one_right (hh x)
  exact this ▸ h.continuous

/-- `cat.looks.false-one-place.witness`. On the line whose open sets are described first, addition
is continuous and the change of sign is not. The identity of the line has no inverse among the
continuous maps. So the refuted claim, stated last, is false. -/
theorem witness :
    (∀ U : Set Line, IsOpen U ↔
      ∀ x ∈ U, ∃ ε > 0, {y | num x ≤ num y ∧ num y < num x + ε} ⊆ U) ∧
    (Function.Bijective num ∧ ∀ x y : Line, num (x * y) = num x + num y) ∧
    (Continuous fun p : Line × Line => p.1 * p.2) ∧
    (¬ Continuous fun x : Line => x⁻¹) ∧
    (¬ ∃ h : C(Line, Line), ∀ x, x * h x = 1) ∧
    ¬ ∀ (M : Type) [TopologicalSpace M] [Group M],
      (Continuous fun p : M × M => p.1 * p.2) → Continuous fun x : M => x⁻¹ :=
  ⟨fun _ => isOpen_line, ⟨Function.bijective_id, num_mul⟩, add_continuous, neg_not_continuous,
    identity_has_no_inverse, fun h => neg_not_continuous (h Line add_continuous)⟩

end Arche.Lessons.Next.N6Looks.OnePlace
