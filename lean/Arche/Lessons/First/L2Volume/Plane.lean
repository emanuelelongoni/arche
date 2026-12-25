import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

/-! Two rules determine the area in a plane. The proof uses slides only, and no determinants. -/

namespace Arche.Lessons.First.L2Volume.Plane
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- (a) Stretching either argument by `c` multiplies the value by `c`. -/
def Stretching (D : V → V → K) : Prop :=
  ∀ (v w : V) (c : K), D (c • v) w = c * D v w ∧ D v (c • w) = c * D v w

/-- (b) Adding a multiple of one argument to the other one does not change the value. -/
def Sliding (D : V → V → K) : Prop :=
  ∀ (v w : V) (c : K), D v (w + c • v) = D v w ∧ D (v + c • w) w = D v w

variable {D : V → V → K}

/-- Step 1. If one of the arguments is `0`, the value is `0`. -/
lemma zero_side (ha : Stretching D) (v : V) : D 0 v = 0 ∧ D v 0 = 0 := by
  have h₁ := (ha 0 v 0).1
  have h₂ := (ha v 0 0).2
  rw [zero_smul, zero_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Step 2. If `a ≠ 0`, two slides lead to a rectangle. -/
lemma first_ne (ha : Stretching D) (hb : Sliding D) (e₁ e₂ : V) (a b c d : K) (h0 : a ≠ 0) :
    D (a • e₁ + b • e₂) (c • e₁ + d • e₂) = (a * d - b * c) * D e₁ e₂ := by
  let v := a • e₁ + b • e₂
  let w := c • e₁ + d • e₂
  let h := d - b * c / a
  have slide : w + (-(c / a)) • v = h • e₂ := by
    have first : c + -(c / a) * a = 0 := by field_simp; ring
    calc w + (-(c / a)) • v = (c + -(c / a) * a) • e₁ + (d + -(c / a) * b) • e₂ := by
          simp only [v, w]; module
      _ = h • e₂ := by
          rw [first, zero_smul, zero_add]
          congr 1; simp only [h]; ring
  have one : D v w = h * D v e₂ := by
    rw [← (hb v w (-(c / a))).1, slide, (ha v e₂ h).2]
  have two : D v e₂ = a * D e₁ e₂ := by
    rw [← (hb v e₂ (-b)).2, show v + (-b) • e₂ = a • e₁ by simp only [v]; module, (ha e₁ e₂ a).1]
  have ends : h * a = a * d - b * c := by simp only [h]; field_simp
  change D v w = _
  rw [one, two, ← ends, mul_assoc]

/-- Three slides exchange the two vectors, and the sign changes. -/
lemma exchange (ha : Stretching D) (hb : Sliding D) (e₁ e₂ : V) : D e₂ e₁ = -D e₁ e₂ := by
  calc D e₂ e₁ = D e₂ (e₁ + (1 : K) • e₂) := (hb e₂ e₁ 1).1.symm
    _ = D (e₂ + (-1 : K) • (e₁ + (1 : K) • e₂)) (e₁ + (1 : K) • e₂) := (hb _ _ (-1)).2.symm
    _ = D ((-1 : K) • e₁) (e₁ + (1 : K) • e₂) := by congr 1; module
    _ = D ((-1 : K) • e₁) (e₁ + (1 : K) • e₂ + (1 : K) • ((-1 : K) • e₁)) := (hb _ _ 1).1.symm
    _ = D ((-1 : K) • e₁) e₂ := by congr 1; module
    _ = -D e₁ e₂ := by rw [(ha e₁ e₂ (-1)).1]; ring

/-- Step 3. The case `a = 0`. -/
lemma first_eq (ha : Stretching D) (hb : Sliding D) (e₁ e₂ : V) (b c d : K) :
    D ((0 : K) • e₁ + b • e₂) (c • e₁ + d • e₂) = (0 * d - b * c) * D e₁ e₂ := by
  have slide : D e₂ (c • e₁ + d • e₂) = c * D e₂ e₁ := by
    rw [(hb e₂ (c • e₁) d).1, (ha e₂ e₁ c).2]
  rw [zero_smul, zero_add, (ha e₂ _ b).1, slide, exchange ha hb]
  ring

/-- lin.volume.plane.proof: a map with (a) and (b) is `ad - bc` times its value at the basis. So it
is linear in each argument, `D(v,v) = 0` and `D(w,v) = -D(v,w)`. -/
theorem plane (e : Basis (Fin 2) K V) (D : V → V → K) (ha : Stretching D) (hb : Sliding D) :
    (∀ a b c d : K,
      D (a • e 0 + b • e 1) (c • e 0 + d • e 1) = (a * d - b * c) * D (e 0) (e 1)) ∧
    (∀ v v' w, D (v + v') w = D v w + D v' w) ∧ (∀ (c : K) v w, D (c • v) w = c * D v w) ∧
    (∀ v w w', D v (w + w') = D v w + D v w') ∧ (∀ (c : K) v w, D v (c • w) = c * D v w) ∧
    (∀ v, D v v = 0) ∧ ∀ v w, D w v = -D v w := by
  have formula (a b c d : K) :
      D (a • e 0 + b • e 1) (c • e 0 + d • e 1) = (a * d - b * c) * D (e 0) (e 1) := by
    by_cases h : a = 0
    · subst h; exact first_eq ha hb _ _ b c d
    · exact first_ne ha hb _ _ a b c d h
  -- Step 4: both vectors are written in the basis.
  have value (v w : V) : D v w =
      (e.repr v 0 * e.repr w 1 - e.repr v 1 * e.repr w 0) * D (e 0) (e 1) := by
    have hv := e.sum_repr v
    have hw := e.sum_repr w
    rw [Fin.sum_univ_two] at hv hw
    rw [← formula, hv, hw]
  refine ⟨formula, fun v v' w => ?_, fun c v w => (ha v w c).1, fun v w w' => ?_,
    fun c v w => (ha v w c).2, fun v => ?_, fun v w => ?_⟩
  · rw [value (v + v'), value v, value v', map_add, add_apply, add_apply]; ring
  · rw [value v (w + w'), value v w, value v w', map_add, add_apply, add_apply]
    ring
  · rw [value v v]; ring
  · rw [value w v, value v w]; ring

end Arche.Lessons.First.L2Volume.Plane
