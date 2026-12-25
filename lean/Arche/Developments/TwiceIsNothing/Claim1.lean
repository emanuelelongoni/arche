import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim1

open Module.End

/-!
Certificate for the claim `m1` of `dev.lin.invariant.diagonal.twice-is-nothing`, stated in the
section "Twice is nothing".
-/

/-- The shear `(x, y) ↦ (x + y, y)` of the plane over the field with two elements. -/
def shear : Module.End (ZMod 2) (Fin 2 → ZMod 2) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' v w := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
      ring
    · simp

/-- If `T ^ 2 = 1` and `2` is not `0`, the two vectors `(v + T v) / 2` and `(v - T v) / 2` are the
only pair with sum `v` of which `T` keeps the first and changes the sign of the second. -/
theorem parts {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h2 : (2 : K) ≠ 0)
    (T : Module.End K V) (hT : T ^ 2 = 1) (v x y : V) :
    (v = x + y ∧ T x = x ∧ T y = -y) ↔
      x = (2 : K)⁻¹ • (v + T v) ∧ y = (2 : K)⁻¹ • (v - T v) := by
  have hTT : T (T v) = v := by
    have := congrArg (fun S : Module.End K V => S v) hT
    simpa [pow_two] using this
  have half : ∀ u : V, (2 : K)⁻¹ • (u + u) = u := fun u => by
    rw [← two_smul K u, smul_smul, inv_mul_cancel₀ h2, one_smul]
  constructor
  · rintro ⟨rfl, hx, hy⟩
    rw [map_add, hx, hy]
    constructor
    · rw [show x + y + (x + -y) = x + x by abel, half]
    · rw [show x + y - (x + -y) = y + y by abel, half]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← smul_add, show v + T v + (v - T v) = v + v by abel, half]
    · rw [map_smul, map_add, hTT, add_comm]
    · rw [map_smul, map_sub, hTT, ← smul_neg, neg_sub]

/-- Over the field with two elements an eigenvector of the shear has the second coordinate `0`. -/
theorem snd_eq_zero {c : ZMod 2} {v : Fin 2 → ZMod 2} (h : HasEigenvector shear c v) :
    v 1 = 0 := by
  have h1 := congrFun h.apply_eq_smul 0
  have h2 := congrFun h.apply_eq_smul 1
  simp only [shear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at h1 h2
  clear h
  revert h1 h2
  generalize v 0 = a
  generalize v 1 = b
  revert a b c
  decide

/-- The claim `m1`. -/
theorem certificate :
    -- the two formulas give a pair with the three properties, and the only one
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V], (2 : K) ≠ 0 →
      ∀ T : Module.End K V, T ^ 2 = 1 → ∀ v x y : V,
        (v = x + y ∧ T x = x ∧ T y = -y) ↔
          x = (2 : K)⁻¹ • (v + T v) ∧ y = (2 : K)⁻¹ • (v - T v)) ∧
    -- the shear over the field with two elements
    ((∀ x y : ZMod 2, shear ![x, y] = ![x + y, y]) ∧ shear ^ 2 = 1 ∧
      ∀ {ι : Type*} (b : Module.Basis ι (ZMod 2) (Fin 2 → ZMod 2)),
        ¬ ∀ i, ∃ c, HasEigenvector shear c (b i)) ∧
    -- even and odd functions
    (∀ f : ℝ → ℝ, ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
      f = p.1 + p.2 ∧ Function.Even p.1 ∧ Function.Odd p.2) := by
  refine ⟨fun h2 T hT v x y => parts h2 T hT v x y, ⟨fun x y => rfl, ?_, ?_⟩, fun f => ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [pow_two]
    ext i
    fin_cases i
    · have : ∀ a b : ZMod 2, a + b + b = a := by decide
      exact this _ _
    · rfl
  · intro ι b hb
    have h0 : LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 1 = 0 :=
      b.ext fun i => by
        obtain ⟨c, hc⟩ := hb i
        exact snd_eq_zero hc
    have h1 := LinearMap.congr_fun h0 ![0, 1]
    simp at h1
  · refine ⟨(fun x => (f x + f (-x)) / 2, fun x => (f x - f (-x)) / 2), ⟨?_, ?_, ?_⟩, ?_⟩
    · funext x
      simp only [Pi.add_apply]
      ring
    · intro x
      simp only [neg_neg]
      ring
    · intro x
      simp only [neg_neg]
      ring
    · rintro ⟨p, q⟩ ⟨rfl, hp, hq⟩
      have hp' : ∀ x, p (-x) = p x := hp
      have hq' : ∀ x, q (-x) = -q x := hq
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · simp only [Pi.add_apply, hp', hq']
        ring
      · simp only [Pi.add_apply, hp', hq']
        ring

end Arche.Developments.TwiceIsNothing.Claim1
