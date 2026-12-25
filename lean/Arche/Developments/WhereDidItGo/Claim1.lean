import Arche.Developments.WhereDidItGo.Claim3
import Arche.Developments.WhereDidItGo.Claim4
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim1

open Arche.Lessons.First.G1Affine.Lines
open Arche.Lessons.First.G1Affine.LinesConverse

/-!
Certificate for the claim `m1` of `dev.geo.affine.lines.where-did-it-go`: the opening and the end of
the section "Where is the square root of two?". The proof is that of the page: one rule `σ` for all
directions (`Claim3`), and `σ` is the identity (`Claim4`).
-/

/-- The three corners `A = (0, 0)`, `B = (1, 0)`, `C = (0, 1)` are not on one line. -/
theorem corners : ¬ OnOneLine ℝ ((0, 0) : ℝ × ℝ) (1, 0) (0, 1) := by
  rintro ⟨s, hs, hA, hB, hC⟩
  rw [line_unique hs (by simp) hA hB] at hC
  obtain ⟨t, ht⟩ := hC
  simpa using congrArg Prod.snd ht

/-- The map `(x, y) ↦ P + x (Q - P) + y (R - P)`. -/
def frameMap (P Q R : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ := P + p.1 • (Q - P) + p.2 • (R - P)

/-- Its linear part. -/
def frameLinear (P Q R : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (Q - P) + (LinearMap.snd ℝ ℝ ℝ).smulRight (R - P)

theorem frameLinear_apply (P Q R p : ℝ × ℝ) :
    frameLinear P Q R p = p.1 • (Q - P) + p.2 • (R - P) := rfl

theorem frameMap_eq (P Q R p : ℝ × ℝ) : frameMap P Q R p = P + frameLinear P Q R p := by
  rw [frameLinear_apply, frameMap, add_assoc]

theorem frameMap_bijective {P Q R : ℝ × ℝ} (h : ¬ OnOneLine ℝ P Q R) :
    Function.Bijective (frameMap P Q R) := by
  have hi : LinearIndependent ℝ ![Q - P, R - P] := by
    rw [indep_iff P]
    simpa using h
  have h1 : Function.Injective (frameLinear P Q R) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 hi _ _ hp
    exact Prod.ext h2 h3
  have h2 := LinearMap.injective_iff_surjective.1 h1
  rw [show frameMap P Q R = (P + ·) ∘ frameLinear P Q R from funext (frameMap_eq P Q R)]
  exact (AddGroup.addLeft_bijective P).comp ⟨h1, h2⟩

theorem frameMap_affine (P Q R : ℝ × ℝ) : IsAffine ℝ (frameMap P Q R) := by
  refine ⟨frameLinear P Q R, fun p v => ?_⟩
  rw [frameMap_eq, frameMap_eq, vadd_eq_add, vadd_eq_add, map_add]
  abel

theorem eq_frameMap {f : ℝ × ℝ → ℝ × ℝ} (hf : Function.Bijective f) (hl : KeepsLines ℝ ℝ f)
    (x y : ℝ) : f (x, y) = f (0, 0) + x • (f (1, 0) - f (0, 0)) + y • (f (0, 1) - f (0, 0)) := by
  obtain ⟨hadd, σ, hσ, -, hbij, h1, h2, -⟩ := Claim3.certificate ℝ f hf hl (0, 0)
    (fun v => f ((0, 0) + v) - f (0, 0)) fun _ => rfl
  have hid := (Claim4.certificate σ hbij h1 h2).2.2.2.2.2.2.2
  have h3 := hadd (x • (1, 0)) (y • (0, 1))
  rw [hσ, hσ, hid, hid] at h3
  simp only [Prod.mk_zero_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero] at h3 ⊢
  rw [add_assoc, ← h3, add_sub_cancel]

/-- The claim `m1`. -/
theorem certificate :
    -- let `f` be a bijection of the real plane that sends every line onto a line
    (∀ f : ℝ × ℝ → ℝ × ℝ, Function.Bijective f → KeepsLines ℝ ℝ f →
      -- `A'`, `B'`, `C'` are not on one line
      ¬ OnOneLine ℝ (f (0, 0)) (f (1, 0)) (f (0, 1)) ∧
      -- `f(x, y) = A' + x (B' - A') + y (C' - A')`
      (∀ x y : ℝ, f (x, y)
        = f (0, 0) + x • (f (1, 0) - f (0, 0)) + y • (f (0, 1) - f (0, 0))) ∧
      -- the four single points
      f (1, 1) = f (1, 0) + f (0, 1) - f (0, 0) ∧
      f (2, 0) = f (0, 0) + (2 : ℝ) • (f (1, 0) - f (0, 0)) ∧
      f (1 / 2, 0) = midpoint ℝ (f (0, 0)) (f (1, 0)) ∧
      f (√2, 0) = f (0, 0) + √2 • (f (1, 0) - f (0, 0)) ∧
      Continuous f) ∧
    -- conversely, let `A'`, `B'`, `C'` be any three points that are not on one line
    (∀ A' B' C' : ℝ × ℝ, ¬ OnOneLine ℝ A' B' C' → ∀ f : ℝ × ℝ → ℝ × ℝ,
      (∀ x y : ℝ, f (x, y) = A' + x • (B' - A') + y • (C' - A')) →
      Function.Bijective f ∧ KeepsLines ℝ ℝ f ∧
        f (0, 0) = A' ∧ f (1, 0) = B' ∧ f (0, 1) = C') := by
  refine ⟨fun f hf hl => ?_, fun A' B' C' h f hf => ?_⟩
  · have h := eq_frameMap hf hl
    refine ⟨step1 hf.1 hl corners, h, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h 1 1]
      module
    · rw [h 2 0, zero_smul, add_zero]
    · rw [h (1 / 2) 0, midpoint_eq_smul_add, invOf_eq_inv]
      module
    · rw [h √2 0, zero_smul, add_zero]
    · rw [show f = fun p : ℝ × ℝ => f (0, 0) + p.1 • (f (1, 0) - f (0, 0))
        + p.2 • (f (0, 1) - f (0, 0)) from funext fun p => h p.1 p.2]
      fun_prop
  · obtain rfl : f = frameMap A' B' C' := funext fun p => hf p.1 p.2
    refine ⟨frameMap_bijective h, keepsLines_of_affine (frameMap_bijective h)
      (frameMap_affine _ _ _), ?_, ?_, ?_⟩ <;> simp [frameMap]

end Arche.Developments.WhereDidItGo.Claim1
