import Arche.Lessons.First.W6Polynomials.Substitutions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.free.universal.what-goes-for-x`, stated in the problem "A substitution of degree two that can be undone".
Rings have a `1` and need not be commutative.
-/

open Polynomial
open Arche.Lessons.First.W6Polynomials

/-- The claim `m7`. -/
theorem certificate :
    -- there is exactly one such homomorphism, and it is its own inverse
    (∃! F : (ZMod 4)[X] →+* (ZMod 4)[X], (∀ a, F (C a) = C a) ∧ F X = X + 2 * X ^ 2) ∧
    (∀ F : (ZMod 4)[X] →+* (ZMod 4)[X], (∀ a, F (C a) = C a) → F X = X + 2 * X ^ 2 →
      (∀ f, F (F f) = f) ∧ Function.Bijective F) ∧
    -- with real coefficients a polynomial of degree two or more never gives `X` back
    ∀ p : ℝ[X], 2 ≤ p.degree →
      (∃! F : ℝ[X] →+* ℝ[X], (∀ a, F (C a) = C a) ∧ F X = p) ∧
      ∀ F : ℝ[X] →+* ℝ[X], (∀ a, F (C a) = C a) → F X = p → ∀ f, F f ≠ X := by
  refine ⟨(Universal.partA C _).2.1 fun _ => mul_comm _ _, fun F hC hX => ?_, fun p hp =>
    ⟨(Universal.partA C _).2.1 fun _ => mul_comm _ _, fun F hC hX f hf => ?_⟩⟩
  · have h4 : (4 : (ZMod 4)[X]) = 0 := by
      rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod 4) = 0 by decide, C_0]
    have h : F.comp F = RingHom.id _ := Universal.unique
      (fun a => by rw [RingHom.comp_apply, hC, hC, RingHom.id_apply]) (by
        rw [RingHom.comp_apply, hX, map_add, map_mul, map_pow, hX, map_ofNat, RingHom.id_apply]
        linear_combination (X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4) * h4)
    have inv : Function.Involutive F := RingHom.congr_fun h
    exact ⟨inv, inv.bijective⟩
  · rw [Substitutions.eq_sub hC hX] at hf
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hf0 : f ≠ 0 := by rintro rfl; exact X_ne_zero (hf.symm.trans (map_zero _))
    have h2 : 2 ≤ p.natDegree := by
      rw [degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
    have h := Substitutions.degree_sub (by omega) (degree_eq_natDegree hp0) (degree_eq_natDegree hf0)
    rw [hf, degree_X] at h
    have h1 : 1 = p.natDegree * f.natDegree := by exact_mod_cast h
    have := Nat.eq_one_of_mul_eq_one_right h1.symm
    omega

end Arche.Developments.WhatGoesForX.Claim7
