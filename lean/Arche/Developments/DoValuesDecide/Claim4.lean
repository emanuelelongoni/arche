import Arche.Lessons.First.W6Polynomials.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.free.values.do-values-decide`, stated in the section "Any values at all", in the example and in the secret.
"Zero or of degree less than `3`" is `p.degree < 3`, since the degree of the polynomial `0` is `⊥`.
-/

open Polynomial

/-- In a field, three values at three different places belong to exactly one polynomial that is `0` or of
degree less than `3`. -/
theorem three {F : Type*} [Field F] {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v t : F) :
    ∃! p : F[X], p.degree < 3 ∧ p.eval a = u ∧ p.eval b = v ∧ p.eval c = t := by
  classical
  have hs : ({a, b, c} : Finset F).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  let r : F → F := fun x => if x = a then u else if x = b then v else t
  have node : ∀ x ∈ ({a, b, c} : Finset F), (Lagrange.interpolate {a, b, c} id r).eval x = r x :=
    fun x hx => Lagrange.eval_interpolate_at_node (v := id) r Function.injective_id.injOn hx
  refine ⟨Lagrange.interpolate {a, b, c} id r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have := Lagrange.degree_interpolate_lt (s := {a, b, c}) (v := id) r Function.injective_id.injOn
    rwa [hs] at this
  · rw [node a (by simp)]; simp [r]
  · rw [node b (by simp)]; simp [r, hab.symm]
  · rw [node c (by simp)]; simp [r, hac.symm, hbc.symm]
  · rintro p ⟨hd, ha, hb, hc⟩
    refine Arche.Lessons.First.W6Polynomials.Roots.equal (n := 3) hd ?_ {a, b, c} hs fun x hx => ?_
    · have := Lagrange.degree_interpolate_lt (s := {a, b, c}) (v := id) r Function.injective_id.injOn
      rwa [hs] at this
    · rw [node x hx]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [r, ha]
      · simp [r, hb, hab.symm]
      · simp [r, hc, hac.symm, hbc.symm]

/-- The claim `m4`. -/
theorem certificate :
    (let L₀ : (ZMod 3)[X] := 2 * X ^ 2 + 1
     let L₁ : (ZMod 3)[X] := 2 * X ^ 2 + 2 * X
     let L : (ZMod 3)[X] := X ^ 2 + 2 * X + 1
     (L₀.eval 0 = 1 ∧ L₀.eval 1 = 0 ∧ L₀.eval 2 = 0) ∧
     (L₁.eval 0 = 0 ∧ L₁.eval 1 = 1 ∧ L₁.eval 2 = 0) ∧
     (L.eval 0 = 1 ∧ L.eval 1 = 1 ∧ L.eval 2 = 0) ∧ L₀ + L₁ = L) ∧
    (∀ (F : Type*) [Field F] (a b : F), a ≠ b → a ≠ 0 → b ≠ 0 → ∀ u v t : F,
      ∃! p : F[X], p.degree < 3 ∧ p.eval a = u ∧ p.eval b = v ∧ p.eval 0 = t) ∧
    ([1, 2, 3, 4, 5] : List (ZMod 11)).Nodup ∧ (0 : ZMod 11) ∉ ([1, 2, 3, 4, 5] : List (ZMod 11)) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat C 3, show (OfNat.ofNat 3 : ZMod 3) = 0 by decide, C_0]
  refine ⟨⟨?_, ?_, ?_, by linear_combination X ^ 2 * h3⟩,
    fun F _ a b hab ha hb u v t => three hab ha hb u v t, by decide, by decide⟩ <;>
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
    decide

end Arche.Developments.DoValuesDecide.Claim4
