import Arche.Developments.OneEquationOrNone.Claim5
import Arche.Lessons.First.W7Embeddings.FalseExtend

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim8

/-!
Certificate for the claim `m8` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the problem "Which roots come together?". `aeval r f` is the value `f(r)`, and `ℚ⟮√2⟯` is the
smallest field that contains `ℚ` and `√2`.
-/

open Polynomial IntermediateField
open Arche.Lessons.First.W7Embeddings

/-- In a field with elements `a`, `b` such that `a² = 2` and `b² = 3`, the solutions of
`z⁴ - 10z² + 1 = 0` are exactly the four elements `±a ± b`. -/
theorem roots {F : Type*} [Field F] {a b : F} (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (z : F) :
    z ^ 4 - 10 * z ^ 2 + 1 = 0 ↔ z = a + b ∨ z = a - b ∨ z = -a + b ∨ z = -a - b := by
  have factor : z ^ 4 - 10 * z ^ 2 + 1 =
      (z - (a + b)) * ((z - (a - b)) * ((z - (-a + b)) * (z - (-a - b)))) := by
    linear_combination (2 * z ^ 2 - (a ^ 2 + 2) + 2 * b ^ 2) * ha +
      (2 * z ^ 2 - (b ^ 2 + 3) + 4) * hb
  rw [factor]
  simp only [mul_eq_zero, sub_eq_zero]

/-- The claim `m8`. -/
theorem certificate :
    -- (a)
    (∀ f : ℚ[X], aeval (1 + √2 : ℝ) f = 0 → aeval (1 - √2 : ℝ) f = 0) ∧
    -- (b) the three other numbers are roots
    (∀ f : ℚ[X], aeval (√2 + √3 : ℝ) f = 0 →
      aeval (√2 - √3 : ℝ) f = 0 ∧ aeval (-√2 + √3 : ℝ) f = 0 ∧ aeval (-√2 - √3 : ℝ) f = 0) ∧
    -- and there is a polynomial whose complex roots are exactly these four numbers
    (∃ f : ℚ[X], ∀ z : ℂ, aeval z f = 0 ↔
      z = ((√2 + √3 : ℝ) : ℂ) ∨ z = ((√2 - √3 : ℝ) : ℂ) ∨
      z = ((-√2 + √3 : ℝ) : ℂ) ∨ z = ((-√2 - √3 : ℝ) : ℂ)) ∧
    -- (c) the polynomial `X - (1 + √2)` over `ℚ(√2)`, where `t` is `√2` as an element of this field
    ∀ t : ℚ⟮(√2 : ℝ)⟯, (t : ℝ) = √2 →
      aeval (1 + √2 : ℝ) (X - C (1 + t)) = 0 ∧ aeval (1 - √2 : ℝ) (X - C (1 + t)) ≠ 0 := by
  have sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have value (F : Type) [Field F] [Algebra ℚ F] (z : F) :
      aeval z (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) = z ^ 4 - 10 * z ^ 2 + 1 := by
    simp [map_ofNat (aeval (R := ℚ) z) 10]
  refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨X ^ 4 - 10 * X ^ 2 + 1, fun z => ?_⟩, fun t ht => ?_⟩
  · -- the automorphism of `ℚ(√2)` that changes the sign carries `f(1 + √2)` to `f(1 - √2)`
    obtain ⟨τ, hτ⟩ := FalseExtend.flip sq2
    let u : ℚ⟮(√2 : ℝ)⟯ := 1 + ⟨√2, mem_adjoin_simple_self ℚ _⟩
    have u1 : (u : ℝ) = 1 + √2 := rfl
    have u2 : (τ u : ℝ) = 1 - √2 := (hτ u 1 1 (by simp [u1])).trans (by simp)
    have real (w : ℚ⟮(√2 : ℝ)⟯) : aeval (w : ℝ) f = (aeval w f : ℚ⟮(√2 : ℝ)⟯) :=
      aeval_algHom_apply ℚ⟮(√2 : ℝ)⟯.val w f
    have h : aeval u f = 0 := Subtype.ext ((real u).symm.trans (u1 ▸ hf))
    have h' : aeval (τ u) f = τ (aeval u f) := aeval_algHom_apply τ.toAlgHom u f
    rw [← u2, real, h', h, map_zero]
    rfl
  · -- `X⁴ - 10X² + 1` is irreducible, so it divides `f`
    have irr := Arche.Developments.OneEquationOrNone.Claim5.certificate.{0}.2.1
    have root : aeval (√2 + √3 : ℝ) (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) = 0 := by
      rw [value, roots sq2 sq3]
      exact Or.inl rfl
    have dvd := (irr.dvd_iff_aeval_eq_zero root).mp hf
    have carry (z : ℝ) (hz : z ^ 4 - 10 * z ^ 2 + 1 = 0) : aeval z f = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero dvd (by rw [value, hz])
    simp only [roots sq2 sq3] at carry
    exact ⟨carry _ (by simp), carry _ (by simp), carry _ (by simp)⟩
  · rw [value, roots (a := ((√2 : ℝ) : ℂ)) (b := ((√3 : ℝ) : ℂ)) (by exact_mod_cast sq2)
      (by exact_mod_cast sq3)]
    push_cast
    rfl
  · have ht' : algebraMap ℚ⟮(√2 : ℝ)⟯ ℝ t = √2 := ht
    have pos : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr two_pos
    constructor
    · simp [ht']
    · simp only [map_sub, aeval_X, aeval_C, map_add, map_one, ht']
      intro h
      linarith

end Arche.Developments.NoPreferredRoot.Claim8
