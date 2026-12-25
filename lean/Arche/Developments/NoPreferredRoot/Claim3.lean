import Arche.Lessons.First.W7Embeddings.FalseExtend
import Arche.Lessons.First.W7Embeddings.FourthRoot

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the section "One root after the other" and in its margin note "stuck".

`ℚ⟮√2⟯` and `ℚ⟮c⟯` are the smallest fields of real numbers that contain `√2` and `c`; here `c` is
the positive real fourth root of 2. That a map `σ` on `ℚ⟮c⟯` restricts to `τ` on `ℚ⟮√2⟯` is
written as: if `w` in `ℚ⟮c⟯` and `z` in `ℚ⟮√2⟯` are the same real number, then `σ w` and `τ z` are
the same number.
-/

open Polynomial IntermediateField
open Arche.Lessons.First.W7Embeddings
open Complex (I)

theorem sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The positive fourth root of 2 has the square `√2`. -/
theorem square {c : ℝ} (hc : c ^ 4 = 2) : c ^ 2 = √2 := by
  rw [← Real.sqrt_sq (sq_nonneg c), ← pow_mul, hc]

/-- An automorphism of `ℚ(√2)` that sends `√2` to `-√2` sends `p + q√2` to `p - q√2`. -/
theorem value {τ : ℚ⟮(√2 : ℝ)⟯ ≃ₐ[ℚ] ℚ⟮(√2 : ℝ)⟯}
    (hτ : (τ (OneRoot.gen ℚ (√2 : ℝ)) : ℝ) = -√2) {z : ℚ⟮(√2 : ℝ)⟯} {p q : ℚ}
    (hz : (z : ℝ) = p + q * √2) : (τ z : ℝ) = p - q * √2 := by
  have e : z = algebraMap ℚ _ p + algebraMap ℚ _ q * OneRoot.gen ℚ (√2 : ℝ) :=
    Subtype.ext hz
  rw [e, map_add, map_mul, τ.commutes, τ.commutes, IntermediateField.coe_add,
    IntermediateField.coe_mul, hτ]
  change (p : ℝ) + q * -√2 = _
  ring

/-- The claim `m3`. -/
theorem certificate :
    -- there is exactly one positive real fourth root of 2
    (∃! c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧
    ∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      -- the field `ℚ(√2)` lies in `ℚ(c)`
      ℚ⟮(√2 : ℝ)⟯ ≤ ℚ⟮c⟯ ∧
      -- `ℚ(√2)` has exactly one automorphism that sends `√2` to `-√2`
      (∃! τ : ℚ⟮(√2 : ℝ)⟯ ≃ₐ[ℚ] ℚ⟮(√2 : ℝ)⟯,
        (τ ⟨√2, mem_adjoin_simple_self ℚ _⟩ : ℝ) = -√2) ∧
      (∀ τ : ℚ⟮(√2 : ℝ)⟯ ≃ₐ[ℚ] ℚ⟮(√2 : ℝ)⟯,
        (τ ⟨√2, mem_adjoin_simple_self ℚ _⟩ : ℝ) = -√2 →
        -- it is not the restriction of an automorphism of `ℚ(c)`
        (¬ ∃ σ : ℚ⟮c⟯ ≃+* ℚ⟮c⟯, ∀ (w : ℚ⟮c⟯) (z : ℚ⟮(√2 : ℝ)⟯),
          (w : ℝ) = z → (σ w : ℝ) = τ z) ∧
        -- but it extends to an embedding of `ℚ(c)` into the complex numbers
        ∃ ρ : ℚ⟮c⟯ →+* ℂ, ∀ (w : ℚ⟮c⟯) (z : ℚ⟮(√2 : ℝ)⟯),
          (w : ℝ) = z → ρ w = ((τ z : ℝ) : ℂ)) ∧
      -- the complex roots of `X⁴ - 2` are these four different numbers
      (∀ z : ℂ, z ^ 4 = 2 ↔ z = c ∨ z = -c ∨ z = I * c ∨ z = -(I * c)) ∧
      ({(c : ℂ), -(c : ℂ), I * c, -(I * c)} : Set ℂ).ncard = 4 ∧
      -- two of them have the square `√2`, the two others `-√2`
      (c : ℂ) ^ 2 = (√2 : ℝ) ∧ (-(c : ℂ)) ^ 2 = (√2 : ℝ) ∧
      (I * c) ^ 2 = -(√2 : ℝ) ∧ (-(I * c)) ^ 2 = -(√2 : ℝ) := by
  refine ⟨⟨√√2, ⟨Real.sqrt_pos.mpr (Real.sqrt_pos.mpr two_pos), FalseExtend.g_four⟩, ?_⟩, ?_⟩
  · rintro c ⟨h0, hc⟩
    rw [← square hc, Real.sqrt_sq h0.le]
  intro c h0 hc
  have c2 : c ^ 2 = √2 := square hc
  have c2' : (c : ℂ) ^ 2 = (√2 : ℝ) := by rw [← c2]; push_cast; rfl
  have i2 : (I * c) ^ 2 = -((√2 : ℝ) : ℂ) := by rw [mul_pow, Complex.I_sq, c2']; ring
  have mc : c ∈ ℚ⟮c⟯ := mem_adjoin_simple_self ℚ c
  refine ⟨adjoin_simple_le_iff.mpr (c2 ▸ pow_mem mc 2), ?_, fun τ hτ => ⟨?_, ?_⟩, fun z => ?_,
    FourthRoot.roots_ncard h0, c2', by rw [neg_sq, c2'], i2, by rw [neg_sq, i2]⟩
  · obtain ⟨τ, h⟩ := FalseExtend.flip sq2
    refine ⟨τ, ?_, fun ρ hρ => AlgEquiv.ext fun z => Subtype.ext ?_⟩
    · exact (h _ 0 1 (by simp)).trans (by simp)
    · obtain ⟨⟨p, q⟩, hz⟩ := FalseExtend.coords sq2 z
      exact (value hρ hz).trans (h z p q hz).symm
  · -- the image of `c` would be a real number with the square `-√2`
    rintro ⟨σ, hσ⟩
    have h : ((σ ⟨c, mc⟩ : ℚ⟮c⟯) : ℝ) ^ 2 = -√2 := by
      rw [← hτ, ← hσ (⟨c, mc⟩ ^ 2) _ c2, map_pow]
      rfl
    have : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr two_pos
    nlinarith [sq_nonneg ((σ ⟨c, mc⟩ : ℚ⟮c⟯) : ℝ)]
  · -- in the complex numbers there is room: `c` goes to `ic`
    have root : aeval c FourthRoot.quartic = 0 := by simp [FourthRoot.quartic, hc]
    have alg : IsAlgebraic ℚ c := ⟨_, FourthRoot.quartic_irreducible.ne_zero, root⟩
    have minimal : minpoly ℚ c = FourthRoot.quartic :=
      (minpoly.eq_of_irreducible_of_monic FourthRoot.quartic_irreducible root
        FourthRoot.quartic_monic).symm
    obtain ⟨⟨ρ, fix⟩, image⟩ := OneRoot.occurs (σ := algebraMap ℚ ℂ) alg (b := I * c) (by
      have : (I * c) ^ 4 = 2 := by
        rw [mul_pow, Complex.I_pow_four, one_mul]
        exact_mod_cast hc
      rw [minimal]
      simp [FourthRoot.quartic, this])
    refine ⟨ρ, fun w z hwz => ?_⟩
    obtain ⟨⟨p, q⟩, hz⟩ := FalseExtend.coords sq2 z
    have e : w = algebraMap ℚ _ p + algebraMap ℚ _ q * OneRoot.gen ℚ c ^ 2 := by
      apply Subtype.ext
      rw [hwz, hz, ← c2]
      rfl
    have image' : ρ (OneRoot.gen ℚ c) = I * c := image
    rw [e, map_add, map_mul, map_pow, fix, fix, image', i2, value hτ hz]
    simp only [eq_ratCast]
    push_cast
    ring
  · have := FourthRoot.mem_roots (x := z)
    rw [FourthRoot.roots_eq hc] at this
    simpa using this.symm

end Arche.Developments.NoPreferredRoot.Claim3
