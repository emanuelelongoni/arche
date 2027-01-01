import Mathlib
import Arche.Lessons.First.W7Extensions.FalseFinite
import Arche.Lessons.First.W7Embeddings.Normal

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Radical

open Polynomial IntermediateField Arche.Lessons.First
open IntermediateField.AdjoinSimple (gen)

variable {E : Type*} [Field E] [CharZero E] {a : E} {n : ℕ}

private theorem integral (hn : n ≠ 0) (ha : a ^ n = 2) : IsIntegral ℚ a :=
  (W7Extensions.FalseFinite.finrank_root Nat.prime_two hn (by simpa using ha : a ^ n = ↑(2 : ℕ))).1

private theorem send {F : Type*} [Field F] [CharZero F]
    (hn : n ≠ 0) (ha : a ^ n = 2) {b : F} (hb : b ^ n = 2) :
    ∃ φ : ℚ⟮a⟯ →ₐ[ℚ] F, φ (gen ℚ a) = b := by
  refine W7Embeddings.Normal.send (integral hn ha) (b := b) ?_
  apply W7Embeddings.Normal.root_minpoly
    (W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two hn)
  · simp [ha]
  · simp [hb]

private theorem realEmbedding (hn : n ≠ 0) (ha : a ^ n = 2) :
    Nonempty (ℚ⟮a⟯ →ₐ[ℚ] ℝ) := by
  obtain ⟨φ, _⟩ := send hn ha (Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) hn)
  exact ⟨φ⟩

private theorem determined {σ τ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯}
    (h : σ (gen ℚ a) = τ (gen ℚ a)) : σ = τ := by
  have hh : σ.toAlgHom = τ.toAlgHom := by
    refine algHom_ext_of_eq_adjoin ℚ (K := ↥ℚ⟮a⟯) (s := {a}) rfl fun x hx => ?_
    obtain rfl : x = a := hx
    exact h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x

private theorem gen_pow (ha : a ^ n = 2) : (gen ℚ a) ^ n = 2 := by
  apply ℚ⟮a⟯.val.injective
  rw [map_pow, map_ofNat]
  exact ha

theorem cube (a : E) (ha : a ^ 3 = 2) :
    ∀ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ = AlgEquiv.refl := by
  intro σ
  obtain ⟨φ⟩ := realEmbedding (by decide) ha
  apply determined
  apply φ.injective
  change φ (σ (gen ℚ a)) = φ (gen ℚ a)
  apply (by decide : Odd 3).pow_injective
  simp only [← map_pow, gen_pow ha, map_ofNat]

theorem fourth (a : E) (ha : a ^ 4 = 2) :
    ∃ τ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, τ (gen ℚ a) = -(gen ℚ a) ∧ τ ≠ AlgEquiv.refl ∧
      ∀ σ : ℚ⟮a⟯ ≃ₐ[ℚ] ℚ⟮a⟯, σ = AlgEquiv.refl ∨ σ = τ := by
  have : FiniteDimensional ℚ ℚ⟮a⟯ := adjoin.finiteDimensional (integral (by decide) ha)
  have hp := gen_pow ha
  obtain ⟨ψ, hψ⟩ := send (by decide) ha
    (show (-(gen ℚ a)) ^ 4 = 2 by rw [Even.neg_pow (by decide : Even 4), hp])
  let τ := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  have hτ : τ (gen ℚ a) = -(gen ℚ a) := hψ
  obtain ⟨φ⟩ := realEmbedding (by decide) ha
  have hφ : φ (gen ℚ a) ^ 4 = 2 := by rw [← map_pow, hp, map_ofNat]
  refine ⟨τ, hτ, ?_, ?_⟩
  · intro h
    rw [h] at hτ
    change gen ℚ a = -(gen ℚ a) at hτ
    have hz : φ (gen ℚ a) = 0 := by
      have hh := congrArg φ hτ
      rw [map_neg] at hh
      linarith
    norm_num [hz] at hφ
  intro σ
  have hs : φ (σ (gen ℚ a)) ^ 4 = 2 := by rw [← map_pow, ← map_pow, hp, map_ofNat, map_ofNat]
  have hsq : φ (σ (gen ℚ a)) ^ 2 = φ (gen ℚ a) ^ 2 := by
    apply (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, hs, hφ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact Or.inl (determined (φ.injective h))
  · right
    apply determined
    rw [hτ]
    exact φ.injective (h.trans (map_neg φ _).symm)

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Radical
