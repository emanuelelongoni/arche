import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.tensors.universal.place-for-pairs`, stated in the opening and in
"Other numbers for a pair".

The plane is `Fin 2 → ℝ`, with `u = (x₁, x₂) = (u 0, u 1)`, and `ℝ⁴` is `Fin 4 → ℝ`. Mathlib's
`IsBilinearMap ℝ f` says that `f u v` is additive and homogeneous in `u` and in `v`.
-/

/-- The four products `(x₁y₁, x₁y₂, x₂y₁, x₂y₂)` of the pair `(u, v)`. -/
def s (u v : Fin 2 → ℝ) : Fin 4 → ℝ := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]

/-- The claim `m1`. -/
theorem certificate :
    -- the inner product is not a linear function of the pair `(u, v)`
    (¬ ∃ L : (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ u v, L (u, v) = u 0 * v 0 + u 1 * v 1) ∧
    -- the area with a sign is not a linear function of the pair `(u, v)`
    (¬ ∃ L : (Fin 2 → ℝ) × (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ u v, L (u, v) = u 0 * v 1 - u 1 * v 0) ∧
    -- from the point `(p, q, r, t) = s u v` they are `p + t` and `q - r`, which are linear on `ℝ⁴`
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, (∀ z, L z = z 0 + z 3) ∧
      ∀ u v, L (s u v) = u 0 * v 0 + u 1 * v 1) ∧
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, (∀ z, L z = z 1 - z 2) ∧
      ∀ u v, L (s u v) = u 0 * v 1 - u 1 * v 0) ∧
    -- every bilinear map is a linear map after `s`, for exactly one linear map
    (∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → W),
      IsBilinearMap ℝ f → ∃! σ : (Fin 4 → ℝ) →ₗ[ℝ] W, ∀ u v, σ (s u v) = f u v) := by
  let P (i : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have h := L.map_smul 2 (![1, 0], ![1, 0])
    rw [Prod.smul_mk, hL, hL] at h
    norm_num at h
  · rintro ⟨L, hL⟩
    have h := L.map_smul 2 (![1, 0], ![0, 1])
    rw [Prod.smul_mk, hL, hL] at h
    norm_num at h
  · exact ⟨P 0 + P 3, fun z => rfl, fun u v => rfl⟩
  · exact ⟨P 1 - P 2, fun z => rfl, fun u v => rfl⟩
  · intro W _ _ f hf
    have expand : ∀ u v, f u v = (u 0 * v 0) • f ![1, 0] ![1, 0] + (u 0 * v 1) • f ![1, 0] ![0, 1]
        + (u 1 * v 0) • f ![0, 1] ![1, 0] + (u 1 * v 1) • f ![0, 1] ![0, 1] := by
      intro u v
      have e : ∀ w : Fin 2 → ℝ, w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
        intro w
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [e u, e v]
      simp only [hf.add_left, hf.add_right, hf.smul_left, hf.smul_right, smul_smul]
      abel
    refine ⟨(P 0).smulRight (f ![1, 0] ![1, 0]) +
      (P 1).smulRight (f ![1, 0] ![0, 1]) +
      (P 2).smulRight (f ![0, 1] ![1, 0]) +
      (P 3).smulRight (f ![0, 1] ![0, 1]), ?_, ?_⟩
    · intro u v
      rw [expand u v]
      rfl
    · intro τ hτ
      have key : ∀ z : Fin 4 → ℝ, z = z 0 • s ![1, 0] ![1, 0] + z 1 • s ![1, 0] ![0, 1] +
          z 2 • s ![0, 1] ![1, 0] + z 3 • s ![0, 1] ![0, 1] := by
        intro z
        ext i
        fin_cases i <;> simp [s]
      ext1 i
      ext
      simp only [LinearMap.comp_apply]
      generalize LinearMap.single ℝ (fun _ : Fin 4 => ℝ) i 1 = z
      conv_lhs => rw [key z]
      simp only [map_add, map_smul, hτ]
      rfl

end Arche.Developments.PlaceForPairs.Claim1
