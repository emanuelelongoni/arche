import Arche.Lessons.Linear.Tensor

/-! Two pairs with the universal property for bilinear maps are matched by one isomorphism. -/

namespace Arche.Lessons.First.L2Tensors.OnlyOne
open Arche.Lessons.Linear.Tensor

universe k i j l m t
variable {K : Type k} [Field K] {U : Type i} {V : Type j} [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

section There
variable {X Y : Type l} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {s : U → V → X} {r : U → V → Y}

/-- Step 1. The map there is unique, and there is a map back. -/
lemma two_maps (hX : IsUniversal.{k, i, j, l, l} K s) (hY : IsUniversal.{k, i, j, l, l} K r) :
    (∃! φ : X →ₗ[K] Y, ∀ u v, φ (s u v) = r u v) ∧ ∃ ψ : Y →ₗ[K] X, ∀ u v, ψ (r u v) = s u v :=
  ⟨hX.2 Y r hY.1, (hY.2 X s hX.1).exists⟩

/-- Step 2. A composite that fixes all `s u v` is the identity, as only one linear map does this. -/
lemma composite (hX : IsUniversal.{k, i, j, l, l} K s) {φ : X →ₗ[K] Y} {ψ : Y →ₗ[K] X}
    (hφ : ∀ u v, φ (s u v) = r u v) (hψ : ∀ u v, ψ (r u v) = s u v) :
    ψ ∘ₗ φ = LinearMap.id := by
  have there_and_back (u : U) (v : V) : (ψ ∘ₗ φ) (s u v) = s u v := by
    rw [LinearMap.comp_apply, hφ, hψ]
  exact (hX.2 X s hX.1).unique there_and_back fun _ _ => rfl

end There

section Moving
variable {X : Type l} {Y : Type m} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {s : U → V → X}

/-- Step 3. The property moves along an isomorphism. -/
lemma moved (hX : IsUniversal.{k, i, j, l, t} K s) (φ : X ≃ₗ[K] Y) :
    IsUniversal.{k, i, j, m, t} K fun u v => φ (s u v) := by
  -- The new map is bilinear; the prose does not mention this point.
  refine ⟨⟨fun a b u u' v => ?_, fun a b u v v' => ?_⟩, fun W _ _ f hf => ?_⟩
  · simp only [hX.1.1, map_add, map_smul]
  · simp only [hX.1.2, map_add, map_smul]
  have exactly (τ : Y →ₗ[K] W) :
      (∀ u v, τ (φ (s u v)) = f u v) ↔ ∀ u v, (τ ∘ₗ φ.toLinearMap) (s u v) = f u v := Iff.rfl
  obtain ⟨σ, hσ, only⟩ := hX.2 W f hf
  refine ⟨σ ∘ₗ φ.symm.toLinearMap, (exactly _).mpr fun u v => ?_, fun τ hτ => ?_⟩
  · simpa using hσ u v
  · have h : τ ∘ₗ φ.toLinearMap = σ := only _ ((exactly τ).mp hτ)
    rw [← h]
    ext y
    simp

end Moving

/-- **lin.bilinear.only-one.proof.** If `(X, s)` and `(Y, r)` have the universal property, exactly
one linear `φ : X → Y` sends every `s u v` to `r u v`, and it is an isomorphism. Conversely the
property moves along every isomorphism. In the first part `X`, `Y` and the targets of the universal
property lie in one universe; in the second the three universes are arbitrary. -/
theorem onlyOne (K : Type k) [Field K] (U : Type i) (V : Type j) [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] :
    (∀ (X Y : Type l) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (s : U → V → X) (r : U → V → Y),
      IsUniversal.{k, i, j, l, l} K s → IsUniversal.{k, i, j, l, l} K r →
      (∃! φ : X →ₗ[K] Y, ∀ u v, φ (s u v) = r u v) ∧
      ∀ φ : X →ₗ[K] Y, (∀ u v, φ (s u v) = r u v) → ∃ e : X ≃ₗ[K] Y, e.toLinearMap = φ) ∧
    ∀ (X : Type l) (Y : Type m) [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (s : U → V → X), IsUniversal.{k, i, j, l, t} K s → ∀ φ : X ≃ₗ[K] Y,
      IsUniversal.{k, i, j, m, t} K fun u v => φ (s u v) := by
  refine ⟨fun X Y _ _ _ _ s r hX hY => ?_, fun X Y _ _ _ _ s hX φ => moved hX φ⟩
  obtain ⟨one, ψ, hψ⟩ := two_maps hX hY
  exact ⟨one, fun φ hφ =>
    ⟨LinearEquiv.ofLinearMap φ ψ (composite hY hψ hφ) (composite hX hφ hψ), rfl⟩⟩

end Arche.Lessons.First.L2Tensors.OnlyOne
