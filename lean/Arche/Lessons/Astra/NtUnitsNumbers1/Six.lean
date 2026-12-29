import Arche.Lessons.Astra.NtUnitsNumbers1.Principal
import Arche.Lessons.Astra.NtUnitsNumbers1.Cubes

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Six
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.Astra.NtUnitsNumbers1.Whole
open Arche.Lessons.NumberFieldUnits.RealQuadratic
open Arche.Lessons.Astra.NtUnitsNumbers1.Small Arche.Lessons.Astra.NtUnitsNumbers1.Principal Arche.Lessons.Astra.NtUnitsNumbers1.Cubes
open Arche.Lessons.Frobenius.Factorisation (absNorm_eq)

/-! State parts (b) and (c) in the actual subring ℤ[θ] of ℝ. -/

/-- The root as an element of ℤ[θ]. -/
def rootZ : Z := ⟨θ, Algebra.self_mem_adjoin_singleton ℤ θ⟩

lemma iso_root : iso τ = rootZ := by
  apply Subtype.ext
  rfl

/-- Transport the ideal by the explicit identification of the integer ring,
    preserving the norm via the induced bijection of quotient rings. -/
lemma uniqueZ {x : 𝓞 K} {p : ℕ} (pr : (Ideal.span {x}).IsPrime)
    (n : Ideal.absNorm (Ideal.span {x}) = p)
    (un : ∀ {I : Ideal (𝓞 K)}, Ideal.absNorm I = p → I = Ideal.span {x}) (P : Ideal Z) :
    (P.IsPrime ∧ Nat.card (Z ⧸ P) = p) ↔ P = Ideal.span {iso x} := by
  let f : 𝓞 K ≃+* Z := iso.toRingEquiv
  let g : 𝓞 K →+* Z := f.toRingHom
  let I := P.comap g
  have E : P = I.map g := (Ideal.map_comap_of_surjective g f.surjective P).symm
  have N : Ideal.absNorm I = Nat.card (Z ⧸ P) :=
    (absNorm_eq I).trans (Nat.card_congr (Ideal.quotientEquiv I P f E).toEquiv)
  have S : Ideal.map g (Ideal.span {x}) = Ideal.span {iso x} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  constructor
  · intro h
    exact E.trans ((congrArg (Ideal.map g) (un (N.trans h.2))).trans S)
  · intro hy
    have d : I = Ideal.span {x} := by
      change Ideal.comap g P = _
      rw [hy, ← S, Ideal.comap_map_of_bijective g f.bijective]
    refine ⟨?_, N.symm.trans (d ▸ n)⟩
    rw [hy, ← S]
    exact Ideal.map_isPrime_of_equiv f

def εZ : Zˣ := Units.mapEquiv iso.toMulEquiv ε

lemma epsilon : (εZ : Z) = 1 - 6*rootZ + 3*rootZ^2 := by
  change iso (ε : 𝓞 K) = _
  rw [val_ε, e, map_add, map_sub, map_one, map_mul, map_mul, map_pow,
    map_ofNat, map_ofNat, iso_root]

theorem classesZ (η : Zˣ) :
    ∃ i : ℕ, i ∈ ({0,1,2} : Set ℕ) ∧ ∃ ξ : Zˣ, η = εZ^i * ξ^3 := by
  let f : (𝓞 K)ˣ ≃* Zˣ := Units.mapEquiv iso.toMulEquiv
  obtain ⟨i, hi, ξ, h⟩ := classes (f.symm η)
  refine ⟨i, hi, f ξ, ?_⟩
  have H := congrArg f h
  rw [f.apply_symm_apply, map_mul, map_pow, map_pow] at H
  exact H

/-- nt.units.cube-root-six.proof. Here θ is the positive real cube root of six,
    K = ℚ(θ), t and τ denote θ in K and 𝓞 K, and Z is ℤ[θ]. -/
theorem certificate :
    (∀ a b c : ℚ, Algebra.norm ℚ ((a : K) + b*t + c*t^2) =
      a^3 + 6*b^3 + 36*c^3 - 18*a*b*c) ∧
    (∃ w : Basis (Fin 3) ℤ (𝓞 K), ∀ i, w i = τ^(i : ℕ)) ∧
    (∀ z : ℝ, z ∈ Z ↔ z ∈ K ∧ IsIntegral ℤ z) ∧
    discr K = -972 ∧
    (∀ P : Ideal Z, P.IsPrincipal) ∧
    (∀ P : Ideal Z, (P.IsPrime ∧ Nat.card (Z ⧸ P) = 2) ↔ P = Ideal.span {2-rootZ}) ∧
    (∀ P : Ideal Z, (P.IsPrime ∧ Nat.card (Z ⧸ P) = 5) ↔ P = Ideal.span {rootZ-1}) ∧
    ∃ u : Zˣ, (u : Z) = 1 - 6*rootZ + 3*rootZ^2 ∧
      ∀ η : Zˣ, ∃ i : ℕ, i ∈ ({0,1,2} : Set ℕ) ∧ ∃ ξ : Zˣ, η = u^i * ξ^3 := by
  refine ⟨norm_el, ⟨W, fun i => by rw [W, Basis.mk_apply]⟩, whole, discriminant,
    principalZ, fun P => ?_, fun P => ?_, εZ, epsilon, classesZ⟩
  · simpa only [map_sub, map_ofNat, iso_root] using uniqueZ primeTwo.1 primeTwo.2 onlyTwo P
  · simpa only [map_sub, map_one, iso_root] using uniqueZ primeFive.1 primeFive.2 onlyFive P
end
end Arche.Lessons.Astra.NtUnitsNumbers1.Six

