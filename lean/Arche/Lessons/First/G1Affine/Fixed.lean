import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `geo.affine.fixed.proof`, with the remark on infinite dimension.

An affine map `f : X → X` is Mathlib's `X →ᵃ[K] X`: a map with a linear map `f.linear`, its linear
part, such that `f (P + v) = f P + f.linear v`. The point `P + v` is written `v +ᵥ P`.
-/

namespace Arche.Lessons.First.G1Affine.Fixed

open Arche.Developments.PointsWithoutOrigin.Claim2 (average average_indep)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The subspace `N` of the vectors `v` with `L v = v`. -/
def fixedVectors (L : V →ₗ[K] V) : Submodule K V where
  carrier := {v | L v = v}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := map_zero L
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, ha]

theorem mem_fixedVectors {L : V →ₗ[K] V} {v : V} : v ∈ fixedVectors L ↔ L v = v := Iff.rfl

/-- Step 1: `O + v` is a fixed point if and only if `v - L v = f O - O`. -/
theorem fixed_iff (f : X →ᵃ[K] X) (O : X) (v : V) :
    f (v +ᵥ O) = v +ᵥ O ↔ v - f.linear v = f O -ᵥ O := by
  -- `f (O + v) = f O + L v`
  rw [f.map_vadd, eq_vadd_iff_vsub_eq, vadd_vsub_assoc, sub_eq_iff_eq_add, add_comm, eq_comm]

/-- Part (c), in any dimension. -/
theorem part_c (f : X →ᵃ[K] X) (O : X) :
    (∃ P, f P = P) ↔ ∃ v : V, f O -ᵥ O = v - f.linear v := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P -ᵥ O, ((fixed_iff f O _).1 ?_).symm⟩
    rwa [vsub_vadd]
  · rintro ⟨v, hv⟩
    exact ⟨v +ᵥ O, (fixed_iff f O v).2 hv.symm⟩

/-- Step 2: part (a). -/
theorem part_a [FiniteDimensional K V] (f : X →ᵃ[K] X) (hN : fixedVectors f.linear = ⊥) :
    ∃! P, f P = P := by
  obtain ⟨O⟩ : Nonempty X := inferInstance
  -- the linear map `v ↦ v - L v` has the kernel `N = 0`, so it is bijective
  let D : V →ₗ[K] V := LinearMap.id - f.linear
  have hD : ∀ v, D v = v - f.linear v := fun v => rfl
  have hker : LinearMap.ker D = ⊥ := by
    rw [← hN]
    ext v
    rw [LinearMap.mem_ker, hD, mem_fixedVectors, sub_eq_zero, eq_comm]
  have hinj : Function.Injective D := LinearMap.ker_eq_bot.1 hker
  have hsurj : Function.Surjective D := by
    -- rank and nullity
    have h := D.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at h
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq h)
  -- the equation of Step 1 has exactly one solution
  obtain ⟨v, hv⟩ := hsurj (f O -ᵥ O)
  refine ⟨v +ᵥ O, (fixed_iff f O v).2 hv, fun Q hQ => ?_⟩
  have h1 : D (Q -ᵥ O) = f O -ᵥ O := (fixed_iff f O (Q -ᵥ O)).1 (by rwa [vsub_vadd])
  rw [← hinj (h1.trans hv.symm), vsub_vadd]

/-- Step 3: part (b), in any dimension. The flat `P + N` is `AffineSubspace.mk' P N`. -/
theorem part_b (f : X →ᵃ[K] X) {P : X} (hP : f P = P) :
    {Q | f Q = Q} = (AffineSubspace.mk' P (fixedVectors f.linear) : Set X) := by
  have h : ∀ v : V, f (v +ᵥ P) = v +ᵥ P ↔ f.linear v = v := fun v => by
    rw [f.map_vadd, hP, vadd_right_cancel_iff]
  ext Q
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', mem_fixedVectors, ← h, vsub_vadd]

end

/-- Certificate for `geo.affine.fixed.proof`: the three parts of the theorem. Parts (b) and (c) are
proved without the finite dimension in `part_b` and `part_c`. -/
theorem fixed (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [FiniteDimensional K V] (f : X →ᵃ[K] X) :
    (fixedVectors f.linear = ⊥ → ∃! P, f P = P) ∧
    (∀ P, f P = P →
      {Q | f Q = Q} = (AffineSubspace.mk' P (fixedVectors f.linear) : Set X)) ∧
    (∀ O : X, (∃ P, f P = P) ↔ ∃ v : V, f O -ᵥ O = v - f.linear v) :=
  ⟨part_a f, fun _ => part_b f, part_c f⟩

section
open Polynomial

/-- The remark in `geo.affine.fixed.proof`: on the space of all polynomials the map
`p ↦ p - x p + 1` is affine with the linear part `p ↦ p - x p`, here `N = 0`, and there is no fixed
point. So the finite dimension cannot be left out in part (a). -/
theorem polynomials (K : Type*) [Field K] :
    ∃ f : K[X] →ᵃ[K] K[X], (∀ p, f p = p - X * p + 1) ∧ (∀ p, f.linear p = p - X * p) ∧
      fixedVectors f.linear = ⊥ ∧ ¬ ∃ p, f p = p := by
  let L : K[X] →ₗ[K] K[X] := LinearMap.id - LinearMap.mulLeft K X
  let f : K[X] →ᵃ[K] K[X] :=
    { toFun := fun p => p - X * p + 1
      linear := L
      map_vadd' := fun p v => by
        change (v + p) - X * (v + p) + 1 = (v - X * v) + (p - X * p + 1)
        ring }
  refine ⟨f, fun p => rfl, fun p => rfl, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro p hp
    have h : p - X * p = p := hp
    exact (mul_eq_zero.1 (sub_eq_self.1 h)).resolve_left X_ne_zero
  · rintro ⟨p, hp⟩
    have h : p - X * p + 1 = p := hp
    -- a fixed point is a polynomial with `x p = 1`; compare the constant terms
    have h1 : X * p = 1 := by linear_combination -h
    simpa using congrArg (fun q => q.coeff 0) h1

end

/-! ### Midpoints, used in the two problems -/

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

variable (K) in
/-- The midpoint `P + 1/2 (Q - P)` of `P` and `Q`. Used only when `1 + 1 ≠ 0` in `K`. -/
def mid (P Q : X) : X := ((1 / (1 + 1) : K) • (Q -ᵥ P)) +ᵥ P

/-- The midpoint is the average with the weights `1/2` and `1/2`, computed from any origin. -/
theorem mid_eq_average (h2 : (1 + 1 : K) ≠ 0) (P Q O : X) :
    mid K P Q = average ![1 / (1 + 1), (1 / (1 + 1) : K)] ![P, Q] O := by
  have h : ∑ i, (![1 / (1 + 1), 1 / (1 + 1)] : Fin 2 → K) i = 1 := by
    rw [Fin.sum_univ_two]
    exact (add_div _ _ _).symm.trans (div_self h2)
  rw [average_indep h _ O P]
  simp [average, mid]

/-- An affine map sends midpoints to midpoints. -/
theorem map_mid (f : X →ᵃ[K] X) (P Q : X) : f (mid K P Q) = mid K (f P) (f Q) := by
  rw [mid, f.map_vadd, map_smul, f.linear_apply_vsub, mid]

/-- `M` is the midpoint of `P` and `Q` if and only if `(P - M) + (Q - M) = 0`. -/
theorem eq_mid_iff (h2 : (1 + 1 : K) ≠ 0) (M P Q : X) :
    M = mid K P Q ↔ (P -ᵥ M : V) + (Q -ᵥ M) = 0 := by
  have e : (P -ᵥ M : V) + (Q -ᵥ M) = (Q -ᵥ P) - (1 + 1 : K) • (M -ᵥ P) := by
    rw [← vsub_sub_vsub_cancel_right Q M P, ← neg_vsub_eq_vsub_rev M P]
    module
  rw [e, sub_eq_zero, mid, eq_vadd_iff_vsub_eq, one_div, eq_inv_smul_iff₀ h2, eq_comm]

/-- The midpoint of `P` and `Q` is the midpoint of `Q` and `P`. -/
theorem mid_comm (h2 : (1 + 1 : K) ≠ 0) (P Q : X) : mid K P Q = mid K Q P := by
  rw [eq_mid_iff h2, add_comm]
  exact (eq_mid_iff h2 _ P Q).1 rfl

end

end Arche.Lessons.First.G1Affine.Fixed
