import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

/-!
Definitions for the second half of the family on schemes: reduced, irreducible and integral schemes
in the words of the atom `geo.schemes.reduced`, and the units and prime ideals of the dual numbers.
-/

namespace Arche.Lessons.Schemes.SharedB

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- `𝒪(U)` has no nilpotent element except `0`, for every open `U`. -/
def Reduced (X : Scheme.{u}) : Prop := ∀ (U : X.Opens) (s : Γ(X, U)), IsNilpotent s → s = 0

/-- `X` is not empty, and any two nonempty open subsets have a common point. -/
def Irreducible (X : Scheme.{u}) : Prop :=
  Nonempty X ∧ ∀ U V : X.Opens, (∃ x, x ∈ U) → (∃ x, x ∈ V) → ∃ x, x ∈ U ∧ x ∈ V

/-- `X` is not empty, and `𝒪(U)` is a domain for every nonempty open `U`. -/
def Integral (X : Scheme.{u}) : Prop :=
  Nonempty X ∧ ∀ U : X.Opens, (∃ x, x ∈ U) → IsDomain Γ(X, U)

/-- The ring of global sections of `Spec A` is `A`. -/
noncomputable def globalSections (A : CommRingCat.{u}) : Γ(Spec A, ⊤) ≃+* A :=
  (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv

section Dual

open DualNumber TrivSqZeroExt

variable {K : Type u} [Field K]

/-- An element `a + b ε` with `a ≠ 0` has the inverse `a⁻¹ - a⁻² b ε`. -/
theorem dual_inverse (a b : K) (ha : a ≠ 0) :
    ((inl a + inr b : K[ε]) * (inl a⁻¹ - inr (a⁻¹ ^ 2 * b)) = 1) := by
  ext
  · simp [ha]
  · simp; field_simp; ring

/-- The nonunits of `K[ε]` are the elements `b ε`. -/
theorem dual_isUnit_iff (z : K[ε]) : IsUnit z ↔ z.fst ≠ 0 := by
  constructor
  · exact fun h => (h.map (fstHom K K K)).ne_zero
  · intro h
    refine IsUnit.of_mul_eq_one _ (?_ : z * (inl z.fst⁻¹ - inr (z.fst⁻¹ ^ 2 * z.snd)) = 1)
    conv_lhs => rw [← inl_fst_add_inr_snd_eq z]
    simpa using dual_inverse z.fst z.snd h

/-- `K[ε]` is a local ring, because the nonunits `b ε` are closed under addition. -/
theorem dual_isLocalRing : IsLocalRing K[ε] :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    rw [mem_nonunits_iff, dual_isUnit_iff, not_not] at *
    rw [fst_add, ha, hb, add_zero]

/-- The only prime ideal of `K[ε]` is `(ε)`, since `ε` is nilpotent. It consists of the elements
`b ε`. -/
theorem dual_prime (p : Ideal K[ε]) (hp : p.IsPrime) :
    p = Ideal.span {ε} ∧ ∀ z : K[ε], z ∈ p ↔ z.fst = 0 := by
  have eps : (ε : K[ε]) ∈ p := by
    have : (ε : K[ε]) * ε ∈ p := by rw [eps_mul_eps]; exact zero_mem _
    exact (hp.mem_or_mem this).elim id id
  have form (z : K[ε]) (h : z.fst = 0) : z = inl z.snd * ε := by
    ext <;> simp [h]
  have val (z : K[ε]) (hz : z ∈ p) : z.fst = 0 := by
    by_contra h
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((dual_isUnit_iff z).mpr h))
  refine ⟨le_antisymm (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr eps),
    fun z => ⟨val z, fun h => ?_⟩⟩
  · rw [form z (val z hz)]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [form z h]
    exact Ideal.mul_mem_left _ _ eps

end Dual

end Arche.Lessons.Schemes.SharedB
