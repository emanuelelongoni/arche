import Arche.Lessons.First.W6Points.Fractions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Adjoining an inverse

Certificate for `ring.points.adjoin-inverse.proof`: `S⁻¹R ≅ R[X]/(sX - 1)` for the powers `S` of
one element `s`. The two maps are built from the maps out of the fractions (proved in `Fractions`),
out of the polynomials and out of the quotient; no `IsLocalization.Away` equivalence is used.
-/

universe u

namespace Arche.Lessons.First.W6Points.AdjoinInverse

open Localization Polynomial Fractions

variable {R : Type u} [CommRing R]

/-- The ring `A = R[X]/(sX - 1)`. -/
abbrev A (s : R) : Type u := R[X] ⧸ Ideal.span {C s * X - 1}

/-- The map `R → A`, `a ↦` the class of `a`. -/
noncomputable def cls (s : R) : R →+* A s := (Ideal.Quotient.mk _).comp C

/-- The class `x` of `X`. -/
noncomputable def x (s : R) : A s := Ideal.Quotient.mk _ X

/-- The denominator `s`. -/
def den (s : R) : Submonoid.powers s := ⟨s, Submonoid.mem_powers s⟩

/-- Step 1: `sx = 1` in `A`. -/
theorem s_mul_x (s : R) : cls s s * x s = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {C s * X - 1}) (C s * X - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, map_one, map_mul] at h
  exact sub_eq_zero.1 h

/-- Step 1: the powers of `s` are invertible in `A`. -/
theorem powers_unit (s : R) : ∀ t ∈ Submonoid.powers s, IsUnit (cls s t) := by
  rintro _ ⟨n, rfl⟩
  change IsUnit (cls s (s ^ n))
  rw [map_pow]
  exact (IsUnit.of_mul_eq_one _ (s_mul_x s)).pow n

/-- Step 1: such a homomorphism sends `1/s` to `x`. -/
theorem value_inverse {s : R} {F : Localization (Submonoid.powers s) →+* A s}
    (hF : ∀ a, F (mk a 1) = cls s a) : F (mk 1 (den s)) = x s := by
  have h : F (mk 1 (den s)) * cls s s = 1 := by
    rw [← hF s, ← map_mul]
    exact (congrArg F (mk_mul_den 1 (den s))).trans (by rw [hF, map_one])
  calc F (mk 1 (den s)) = F (mk 1 (den s)) * (cls s s * x s) := by rw [s_mul_x, mul_one]
    _ = x s := by rw [← mul_assoc, h, one_mul]

/-- Step 1. -/
theorem step1 (s : R) : ∃! F : Localization (Submonoid.powers s) →+* A s,
    ∀ a, F (mk a 1) = cls s a :=
  (fractions_universal (Submonoid.powers s) (cls s)).1.2.1 (powers_unit s)

/-- Step 2: the map out of the polynomials kills `sX - 1` and descends. -/
theorem step2 (s : R) : ∃ G : A s →+* Localization (Submonoid.powers s),
    (∀ a, G (cls s a) = mk a 1) ∧ G (x s) = mk 1 (den s) := by
  let g : R[X] →+* Localization (Submonoid.powers s) :=
    eval₂RingHom (algebraMap R _) (mk 1 (den s))
  have hC (a : R) : g (C a) = mk a 1 := by
    rw [mk_one_eq_algebraMap]
    exact eval₂_C _ _
  have hX : g X = mk 1 (den s) := eval₂_X _ _
  have hg : g (C s * X - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hC, hX, mul_comm]
    exact sub_eq_zero.2 ((mk_mul_den 1 (den s)).trans mk_one)
  have hI : ∀ p ∈ Ideal.span {C s * X - 1}, g p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, hg, mul_zero]
  exact ⟨Ideal.Quotient.lift _ g hI, hC, hX⟩

/-- Step 3: an endomorphism of `A` that fixes the classes `a` and `x` is the identity, since every
element is a sum of products `a xⁱ`. -/
theorem fixes {s : R} {H : A s →+* A s} (hC : ∀ a, H (cls s a) = cls s a) (hX : H (x s) = x s)
    (y : A s) : H y = y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial i a =>
    have h : Ideal.Quotient.mk (Ideal.span {C s * X - 1}) (monomial i a) = cls s a * x s ^ i := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
    rw [h, map_mul, map_pow, hC, hX]

/-- Step 3: the isomorphism. -/
theorem step3 (s : R) : ∃ φ : Localization (Submonoid.powers s) ≃+* A s,
    ∀ a, φ (mk a 1) = cls s a := by
  obtain ⟨F, hF, -⟩ := step1 s
  obtain ⟨G, hG, hGx⟩ := step2 s
  have h1 : G.comp F = RingHom.id _ := unique fun a => by
    rw [RingHom.comp_apply, hF, hG, RingHom.id_apply]
  have h2 : F.comp G = RingHom.id _ := RingHom.ext <| fixes
    (fun a => by rw [RingHom.comp_apply, hG, hF])
    (by rw [RingHom.comp_apply, hGx, value_inverse hF])
  exact ⟨RingEquiv.ofRingHom F G h2 h1, hF⟩

/-- Step 4. -/
theorem step4 (s a : R) : cls s a = 0 ↔ ∃ n : ℕ, s ^ n * a = 0 := by
  obtain ⟨φ, hφ⟩ := step3 s
  rw [← hφ, map_eq_zero_iff φ φ.injective, mk_eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨_, ⟨n, rfl⟩, h⟩

/-- `ring.points.adjoin-inverse.proof`, parts (a) and (b). -/
theorem adjoin_inverse (s : R) :
    -- (a)
    ((∃! φ : Localization (Submonoid.powers s) ≃+* R[X] ⧸ Ideal.span {C s * X - 1},
        ∀ a, φ (mk a 1) = Ideal.Quotient.mk _ (C a)) ∧
      ∀ φ : Localization (Submonoid.powers s) ≃+* R[X] ⧸ Ideal.span {C s * X - 1},
        (∀ a, φ (mk a 1) = Ideal.Quotient.mk _ (C a)) →
        φ (mk 1 ⟨s, Submonoid.mem_powers s⟩) = Ideal.Quotient.mk _ X) ∧
    -- (b)
    (∀ a, a ∈ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {C s * X - 1})).comp C) ↔
        ∃ n : ℕ, s ^ n * a = 0) ∧
    (Subsingleton (R[X] ⧸ Ideal.span {C s * X - 1}) ↔ ∃ n : ℕ, s ^ n = 0) := by
  refine ⟨⟨?_, fun φ hφ => value_inverse (F := (φ : _ →+* A s)) hφ⟩, step4 s, ?_⟩
  · obtain ⟨φ, hφ⟩ := step3 s
    refine ⟨φ, hφ, fun ψ hψ => RingEquiv.ext fun y => ?_⟩
    exact RingHom.congr_fun (unique (F := (ψ : _ →+* A s)) (G := (φ : _ →+* A s))
      fun a => (hψ a).trans (hφ a).symm) y
  · have h := step4 s 1
    rw [map_one] at h
    simp only [mul_one] at h
    rw [← h, eq_comm]
    exact subsingleton_iff_zero_eq_one.symm

end Arche.Lessons.First.W6Points.AdjoinInverse
