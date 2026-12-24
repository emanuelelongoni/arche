import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic
import Arche.Lessons.Completion.Hensel

/-!
# Coefficient fields of complete local rings
-/

namespace Arche.Lessons.Completion.CoefficientField

open IsLocalRing Polynomial

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- A coefficient field: a subring that is a field and is mapped bijectively to `R/𝔪` by the
reduction. -/
def IsCoefficientField (K : Subring R) : Prop :=
  IsField K ∧ Function.Bijective fun a : K => residue R a

/-- A subring in which every nonzero element has an inverse is a field. -/
theorem isField_iff (K : Subring R) :
    IsField K ↔ ∀ a ∈ K, a ≠ 0 → ∃ b ∈ K, a * b = 1 := by
  constructor
  · intro h a ha h0
    obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := ⟨a, ha⟩) (fun h => h0 (congrArg Subtype.val h))
    exact ⟨b, b.2, congrArg Subtype.val hb⟩
  · intro h
    refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩, mul_comm, fun {a} h0 => ?_⟩
    obtain ⟨b, hb, hab⟩ := h a a.2 fun h => h0 (Subtype.ext h)
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩

/-- The quotients `p / q` with `p, q ∈ A` and `q` a unit of `R`, for a subring `A`. -/
def fractions (A : Subring R) : Subring R where
  carrier := {x | ∃ p ∈ A, ∃ q ∈ A, IsUnit q ∧ x * q = p}
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, isUnit_one, by simp⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, isUnit_one, by simp⟩
  add_mem' := by
    rintro x y ⟨p, hp, q, hq, hu, h⟩ ⟨p', hp', q', hq', hu', h'⟩
    exact ⟨p * q' + p' * q, A.add_mem (A.mul_mem hp hq') (A.mul_mem hp' hq), q * q',
      A.mul_mem hq hq', hu.mul hu', by linear_combination q' * h + q * h'⟩
  mul_mem' := by
    rintro x y ⟨p, hp, q, hq, hu, h⟩ ⟨p', hp', q', hq', hu', h'⟩
    exact ⟨p * p', A.mul_mem hp hp', q * q', A.mul_mem hq hq', hu.mul hu', by
      linear_combination y * q' * h + p * h'⟩
  neg_mem' := by
    rintro x ⟨p, hp, q, hq, hu, h⟩
    exact ⟨-p, A.neg_mem hp, q, hq, hu, by linear_combination -h⟩

omit [IsLocalRing R] in
theorem le_fractions (A : Subring R) : A ≤ fractions A := fun a ha =>
  ⟨a, ha, 1, A.one_mem, isUnit_one, by simp⟩

/-- If every nonzero element of `A` is a unit of `R`, the quotients form a field. -/
theorem isField_fractions {A : Subring R} (hA : ∀ a ∈ A, a ≠ 0 → IsUnit a) :
    IsField (fractions A) := by
  rw [isField_iff]
  rintro x ⟨p, hp, q, hq, hu, h⟩ hx
  have hp0 : p ≠ 0 := fun h0 => hx (hu.mul_left_eq_zero.mp (h.trans h0))
  obtain ⟨v, hv⟩ := (hA p hp hp0).exists_right_inv
  exact ⟨q * v, ⟨q, hq, p, hp, hA p hp hp0, by linear_combination q * hv⟩,
    by linear_combination v * h + hv⟩

/-- A nonzero element of a field `K` in `R` is a unit of `R`. -/
theorem isUnit_of_field {K : Subring R} (hK : IsField K) {a : R} (ha : a ∈ K) (h0 : a ≠ 0) :
    IsUnit a := by
  obtain ⟨b, -, hb⟩ := (isField_iff K).mp hK a ha h0
  exact IsUnit.of_mul_eq_one b hb

/-- The reduction is injective on a field `K` in `R`. -/
theorem residue_injective {K : Subring R} (hK : IsField K) :
    Function.Injective fun a : K => residue R a := by
  intro a b hab
  by_contra hne
  have h1 := isUnit_of_field hK (a - b).2 fun h => hne (sub_eq_zero.mp (Subtype.ext h))
  refine (residue_ne_zero_iff_isUnit _).mpr h1 ?_
  change residue R ((a : R) - b) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hab

/-- Step 1. There is a subring of `R` that is a field and is not contained in a larger one. -/
theorem exists_maximal_field [CharZero (ResidueField R)] :
    ∃ K : Subring R, IsField K ∧ ∀ K' : Subring R, IsField K' → K ≤ K' → K' = K := by
  -- the field of the rational numbers in `R`
  have hQ : IsField (fractions (⊥ : Subring R)) := by
    refine isField_fractions fun a ha h0 => ?_
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
    rw [← residue_ne_zero_iff_isUnit, map_intCast]
    exact_mod_cast fun h : n = 0 => h0 (by simp [h])
  obtain ⟨K, -, hK⟩ := zorn_le_nonempty₀ {K : Subring R | IsField K} (fun c hc hchain y hy => by
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have hmem : ∀ {x}, x ∈ sSup c ↔ ∃ s ∈ c, x ∈ s :=
      Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn
    refine (isField_iff _).mpr fun a ha h0 => ?_
    obtain ⟨s, hs, has⟩ := hmem.mp ha
    obtain ⟨b, hb, hab⟩ := (isField_iff s).mp (hc hs) a has h0
    exact ⟨b, hmem.mpr ⟨s, hs, hb⟩, hab⟩) _ hQ
  exact ⟨K, hK.prop, fun K' h1 h2 => le_antisymm (hK.le_of_ge h1 h2) h2⟩

/-- Step 2. Over a largest field every class is a root of a nonzero polynomial over `K`. -/
theorem algebraic_of_maximal {K : Subring R}
    (hmax : ∀ K' : Subring R, IsField K' → K ≤ K' → K' = K) (t : R) :
    ∃ p : Polynomial K, p ≠ 0 ∧ residue R (p.eval₂ K.subtype t) = 0 := by
  by_contra hcon
  push Not at hcon
  -- the polynomials in `t` with coefficients in `K`
  let A : Subring R := (eval₂RingHom K.subtype t).range
  have hA : ∀ a ∈ A, a ≠ 0 → IsUnit a := by
    rintro _ ⟨p, rfl⟩ h0
    rw [← residue_ne_zero_iff_isUnit]
    exact hcon p fun h => h0 (by simp [h])
  have hKA : K ≤ A := fun a ha => ⟨C ⟨a, ha⟩, by simp⟩
  have htK : t ∈ K := by
    rw [← hmax _ (isField_fractions hA) (hKA.trans (le_fractions A))]
    exact le_fractions A ⟨X, by simp⟩
  refine hcon (X - C ⟨t, htK⟩) (X_sub_C_ne_zero _) ?_
  simp

/-- Step 3. Over a largest field `K` every class that is a root of a nonzero polynomial over `K` is
the class of an element of `K`. -/
theorem mem_of_algebraic [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)]
    {K : Subring R} (hK : IsField K)
    (hmax : ∀ K' : Subring R, IsField K' → K ≤ K' → K' = K) (α : ResidueField R)
    (hα : ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ ((residue R).comp K.subtype) α = 0) :
    ∃ a : K, residue R a = α := by
  let _ : Field K := hK.toField
  let _ : Algebra K (ResidueField R) := ((residue R).comp K.subtype).toAlgebra
  have : CharZero K := ⟨fun m n h => by
    simpa using congrArg (algebraMap K (ResidueField R)) h⟩
  have halg : IsIntegral K α := by
    obtain ⟨p, hp0, hp⟩ := hα
    exact isAlgebraic_iff_isIntegral.mp ⟨p, hp0, hp⟩
  -- the minimal polynomial and its image in `R[X]`
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible halg
  have hmap : ((minpoly K α).map K.subtype).map (Ideal.Quotient.mk (maximalIdeal R)) =
      (minpoly K α).map (algebraMap K (ResidueField R)) := Polynomial.map_map _ _ _
  -- the root `α` is simple, because the characteristic is `0`
  have h0 : (((minpoly K α).map K.subtype).map (Ideal.Quotient.mk (maximalIdeal R))).eval α = 0 := by
    rw [hmap]
    exact (eval_map_algebraMap (minpoly K α) α).trans (minpoly.aeval K α)
  have h1 : IsUnit ((derivative
      (((minpoly K α).map K.subtype).map (Ideal.Quotient.mk (maximalIdeal R)))).eval α) := by
    rw [hmap]
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    refine hirr.separable.aeval_derivative_ne_zero (minpoly.aeval K α) ?_
    rw [← eval_map_algebraMap, ← derivative_map]
    exact h
  obtain ⟨a, ⟨ha0, haα⟩, -⟩ := Hensel.simpleRoot (maximalIdeal R)
    ((minpoly.monic halg).map K.subtype) h0 h1
  rw [eval_map] at ha0
  -- `K[a]` is a field
  let A : Subring R := (eval₂RingHom K.subtype a).range
  have hA : IsField A := by
    rw [isField_iff]
    rintro _ ⟨q, rfl⟩ hq
    have hnd : ¬ minpoly K α ∣ q := by
      rintro ⟨c, rfl⟩
      exact hq (by rw [coe_eval₂RingHom, eval₂_mul, ha0, zero_mul])
    obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).mpr hnd
    refine ⟨eval₂RingHom K.subtype a v, ⟨v, rfl⟩, ?_⟩
    have := congrArg (eval₂RingHom K.subtype a) huv
    rw [map_add, map_mul, map_mul, map_one, coe_eval₂RingHom, ha0, mul_zero, zero_add] at this
    rw [mul_comm]; exact this
  have hKA : K ≤ A := fun c hc => ⟨C ⟨c, hc⟩, by simp⟩
  have haK : a ∈ K := by
    rw [← hmax A hA hKA]
    exact ⟨X, by simp⟩
  exact ⟨⟨a, haK⟩, haα⟩

/-- `ring.completion.coefficient-field`, proof `ring.completion.coefficient-field.proof`: a
complete local ring with a residue field of characteristic `0` has a coefficient field. -/
theorem exists_coefficientField [IsAdicComplete (maximalIdeal R) R] [CharZero (ResidueField R)] :
    ∃ K : Subring R, IsCoefficientField K := by
  obtain ⟨K, hK, hmax⟩ := exists_maximal_field (R := R)
  refine ⟨K, hK, residue_injective hK, fun α => ?_⟩
  obtain ⟨t, rfl⟩ := residue_surjective α
  obtain ⟨p, hp0, hp⟩ := algebraic_of_maximal hmax t
  exact mem_of_algebraic hK hmax _ ⟨p, hp0, by rw [← hp, hom_eval₂]⟩

/-- The remark of `ring.completion.coefficient-field`: the `p`-adic integers have no coefficient
field. The number `p` would be an element of `K` that is not `0` and has the class `0`. -/
theorem padic_no_coefficientField (p : ℕ) [Fact p.Prime] (K : Subring ℤ_[p]) :
    ¬ IsCoefficientField K := by
  rintro ⟨-, hinj, -⟩
  have h : residue ℤ_[p] ((p : K) : ℤ_[p]) = residue ℤ_[p] ((0 : K) : ℤ_[p]) := by
    have hp : ((p : K) : ℤ_[p]) = p := map_natCast K.subtype p
    rw [hp, Subring.coe_zero, map_zero, residue_eq_zero_iff, mem_maximalIdeal]
    exact PadicInt.prime_p.not_isUnit
  have h2 := congrArg K.subtype (hinj h)
  rw [map_natCast, map_zero] at h2
  exact PadicInt.prime_p.ne_zero h2

end Arche.Lessons.Completion.CoefficientField
