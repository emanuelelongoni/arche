import Mathlib.Tactic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# An element is algebraic or free

Certifies `fld.extensions.one-element.proof`. Everything is read off the kernel of the evaluation
`f ↦ f(a)`. Neither `minpoly` nor `AdjoinRoot` nor Mathlib's description of `K(a)` is used.
-/

namespace Arche.Lessons.First.W7Extensions.OneElement

open Polynomial IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- `K[a] = {f(a) : f ∈ K[X]}`, the image of the evaluation at `a`. -/
noncomputable abbrev ring (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (a : L) : Subalgebra K L :=
  (aeval a : K[X] →ₐ[K] L).range

/-- `m` is a monic polynomial whose multiples are exactly the polynomials that vanish at `a`. -/
def Generates (a : L) (m : K[X]) : Prop :=
  m.Monic ∧ ∀ f : K[X], aeval a f = 0 ↔ m ∣ f

/-- `K[a]` is the smallest ring that contains `K` and `a`. -/
theorem ring_least (a : L) : IsLeast {A : Subalgebra K L | a ∈ A} (ring K a) := by
  refine ⟨⟨X, by simp⟩, ?_⟩
  rintro A hA _ ⟨f, rfl⟩
  exact aeval_mem A hA f
where
  aeval_mem (A : Subalgebra K L) {a : L} (hA : a ∈ A) (f : K[X]) : aeval a f ∈ A := by
    rw [aeval_eq_sum_range]
    exact A.sum_mem fun i _ => A.smul_mem (A.pow_mem hA i) _

/-- `K(a)` is the smallest field that contains `K` and `a`. -/
theorem field_least (a : L) : IsLeast {F : IntermediateField K L | a ∈ F} K⟮a⟯ :=
  ⟨mem_adjoin_simple_self K a, fun _ hF => adjoin_simple_le_iff.2 hF⟩

theorem ring_le_field (a : L) : ring K a ≤ (K⟮a⟯).toSubalgebra :=
  (ring_least a).2 (mem_adjoin_simple_self K a)

theorem eval_mem (a : L) (f : K[X]) : aeval a f ∈ K⟮a⟯ := ring_le_field a ⟨f, rfl⟩

/-- Step 1. `a` is algebraic exactly if the kernel of the evaluation is not zero. -/
theorem algebraic_iff_ker (a : L) :
    IsAlgebraic K a ↔ RingHom.ker ((aeval a : K[X] →ₐ[K] L) : K[X] →+* L) ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  exact ⟨fun ⟨p, h0, hp⟩ => ⟨p, hp, h0⟩, fun ⟨p, hp, h0⟩ => ⟨p, h0, hp⟩⟩

/-! ### Step 2: the kernel is zero -/

section Transcendental

variable {a : L} (ha : Transcendental K a)
include ha

theorem eval_ne_zero {q : K[X]} (hq : q ≠ 0) : aeval a q ≠ 0 := fun h => ha ⟨q, hq, h⟩

theorem eval_injective : Function.Injective (aeval a : K[X] →ₐ[K] L) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h
  exact eval_ne_zero ha h hf

theorem restrict_bijective :
    Function.Bijective (aeval a : K[X] →ₐ[K] L).rangeRestrict :=
  ⟨fun _ _ h => eval_injective ha (congrArg Subtype.val h),
    (aeval a : K[X] →ₐ[K] L).rangeRestrict_surjective⟩

omit ha in
/-- `X` has no inverse, since `X g` has positive degree for `g ≠ 0`. -/
theorem polynomials_not_field : ¬ IsField K[X] := by
  intro h
  obtain ⟨g, hg⟩ := h.mul_inv_cancel (X_ne_zero (R := K))
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have := congrArg natDegree hg
  rw [natDegree_X_mul hg0, natDegree_one] at this
  omega

theorem ring_not_field : ¬ IsField (ring K a) := fun h =>
  polynomials_not_field
    ((AlgEquiv.ofBijective _ (restrict_bijective ha)).toMulEquiv.isField h)

/-- The value of a fraction does not depend on how the fraction is written. -/
theorem value_well_defined {p q p₁ q₁ : K[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0)
    (h : p * q₁ = p₁ * q) : aeval a p / aeval a q = aeval a p₁ / aeval a q₁ := by
  rw [div_eq_div_iff (eval_ne_zero ha hq) (eval_ne_zero ha hq₁), ← map_mul, ← map_mul, h]

omit ha in
/-- The rule `p/q ↦ p(a)/q(a)`, first on the reduced form of the fraction. -/
noncomputable def value (a : L) (x : RatFunc K) : L := aeval a x.num / aeval a x.denom

theorem value_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    value a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
      = aeval a p / aeval a q := by
  have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  set x := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hx
  have hd' : algebraMap K[X] (RatFunc K) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  refine value_well_defined ha x.denom_ne_zero hq ?_
  apply RatFunc.algebraMap_injective K
  rw [map_mul, map_mul, ← div_eq_div_iff hd' hq', RatFunc.num_div_denom]

omit ha in
theorem exists_fraction (x : RatFunc K) : ∃ p q : K[X], q ≠ 0 ∧
    x = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
  ⟨x.num, x.denom, x.denom_ne_zero, x.num_div_denom.symm⟩

theorem value_poly (f : K[X]) : value a (algebraMap K[X] (RatFunc K) f) = aeval a f := by
  simpa using value_div ha f one_ne_zero

theorem value_mul (x y : RatFunc K) : value a (x * y) = value a x * value a y := by
  obtain ⟨p, q, hq, rfl⟩ := exists_fraction x
  obtain ⟨r, s, hs, rfl⟩ := exists_fraction y
  rw [div_mul_div_comm, ← map_mul, ← map_mul, value_div ha _ (mul_ne_zero hq hs),
    value_div ha _ hq, value_div ha _ hs, map_mul, map_mul, div_mul_div_comm]

theorem value_add (x y : RatFunc K) : value a (x + y) = value a x + value a y := by
  obtain ⟨p, q, hq, rfl⟩ := exists_fraction x
  obtain ⟨r, s, hs, rfl⟩ := exists_fraction y
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hs),
    ← map_mul, ← map_mul, ← map_mul, ← map_add, value_div ha _ (mul_ne_zero hq hs),
    value_div ha _ hq, value_div ha _ hs, map_add, map_mul, map_mul, map_mul,
    div_add_div _ _ (eval_ne_zero ha hq) (eval_ne_zero ha hs)]

/-- The rule is a homomorphism of rings from the rational functions to `L`. -/
noncomputable def valueHom : RatFunc K →+* L where
  toFun := value a
  map_one' := by simpa using value_poly ha 1
  map_zero' := by simpa using value_poly ha 0
  map_mul' := value_mul ha
  map_add' := value_add ha

theorem value_injective : Function.Injective (valueHom ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, q, hq, rfl⟩ := exists_fraction x
  have h : aeval a p / aeval a q = 0 := (value_div ha p hq).symm.trans hx
  have hp : p = 0 := by
    by_contra h0
    exact div_ne_zero (eval_ne_zero ha h0) (eval_ne_zero ha hq) h
  simp [hp]

omit ha in
theorem value_mem (x : RatFunc K) : value a x ∈ K⟮a⟯ :=
  div_mem (eval_mem a _) (eval_mem a _)

/-- The image is a field that contains `K` and `a`, so it is all of `K(a)`. -/
theorem value_onto {y : L} (hy : y ∈ K⟮a⟯) : ∃ x : RatFunc K, value a x = y := by
  let F : IntermediateField K L := (valueHom ha).fieldRange.toIntermediateField fun c : K =>
    ⟨algebraMap K[X] (RatFunc K) (C c), (value_poly ha (C c)).trans (aeval_C a c)⟩
  have haF : a ∈ F := ⟨algebraMap K[X] (RatFunc K) X, (value_poly ha X).trans (aeval_X a)⟩
  exact (field_least a).2 (show F ∈ {F : IntermediateField K L | a ∈ F} from haF) hy

/-- The isomorphism from the rational functions to `K(a)`. -/
noncomputable def ratEquiv : RatFunc K ≃+* K⟮a⟯ :=
  RingEquiv.ofBijective ((valueHom ha).codRestrict K⟮a⟯ value_mem)
    ⟨fun _ _ h => value_injective ha (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := value_onto ha y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem ratEquiv_poly (f : K[X]) :
    (ratEquiv ha (algebraMap K[X] (RatFunc K) f) : L) = aeval a f := value_poly ha f

/-- A homomorphism that extends the evaluation must send `p/q` to `p(a)/q(a)`. -/
theorem ratEquiv_unique (ψ : RatFunc K →+* K⟮a⟯)
    (hψ : ∀ f : K[X], (ψ (algebraMap K[X] (RatFunc K) f) : L) = aeval a f) :
    ψ = (ratEquiv ha : RatFunc K →+* K⟮a⟯) := by
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_fraction x
  have h : (ratEquiv ha (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) : L)
      = aeval a p / aeval a q := value_div ha p hq
  rw [map_div₀, IntermediateField.coe_div, hψ, hψ]
  exact h.symm

/-- The powers of `a` are independent, so `K(a)` has no finite basis. -/
theorem infinite_degree : ¬ FiniteDimensional K K⟮a⟯ := by
  intro hfin
  let g : K[X] →ₗ[K] K⟮a⟯ :=
    ((aeval a : K[X] →ₐ[K] L).toLinearMap).codRestrict K⟮a⟯.toSubalgebra.toSubmodule (eval_mem a)
  have hg : LinearMap.ker g = ⊥ :=
    LinearMap.ker_eq_bot.2 fun _ _ h => eval_injective ha (congrArg Subtype.val h)
  have hli := (basisMonomials K).linearIndependent.map' g hg
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

end Transcendental

/-! ### Steps 3 to 5: the kernel is not zero -/

/-- Step 3. The kernel consists of the multiples of exactly one monic polynomial. -/
theorem exists_unique_generator {a : L} (ha : IsAlgebraic K a) : ∃! m : K[X], Generates a m := by
  have hI := (algebraic_iff_ker a).1 ha
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal
    (RingHom.ker ((aeval a : K[X] →ₐ[K] L) : K[X] →+* L))).principal
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hI (by simpa using hg)
  have hmem (f : K[X]) : aeval a f = 0 ↔ g ∣ f := by
    rw [← Ideal.mem_span_singleton]
    exact SetLike.ext_iff.1 hg f
  have hu : IsUnit (C g.leadingCoeff⁻¹) :=
    isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg0)))
  refine ⟨g * C g.leadingCoeff⁻¹, ⟨monic_mul_leadingCoeff_inv hg0, fun f => ?_⟩, ?_⟩
  · rw [hmem, hu.mul_right_dvd]
  · rintro m ⟨hm, hmf⟩
    refine eq_of_monic_of_associated hm (monic_mul_leadingCoeff_inv hg0)
      (associated_of_dvd_dvd ?_ ?_)
    · rw [← hmf, hmem, hu.dvd_mul_right]
    · rw [hu.mul_right_dvd, ← hmem, hmf]

section Algebraic

variable {a : L} {m : K[X]} (hm : Generates a m)
include hm

theorem root : aeval a m = 0 := (hm.2 m).2 dvd_rfl

theorem smallest {f : K[X]} (hf : f ≠ 0) (h : aeval a f = 0) : m.natDegree ≤ f.natDegree :=
  natDegree_le_of_dvd ((hm.2 f).1 h) hf

/-- `m` is not constant, since a nonzero constant does not vanish at `a`. -/
theorem not_unit : ¬ IsUnit m := by
  intro h
  obtain ⟨c, hc, hcm⟩ := isUnit_iff.1 h
  have h0 := root hm
  rw [← hcm, aeval_C, map_eq_zero] at h0
  exact hc.ne_zero h0

/-- If one factor of `m` vanishes at `a`, the other factor is constant. -/
theorem factor_unit {g h : K[X]} (hgh : m = g * h) (hg : aeval a g = 0) : IsUnit h := by
  have hm0 : g * h ≠ 0 := hgh ▸ hm.1.ne_zero
  have hle := smallest hm (left_ne_zero_of_mul hm0) hg
  rw [hgh, natDegree_mul (left_ne_zero_of_mul hm0) (right_ne_zero_of_mul hm0)] at hle
  exact isUnit_iff_degree_eq_zero.2
    ((degree_eq_iff_natDegree_eq (right_ne_zero_of_mul hm0)).2 (by simp at hle; exact hle))

/-- Step 3. `m` is irreducible. -/
theorem irreducible : Irreducible m := by
  refine ⟨not_unit hm, fun {g h} hgh => ?_⟩
  have h0 : aeval a g * aeval a h = 0 := by rw [← map_mul, ← hgh, root hm]
  rcases mul_eq_zero.1 h0 with hg | hh
  · exact Or.inr (factor_unit hm hgh hg)
  · exact Or.inl (factor_unit hm (hgh.trans (mul_comm g h)) hh)

theorem ker_eq :
    RingHom.ker ((aeval a : K[X] →ₐ[K] L).rangeRestrict : K[X] →+* ring K a) = Ideal.span {m} := by
  ext f
  rw [Ideal.mem_span_singleton, ← hm.2, RingHom.mem_ker, Subtype.ext_iff]
  rfl

/-- Step 4. `K[X]/(m) ≅ K[a]` by the first isomorphism theorem. -/
noncomputable def quotientEquiv : (K[X] ⧸ Ideal.span {m}) ≃ₐ[K] ring K a :=
  (Ideal.quotientEquivAlgOfEq K (ker_eq hm).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (aeval a : K[X] →ₐ[K] L).rangeRestrict_surjective)

theorem quotientEquiv_mk (f : K[X]) :
    (quotientEquiv hm (Ideal.Quotient.mk _ f) : L) = aeval a f := rfl

/-- Step 4. `K[a]` is a field, as the quotient by an irreducible polynomial is one. -/
theorem ring_field : IsField (ring K a) := by
  have hmax : (Ideal.span {m}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible hm)
  exact (quotientEquiv hm).symm.toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax)

omit hm in
/-- If `K[a]` is a field, it is `K(a)`: it contains `K` and `a` and lies in `K(a)`. -/
theorem ring_eq_field_of (h : IsField (ring K a)) : ring K a = K⟮a⟯.toSubalgebra := by
  refine le_antisymm (ring_le_field a) ?_
  let F : IntermediateField K L := (ring K a).toIntermediateField' h
  exact (field_least a).2 (show F ∈ {F : IntermediateField K L | a ∈ F} from (ring_least a).1)

theorem ring_eq_field : ring K a = K⟮a⟯.toSubalgebra := ring_eq_field_of (ring_field hm)

/-- Step 5. The powers below the degree are independent. -/
theorem powers_independent :
    LinearIndependent K fun i : Fin m.natDegree => (⟨a ^ (i : ℕ), pow_mem
      (mem_adjoin_simple_self K a) _⟩ : K⟮a⟯) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let r : K[X] := ∑ i : Fin m.natDegree, C (c i) * X ^ (i : ℕ)
  have hr : aeval a r = 0 := by
    have := congrArg (Subtype.val : K⟮a⟯ → L) hc
    simpa [r, Algebra.smul_def] using this
  have hdeg : r.degree < m.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  have hr0 : r = 0 := by
    by_contra h0
    have := smallest hm h0 hr
    rw [degree_eq_natDegree h0] at hdeg
    exact absurd (by exact_mod_cast hdeg : r.natDegree < m.natDegree) (not_lt.2 this)
  intro i
  have := congrArg (fun f : K[X] => f.coeff (i : ℕ)) hr0
  simpa [r, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this

/-- Step 5. Division with remainder: the powers below the degree span `K(a)`. -/
theorem powers_span :
    ⊤ ≤ Submodule.span K (Set.range fun i : Fin m.natDegree => (⟨a ^ (i : ℕ), pow_mem
      (mem_adjoin_simple_self K a) _⟩ : K⟮a⟯)) := by
  rintro ⟨y, hy⟩ -
  obtain ⟨f, rfl⟩ : y ∈ ring K a := by rw [ring_eq_field hm]; exact hy
  have hfr : aeval a f = aeval a (f %ₘ m) := by
    conv_lhs => rw [← modByMonic_add_div f m]
    rw [map_add, map_mul, root hm, zero_mul, add_zero]
  have hdeg : (f %ₘ m).natDegree < m.natDegree :=
    natDegree_modByMonic_lt f hm.1 fun h => not_unit hm (h ▸ isUnit_one)
  have hsum : (⟨aeval a f, hy⟩ : K⟮a⟯) = ∑ i : Fin m.natDegree, (f %ₘ m).coeff i •
      (⟨a ^ (i : ℕ), pow_mem (mem_adjoin_simple_self K a) _⟩ : K⟮a⟯) := by
    apply Subtype.ext
    change aeval a f = _
    rw [hfr, aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range
      (fun i => (f %ₘ m).coeff i • a ^ i)]
    simp
  exact hsum ▸ Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Step 5. The basis `1, a, …, a^(n-1)` of `K(a)`, where `n` is the degree of `m`. -/
noncomputable def powers : Module.Basis (Fin m.natDegree) K K⟮a⟯ :=
  Module.Basis.mk (powers_independent hm) (powers_span hm)

theorem powers_apply (i : Fin m.natDegree) : (powers hm i : L) = a ^ (i : ℕ) := by
  simp [powers]

theorem finite_field : FiniteDimensional K K⟮a⟯ := Module.Finite.of_basis (powers hm)

theorem degree_eq : Module.finrank K K⟮a⟯ = m.natDegree := by
  simpa using Module.finrank_eq_card_basis (powers hm)

end Algebraic

/-- `fld.extensions.one-element.proof`. The transcendental case, the algebraic case, and the three
equivalent conditions. -/
theorem one_element (a : L) :
    (IsLeast {A : Subalgebra K L | a ∈ A} (ring K a) ∧
      IsLeast {F : IntermediateField K L | a ∈ F} K⟮a⟯) ∧
    (Transcendental K a →
      Function.Bijective (aeval a : K[X] →ₐ[K] L).rangeRestrict ∧
      (∃ φ : RatFunc K ≃+* K⟮a⟯,
        (∀ f : K[X], (φ (algebraMap K[X] (RatFunc K) f) : L) = aeval a f) ∧
        ∀ ψ : RatFunc K →+* K⟮a⟯,
          (∀ f : K[X], (ψ (algebraMap K[X] (RatFunc K) f) : L) = aeval a f) →
            ψ = (φ : RatFunc K →+* K⟮a⟯)) ∧
      ¬ IsField (ring K a) ∧ ¬ FiniteDimensional K K⟮a⟯) ∧
    (IsAlgebraic K a →
      ∃! m : K[X], (m.Monic ∧ ∀ f : K[X], aeval a f = 0 ↔ m ∣ f)) ∧
    (∀ m : K[X], (m.Monic ∧ ∀ f : K[X], aeval a f = 0 ↔ m ∣ f) →
      Irreducible m ∧
      (∀ f : K[X], f ≠ 0 → aeval a f = 0 → m.natDegree ≤ f.natDegree) ∧
      (∃ e : (K[X] ⧸ Ideal.span {m}) ≃ₐ[K] ring K a,
        ∀ f : K[X], (e (Ideal.Quotient.mk _ f) : L) = aeval a f) ∧
      IsField (ring K a) ∧ ring K a = K⟮a⟯.toSubalgebra ∧
      FiniteDimensional K K⟮a⟯ ∧ Module.finrank K K⟮a⟯ = m.natDegree ∧
      ∃ b : Module.Basis (Fin m.natDegree) K K⟮a⟯, ∀ i, (b i : L) = a ^ (i : ℕ)) ∧
    (IsAlgebraic K a ↔ IsField (ring K a)) ∧
    (IsAlgebraic K a ↔ FiniteDimensional K K⟮a⟯) := by
  refine ⟨⟨ring_least a, field_least a⟩, fun ha => ⟨restrict_bijective ha,
    ⟨ratEquiv ha, ratEquiv_poly ha, ratEquiv_unique ha⟩, ring_not_field ha, infinite_degree ha⟩,
    exists_unique_generator, fun m hm => ⟨irreducible hm, fun _ => smallest hm,
      ⟨quotientEquiv hm, quotientEquiv_mk hm⟩, ring_field hm, ring_eq_field hm, finite_field hm,
      degree_eq hm, powers hm, powers_apply hm⟩, ⟨fun ha => ?_, fun h => ?_⟩,
    ⟨fun ha => ?_, fun h => ?_⟩⟩
  · obtain ⟨m, hm, -⟩ := exists_unique_generator ha
    exact ring_field hm
  · by_contra ha
    exact ring_not_field ha h
  · obtain ⟨m, hm, -⟩ := exists_unique_generator ha
    exact finite_field hm
  · by_contra ha
    exact infinite_degree ha h

end Arche.Lessons.First.W7Extensions.OneElement
