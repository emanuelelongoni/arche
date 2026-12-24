import Arche.Lessons.First.W7Extensions.OneElement
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Four ways to recognise a minimal polynomial, and the degree over a larger base

Certifies `fld.extensions.minimal-polynomial.proof` and `fld.extensions.larger-base.proof`.
The generator `m` is the one of `fld.extensions.one-element`. Mathlib's `minpoly` is only a name
for it: `generates_minpoly` and `eq_minpoly` make the connection.
-/

namespace Arche.Lessons.First.W7Extensions.MinimalPolynomial

open Polynomial IntermediateField OneElement

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Mathlib's `minpoly` is the monic generator of the polynomials that vanish at `a`. -/
theorem generates_minpoly {a : L} (ha : IsAlgebraic K a) : Generates a (minpoly K a) :=
  ⟨minpoly.monic ha.isIntegral, fun _ => (minpoly.dvd_iff).symm⟩

theorem eq_minpoly {a : L} {m : K[X]} (hm : Generates a m) : m = minpoly K a := by
  have ha : IsAlgebraic K a := ⟨m, hm.1.ne_zero, root hm⟩
  exact (exists_unique_generator ha).unique hm (generates_minpoly ha)

/-- The degree of `K(a)` is the degree of the minimal polynomial. -/
theorem finrank_eq {a : L} (ha : IsAlgebraic K a) :
    Module.finrank K K⟮a⟯ = (minpoly K a).natDegree := degree_eq (generates_minpoly ha)

/-- If `p = m h` with `p` and `m` monic and `deg p ≤ deg m`, then `h = 1` and `p = m`. -/
theorem eq_of_factor {p m h : K[X]} (hp : p.Monic) (hm : m.Monic) (hph : p = m * h)
    (hdeg : p.natDegree ≤ m.natDegree) : p = m := by
  have hh : h.Monic := hm.of_mul_monic_left (hph ▸ hp)
  have h0 : h.natDegree = 0 := by
    rw [hph, hm.natDegree_mul hh] at hdeg
    omega
  rw [hph, hh.natDegree_eq_zero.1 h0, mul_one]

section

variable {a : L} {p m : K[X]} (hp : p.Monic) (hpa : aeval a p = 0) (hm : Generates a m)
include hp hpa hm

/-- Step 2, condition (a). -/
theorem eq_of_least (h : ∀ f : K[X], f ≠ 0 → aeval a f = 0 → p.natDegree ≤ f.natDegree) :
    p = m := by
  obtain ⟨g, hg⟩ := (hm.2 p).1 hpa
  exact eq_of_factor hp hm.1 hg (h m hm.1.ne_zero (root hm))

/-- Step 2, condition (b). -/
theorem eq_of_divides (h : ∀ f : K[X], aeval a f = 0 → p ∣ f) : p = m := by
  obtain ⟨g, hg⟩ := (hm.2 p).1 hpa
  exact eq_of_factor hp hm.1 hg (natDegree_le_of_dvd (h m (root hm)) hm.1.ne_zero)

/-- Step 2, condition (c): the cofactor is constant, because `m` is not. -/
theorem eq_of_irreducible (h : Irreducible p) : p = m := by
  obtain ⟨g, hg⟩ := (hm.2 p).1 hpa
  have hu : IsUnit g := (h.isUnit_or_isUnit hg).resolve_left (not_unit hm)
  refine eq_of_factor hp hm.1 hg ?_
  rw [hg, natDegree_mul hm.1.ne_zero hu.ne_zero, natDegree_eq_zero_of_isUnit hu, add_zero]

/-- Step 2, condition (d). -/
theorem eq_of_degree (h : p.natDegree = Module.finrank K K⟮a⟯) : p = m := by
  obtain ⟨g, hg⟩ := (hm.2 p).1 hpa
  exact eq_of_factor hp hm.1 hg (h.trans (degree_eq hm)).le

end

/-- `fld.extensions.minimal-polynomial.proof`. For a monic polynomial `p` with `p(a) = 0` the four
conditions are equivalent, and each says that `p` is the minimal polynomial `minpoly K a`. -/
theorem minimal_polynomial (a : L) (p : K[X]) (hp : p.Monic) (hpa : aeval a p = 0) :
    [∀ f : K[X], f ≠ 0 → aeval a f = 0 → p.natDegree ≤ f.natDegree,
      ∀ f : K[X], aeval a f = 0 → p ∣ f,
      Irreducible p,
      p.natDegree = Module.finrank K K⟮a⟯].TFAE ∧
    (p = minpoly K a ↔ ∀ f : K[X], f ≠ 0 → aeval a f = 0 → p.natDegree ≤ f.natDegree) := by
  have ha : IsAlgebraic K a := ⟨p, hp.ne_zero, hpa⟩
  obtain ⟨m, hm, -⟩ := exists_unique_generator ha
  -- Step 1: `m` satisfies all four conditions.
  have ma : ∀ f : K[X], f ≠ 0 → aeval a f = 0 → m.natDegree ≤ f.natDegree := fun _ => smallest hm
  have mb : ∀ f : K[X], aeval a f = 0 → m ∣ f := fun f => (hm.2 f).1
  have mc : Irreducible m := irreducible hm
  have md : m.natDegree = Module.finrank K K⟮a⟯ := (degree_eq hm).symm
  -- Step 2: each condition makes `p` equal to `m`.
  constructor
  · tfae_have 1 → 2 := fun h => by rw [eq_of_least hp hpa hm h]; exact mb
    tfae_have 2 → 3 := fun h => by rw [eq_of_divides hp hpa hm h]; exact mc
    tfae_have 3 → 4 := fun h => by rw [eq_of_irreducible hp hpa hm h]; exact md
    tfae_have 4 → 1 := fun h => by rw [eq_of_degree hp hpa hm h]; exact ma
    tfae_finish
  · rw [← eq_minpoly hm]
    exact ⟨fun h => h ▸ ma, eq_of_least hp hpa hm⟩

/-! ### The larger base -/

section LargerBase

variable (M : IntermediateField K L) {a : L} (ha : IsAlgebraic K a)
include ha

/-- Step 1. The equation over `K` is an equation over `M`. -/
theorem algebraic_over : IsAlgebraic M a :=
  ⟨(minpoly K a).map (algebraMap K M),
    ((generates_minpoly ha).1.map _).ne_zero, by
      rw [aeval_map_algebraMap, root (generates_minpoly ha)]⟩

/-- Step 1. The minimal polynomial over `M` divides the one over `K`. -/
theorem divides : minpoly M a ∣ (minpoly K a).map (algebraMap K M) :=
  ((generates_minpoly (algebraic_over M ha)).2 _).1 (by
    rw [aeval_map_algebraMap, root (generates_minpoly ha)])

/-- Step 2. The degree does not grow. -/
theorem degree_le : Module.finrank M M⟮a⟯ ≤ Module.finrank K K⟮a⟯ := by
  rw [finrank_eq ha, finrank_eq (algebraic_over M ha),
    ← natDegree_map (p := minpoly K a) (algebraMap K M)]
  exact natDegree_le_of_dvd (divides M ha) ((generates_minpoly ha).1.map _).ne_zero

end LargerBase

/-- `fld.extensions.larger-base.proof`, parts (a), (b) and (c). In (c) the field `M(a)` is regarded
as an extension of `K`. The degrees that occur are finite. -/
theorem larger_base (M : IntermediateField K L) (a : L) (ha : IsAlgebraic K a) :
    (IsAlgebraic M a ∧ minpoly M a ∣ (minpoly K a).map (algebraMap K M)) ∧
    (FiniteDimensional K K⟮a⟯ ∧ FiniteDimensional M M⟮a⟯ ∧
      Module.finrank M M⟮a⟯ ≤ Module.finrank K K⟮a⟯) ∧
    (FiniteDimensional K M →
      FiniteDimensional K (M⟮a⟯.restrictScalars K) ∧
      Module.finrank K (M⟮a⟯.restrictScalars K)
        ≤ Module.finrank K M * Module.finrank K K⟮a⟯) := by
  have hfin : FiniteDimensional M M⟮a⟯ := finite_field (generates_minpoly (algebraic_over M ha))
  refine ⟨⟨algebraic_over M ha, divides M ha⟩,
    ⟨finite_field (generates_minpoly ha), hfin, degree_le M ha⟩, fun hM => ?_⟩
  -- Step 3: the tower law, and the second step.
  have htower : Module.finrank K M * Module.finrank M M⟮a⟯ = Module.finrank K M⟮a⟯ :=
    Module.finrank_mul_finrank K M M⟮a⟯
  exact ⟨FiniteDimensional.trans K M M⟮a⟯,
    htower.symm.le.trans (Nat.mul_le_mul_left _ (degree_le M ha))⟩

end Arche.Lessons.First.W7Extensions.MinimalPolynomial
