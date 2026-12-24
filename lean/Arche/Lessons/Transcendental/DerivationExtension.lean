import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Extending a derivation `M → L` to `M(x)`. A subfield `M` of `L` is written as a field `M` with
an algebra structure `M → L`. -/

namespace Arche.Lessons.Transcendental.DerivationExtension
open Polynomial IntermediateField

variable {M L : Type*} [Field M] [Field L] [Algebra M L]

/-- `f^D(x) = ∑ D(a_i) x^i` for `f = ∑ a_i T^i`. -/
noncomputable def coeffD (D : Derivation ℤ M L) (x : L) : M[X] →+ L where
  toFun f := f.sum fun i a => D a * x ^ i
  map_zero' := sum_zero_index _
  map_add' f g := sum_add_index f g _ (by simp) (by intros; rw [map_add, add_mul])

lemma coeffD_monomial (D : Derivation ℤ M L) (x : L) (n : ℕ) (a : M) :
    coeffD D x (monomial n a) = D a * x ^ n := by
  exact sum_monomial_index (f := fun i a => D a * x ^ i) a (by simp)

/-- `(fg)^D = f g^D + g f^D`. -/
lemma coeffD_mul (D : Derivation ℤ M L) (x : L) (f g : M[X]) :
    coeffD D x (f * g) = aeval x f * coeffD D x g + aeval x g * coeffD D x f := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
  | monomial n a =>
    induction g using Polynomial.induction_on' with
    | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
    | monomial k b =>
      rw [monomial_mul_monomial, coeffD_monomial, coeffD_monomial, coeffD_monomial, D.leibniz,
        aeval_monomial, aeval_monomial, Algebra.smul_def, Algebra.smul_def]
      ring

/-- The value `f^D(x) + f'(x) u` that `f(x)` must get. -/
noncomputable def val (D : Derivation ℤ M L) (x u : L) (f : M[X]) : L :=
  coeffD D x f + aeval x (derivative f) * u

lemma val_add (D : Derivation ℤ M L) (x u : L) (f g : M[X]) :
    val D x u (f + g) = val D x u f + val D x u g := by simp only [val, map_add]; ring

lemma val_sub (D : Derivation ℤ M L) (x u : L) (f g : M[X]) :
    val D x u (f - g) = val D x u f - val D x u g := by simp only [val, map_sub]; ring

lemma val_mul (D : Derivation ℤ M L) (x u : L) (f g : M[X]) :
    val D x u (f * g) = aeval x f * val D x u g + aeval x g * val D x u f := by
  simp only [val, coeffD_mul, derivative_mul, map_add, map_mul]; ring

lemma val_C (D : Derivation ℤ M L) (x u : L) (a : M) : val D x u (C a) = D a := by
  rw [val, ← monomial_zero_left, coeffD_monomial, monomial_zero_left, derivative_C]; simp

lemma val_X (D : Derivation ℤ M L) (x u : L) : val D x u X = u := by
  rw [val, ← monomial_one_one_eq_X, coeffD_monomial, monomial_one_one_eq_X, derivative_X]; simp

/-- `f(x)` as an element of `M(x)`. -/
lemma coe_aeval (x : L) (f : M[X]) :
    ((aeval (AdjoinSimple.gen M x) f : M⟮x⟯) : L) = aeval x f := by
  rw [← IntermediateField.coe_val, ← aeval_algHom_apply]; rfl

/-- `D'` extends `D`. -/
def Extends {x : L} (D : Derivation ℤ M L) (D' : Derivation ℤ M⟮x⟯ L) : Prop :=
  ∀ a : M, D' (algebraMap M M⟮x⟯ a) = D a

/-- Step 1, the formula: `D'(f(x)) = f^D(x) + f'(x) D'(x)`. -/
lemma formula {x : L} {D : Derivation ℤ M L} {D' : Derivation ℤ M⟮x⟯ L} (h : Extends D D')
    (f : M[X]) : D' (aeval (AdjoinSimple.gen M x) f) = val D x (D' (AdjoinSimple.gen M x)) f := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C, h, val_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, val_add]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc, map_mul, D'.leibniz, hn, val_mul D x _ (C a * X ^ n) X, aeval_X, val_X, aeval_X,
      Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, coe_aeval, AdjoinSimple.coe_gen]

/-- Every element of `M(x)` is a quotient of two polynomials in `x`. -/
lemma exists_fraction {x : L} (z : M⟮x⟯) :
    ∃ f g : M[X], aeval x g ≠ 0 ∧ (z : L) * aeval x g = aeval x f := by
  obtain ⟨f, g, h⟩ := (mem_adjoin_simple_iff M _).mp z.2
  by_cases hg : aeval x g = 0
  · exact ⟨0, 1, by simp, by simp [h, hg]⟩
  · exact ⟨f, g, hg, by rw [h, div_mul_cancel₀ _ hg]⟩

/-- Step 1, the quotient rule in the form `D'(z) = (D'(f(x)) - z D'(g(x))) / g(x)`. -/
lemma quotient_rule {x : L} {D : Derivation ℤ M L} {D' : Derivation ℤ M⟮x⟯ L} (h : Extends D D')
    {z : M⟮x⟯} {f g : M[X]} (hg : aeval x g ≠ 0) (hz : (z : L) * aeval x g = aeval x f) :
    D' z = (val D x (D' (AdjoinSimple.gen M x)) f
      - z * val D x (D' (AdjoinSimple.gen M x)) g) / aeval x g := by
  have hz' : aeval (AdjoinSimple.gen M x) f = z * aeval (AdjoinSimple.gen M x) g :=
    Subtype.ext (by rw [IntermediateField.coe_mul, coe_aeval, coe_aeval, hz])
  have := congrArg D' hz'
  rw [D'.leibniz, formula h, formula h, Algebra.smul_def, Algebra.smul_def,
    IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, coe_aeval] at this
  rw [eq_div_iff hg, this]; ring

/-- Step 1: `D'` is determined by `D` and `D'(x)`. -/
lemma unique {x : L} {D : Derivation ℤ M L} {D₁ D₂ : Derivation ℤ M⟮x⟯ L} (h₁ : Extends D D₁)
    (h₂ : Extends D D₂) (h : D₁ (AdjoinSimple.gen M x) = D₂ (AdjoinSimple.gen M x)) : D₁ = D₂ := by
  refine Derivation.ext fun z => ?_
  obtain ⟨f, g, hg, hz⟩ := exists_fraction z
  rw [quotient_rule h₁ hg hz, quotient_rule h₂ hg hz, h]

/-- Step 1: a relation `g(x) = 0` gives the condition `g^D(x) + g'(x) D'(x) = 0`. -/
lemma necessary {x : L} {D : Derivation ℤ M L} {D' : Derivation ℤ M⟮x⟯ L} (h : Extends D D')
    {g : M[X]} (hg : aeval x g = 0) : val D x (D' (AdjoinSimple.gen M x)) g = 0 := by
  have : aeval (AdjoinSimple.gen M x) g = 0 := Subtype.ext (by rw [coe_aeval, hg]; rfl)
  rw [← formula h, this, map_zero]

/-- Step 2: if every relation of `x` stays true after differentiation with `x ↦ u`, then there is
a derivation on `M(x)` that extends `D` and maps `x` to `u`. -/
theorem exists_of_condition (D : Derivation ℤ M L) (x u : L)
    (hu : ∀ g : M[X], aeval x g = 0 → val D x u g = 0) :
    ∃ D' : Derivation ℤ M⟮x⟯ L, Extends D D' ∧ D' (AdjoinSimple.gen M x) = u := by
  choose N Q hQ hNQ using exists_fraction (M := M) (x := x)
  let V : M⟮x⟯ → L := fun z => (val D x u (N z) - z * val D x u (Q z)) / aeval x (Q z)
  -- the value does not depend on the way to write the fraction
  have hV (z : M⟮x⟯) (f g : M[X]) (hg : aeval x g ≠ 0) (hz : (z : L) * aeval x g = aeval x f) :
      V z = (val D x u f - z * val D x u g) / aeval x g := by
    have h0 := hu (N z * g - f * Q z) (by
      rw [map_sub, map_mul, map_mul, ← hNQ, ← hz]; ring)
    rw [val_sub, val_mul, val_mul, ← hNQ, ← hz] at h0
    change (_ : L) / _ = _
    rw [div_eq_div_iff (hQ z) hg]
    linear_combination h0
  have hadd (z w : M⟮x⟯) : V (z + w) = V z + V w := by
    rw [hV (z + w) (N z * Q w + N w * Q z) (Q z * Q w)
      (by rw [map_mul]; exact mul_ne_zero (hQ z) (hQ w))
      (by rw [map_add, map_mul, map_mul, map_mul, ← hNQ, ← hNQ, IntermediateField.coe_add]; ring)]
    have h1 := hQ z
    have h2 := hQ w
    simp only [V, val_add, val_mul, map_mul, IntermediateField.coe_add, ← hNQ]
    field_simp
    ring
  have hmul (z w : M⟮x⟯) : V (z * w) = z • V w + w • V z := by
    rw [hV (z * w) (N z * N w) (Q z * Q w)
      (by rw [map_mul]; exact mul_ne_zero (hQ z) (hQ w))
      (by rw [map_mul, map_mul, ← hNQ, ← hNQ, IntermediateField.coe_mul]; ring)]
    have h1 := hQ z
    have h2 := hQ w
    simp only [V, val_mul, map_mul, IntermediateField.coe_mul, ← hNQ, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
    ring
  refine ⟨Derivation.mk' (AddMonoidHom.mk' V hadd).toIntLinearMap hmul, fun a => ?_, ?_⟩
  · change V _ = _
    rw [hV _ (C a) 1 (by simp) (by rw [map_one, mul_one, aeval_C]; rfl), val_C, ← C_1, val_C]
    simp
  · change V _ = _
    rw [hV _ X 1 (by simp) (by simp), val_X, ← C_1, val_C]
    simp

/-- Step 3: for an algebraic `x` with the minimal polynomial `f`, exactly the `u` with
`f^D(x) + f'(x) u = 0` are allowed. -/
lemma allowed_iff (D : Derivation ℤ M L) (x u : L) :
    (∃ D' : Derivation ℤ M⟮x⟯ L, Extends D D' ∧ D' (AdjoinSimple.gen M x) = u) ↔
      val D x u (minpoly M x) = 0 := by
  constructor
  · rintro ⟨D', h, rfl⟩
    exact necessary h (minpoly.aeval M x)
  · intro h
    refine exists_of_condition D x u fun g hg => ?_
    obtain ⟨k, rfl⟩ := minpoly.dvd M x hg
    rw [val_mul, h, minpoly.aeval, mul_zero, zero_mul, add_zero]

/-- Step 3: the minimal polynomial `f` of an element that is not separable has `f' = 0`. In some
extension `f` has a multiple root `y`, so `f`, the minimal polynomial of `y` up to a factor,
divides `f'`, which has a smaller degree. -/
lemma derivative_eq_zero {x : L} (hx : IsAlgebraic M x) (hs : ¬ IsSeparable M x) :
    derivative (minpoly M x) = 0 := by
  have irr := minpoly.irreducible hx.isIntegral
  obtain ⟨y, hy, hy'⟩ : ∃ y : AlgebraicClosure M, aeval y (minpoly M x) = 0 ∧
      aeval y (derivative (minpoly M x)) = 0 := by
    by_contra! h
    refine hs ((separable_def _).mpr
      (isCoprime_of_irreducible_dvd (fun h => irr.ne_zero h.1) fun g hg h1 h2 => ?_))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure M) g
      (degree_pos_of_irreducible hg).ne'
    exact h y (aeval_eq_zero_of_dvd_aeval_eq_zero h1 hy) (aeval_eq_zero_of_dvd_aeval_eq_zero h2 hy)
  have hf := minpoly.eq_of_irreducible_of_monic irr hy (minpoly.monic hx.isIntegral)
  have hd : minpoly M x ∣ derivative (minpoly M x) := by
    have := minpoly.dvd M y hy'
    rwa [← hf] at this
  by_contra h0
  exact (natDegree_le_of_dvd hd h0).not_gt
    (natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne')

/-- `fld.transcendental.derivation-extension.proof`. Let `D : M → L` be a derivation and `x ∈ L`.
(a) If `x` is transcendental over `M`, then for every `u` exactly one derivation on `M(x)` extends
`D` and maps `x` to `u`. (b) If `x` is separable over `M`, exactly one derivation on `M(x)` extends
`D`. (c) If `x` is algebraic and not separable and `D = 0`, then for every `u` exactly one
derivation on `M(x)` extends `D` and maps `x` to `u`. -/
theorem derivation_extension (D : Derivation ℤ M L) (x : L) :
    (Transcendental M x → ∀ u : L,
      ∃! D' : Derivation ℤ M⟮x⟯ L, Extends D D' ∧ D' (AdjoinSimple.gen M x) = u) ∧
    (IsAlgebraic M x → IsSeparable M x → ∃! D' : Derivation ℤ M⟮x⟯ L, Extends D D') ∧
    (IsAlgebraic M x → ¬ IsSeparable M x → D = 0 → ∀ u : L,
      ∃! D' : Derivation ℤ M⟮x⟯ L, Extends D D' ∧ D' (AdjoinSimple.gen M x) = u) := by
  refine ⟨fun hx u => ?_, fun _ hs => ?_, fun hx hs hD u => ?_⟩
  · obtain ⟨D', h, h'⟩ := exists_of_condition D x u fun g hg => by
      rw [transcendental_iff.mp hx g hg]; simp [val]
    exact ⟨D', ⟨h, h'⟩, fun D₂ h₂ => unique h₂.1 h (h₂.2.trans h'.symm)⟩
  · have h0 : aeval x (derivative (minpoly M x)) ≠ 0 :=
      Separable.aeval_derivative_ne_zero hs (minpoly.aeval M x)
    obtain ⟨D', h, -⟩ := (allowed_iff D x (-coeffD D x (minpoly M x) /
      aeval x (derivative (minpoly M x)))).mpr (by
        rw [val, mul_div_cancel₀ _ h0, add_neg_cancel])
    refine ⟨D', h, fun D₂ h₂ => unique h₂ h (mul_left_cancel₀ h0 ?_)⟩
    have e1 := necessary h (minpoly.aeval M x)
    have e2 := necessary h₂ (minpoly.aeval M x)
    exact add_left_cancel (e2.trans e1.symm)
  · obtain ⟨D', h, h'⟩ := (allowed_iff D x u).mpr (by
      rw [val, derivative_eq_zero hx hs, hD]; simp [coeffD, Polynomial.sum])
    exact ⟨D', ⟨h, h'⟩, fun D₂ h₂ => unique h₂.1 h (h₂.2.trans h'.symm)⟩

end Arche.Lessons.Transcendental.DerivationExtension
