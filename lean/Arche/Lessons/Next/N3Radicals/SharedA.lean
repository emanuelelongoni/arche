import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The cube root of unity `ω = (-1 + √-3)/2`, and automorphisms of a simple extension. -/

namespace Arche.Lessons.Next.N3Radicals.SharedA

open Polynomial IntermediateField Module

noncomputable section

/-- `ω = (-1 + √-3)/2`. -/
def ω : ℂ := (-1 + (√3 : ℝ) * Complex.I) / 2

theorem sqrt3 : (((√3 : ℝ) : ℂ)) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem omega_eq : ω ^ 2 + ω + 1 = 0 := by
  unfold ω
  linear_combination (1 / 4 * Complex.I ^ 2) * sqrt3 + 3 / 4 * Complex.I_sq

theorem omega_sq : ω ^ 2 = (-1 - (√3 : ℝ) * Complex.I) / 2 := by
  have h := omega_eq
  have e : ω = (-1 + (√3 : ℝ) * Complex.I) / 2 := rfl
  linear_combination h - e

theorem omega_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * omega_eq

theorem omega_im : ω.im = √3 / 2 := by simp [ω]

theorem omega_prim : IsPrimitiveRoot ω 3 := by
  have ne : ω ≠ 1 := fun h => by
    have := omega_eq
    rw [h] at this; norm_num at this
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime omega_cube ne ▸ IsPrimitiveRoot.orderOf ω

/-- The degree of `ℚ(μ)` for a primitive `n`-th root of unity. -/
theorem finrank_root {μ : ℂ} {n : ℕ} (h : IsPrimitiveRoot μ n) (hn : 0 < n) :
    finrank ℚ ℚ⟮μ⟯ = n.totient := by
  rw [adjoin.finrank (h.isIntegral hn).tower_top, ← cyclotomic_eq_minpoly_rat h hn,
    natDegree_cyclotomic]

/-- A monic polynomial of the degree of `a` with the root `a` is the minimal polynomial of `a`. -/
theorem minpoly_eq {F E : Type*} [Field F] [Field E] [Algebra F E] {a : E} {P : F[X]}
    (mon : P.Monic) (root : aeval a P = 0) (deg : P.natDegree ≤ finrank F F⟮a⟯) :
    minpoly F a = P := by
  have int : IsIntegral F a := ⟨P, mon, root⟩
  rw [adjoin.finrank int] at deg
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) mon (minpoly.dvd F a root) deg).symm

/-- The degree of `F(a)` is at most the degree of a polynomial with the root `a`. -/
theorem finrank_le {F E : Type*} [Field F] [Field E] [Algebra F E] {a : E} {P : F[X]}
    (mon : P.Monic) (root : aeval a P = 0) : finrank F F⟮a⟯ ≤ P.natDegree := by
  rw [adjoin.finrank ⟨P, mon, root⟩]
  exact natDegree_le_natDegree (minpoly.min F a mon root)

/-- An automorphism that sends `a` to another root `b` of its minimal polynomial in `F(a)`. -/
theorem exists_aut {F E : Type*} [Field F] [Field E] [Algebra F E] {a b : E}
    (int : IsIntegral F a) (hb : b ∈ F⟮a⟯) (root : aeval b (minpoly F a) = 0) :
    ∃ σ : F⟮a⟯ ≃ₐ[F] F⟮a⟯, (σ (AdjoinSimple.gen F a) : E) = b := by
  have := adjoin.finiteDimensional int
  let b' : F⟮a⟯ := ⟨b, hb⟩
  have root' : aeval b' (minpoly F a) = 0 := by
    apply Subtype.val_injective
    have := aeval_algHom_apply F⟮a⟯.val b' (minpoly F a)
    exact this.symm.trans root
  let φ : F⟮a⟯ →ₐ[F] F⟮a⟯ := (algHomAdjoinIntegralEquiv F int).symm
    ⟨b', (mem_aroots).mpr ⟨minpoly.ne_zero int, root'⟩⟩
  have hφ : φ (AdjoinSimple.gen F a) = b' := algHomAdjoinIntegralEquiv_symm_apply_gen F int _
  exact ⟨AlgEquiv.ofBijective φ (AlgHom.bijective φ), congrArg Subtype.val hφ⟩

/-- The product formula for degrees: the degree over `F` of a field in `E(a)` divides
`[E : F] · [E(a) : E]`. -/
theorem dvd_degrees {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (E M : IntermediateField F Ω)
    (a : Ω) (le : M ≤ E⟮a⟯.restrictScalars F) :
    finrank F M ∣ finrank F E * finrank E E⟮a⟯ := by
  let e : E⟮a⟯.restrictScalars F ≃ₗ[F] E⟮a⟯ :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : finrank F M ∣ finrank F (E⟮a⟯.restrictScalars F) := finrank_dvd_of_le_right le
  rwa [e.finrank_eq, ← finrank_mul_finrank F E E⟮a⟯] at h

end

end Arche.Lessons.Next.N3Radicals.SharedA
