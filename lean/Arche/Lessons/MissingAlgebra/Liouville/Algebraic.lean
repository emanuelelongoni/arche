import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic

/-! Step 2 of fld.liouville.theorem.proof: the formula `α = v' + ∑ c_i u_i'/u_i` descends from a
finite extension of `F` to `F`. -/

open Polynomial Differential IntermediateField

namespace Arche.Lessons.MissingAlgebra.Liouville.Algebraic

/-- `α = v' + ∑ c_i u_i'/u_i` with elements of `F` and constants `c_i`. -/
def Form (F : Type*) [Field F] [Differential F] (α : F) : Prop :=
  ∃ (v : F) (n : ℕ) (u c : Fin n → F), (∀ i, u i ≠ 0) ∧ (∀ i, (c i)′ = 0) ∧
    α = v′ + ∑ i, c i * ((u i)′ / u i)

section Algebraic
variable {F : Type*} [Field F] [CharZero F] [Differential F]

omit [Differential F] in
/-- Step 2, uniqueness: an additive map with the product rule that vanishes on `F` is `0`, by
differentiating the minimal polynomial. -/
theorem unique {A M : Type*} [Field A] [Field M] [Algebra F A] [Algebra F M] [FiniteDimensional F A]
    (j : A →ₐ[F] M) (d : A →+ M) (hd : ∀ x y, d (x * y) = j x * d y + j y * d x)
    (h0 : ∀ a : F, d (algebraMap F A a) = 0) (x : A) : d x = 0 := by
  have hpow : ∀ n : ℕ, d (x ^ (n + 1)) = (n + 1 : ℕ) * j x ^ n * d x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hd, ih, map_pow]; push_cast; ring
  have key : ∀ g : F[X], d (aeval x g) = j (aeval x (derivative g)) * d x := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
    | monomial n a =>
      rw [aeval_monomial, hd, h0]
      cases n with
      | zero => simpa using Or.inr (by simpa using h0 1)
      | succ n => rw [hpow, derivative_monomial, aeval_monomial]; simp; ring
  have h1 := key (minpoly F x)
  rw [minpoly.aeval, map_zero] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_left ?_
  refine fun h => ?_
  refine ((Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero (minpoly.aeval F x)) ?_
  exact j.injective (h.trans (map_zero j).symm)

/-- Step 2, existence: the derivative of `F` extends to a finite extension `F(θ)` by
`g(θ) ↦ g*(θ) + g'(θ) θ'`, which sends the multiples of the minimal polynomial to `0`. -/
theorem extend (M : Type*) [Field M] [Algebra F M] [FiniteDimensional F M] :
    ∃ D : Derivation ℤ M M, ∀ a : F, D (algebraMap F M a) = algebraMap F M a′ := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F M
  have hint : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hsurj : Function.Surjective (aeval θ : F[X] →ₐ[F] M) := fun x => by
    have hx : x ∈ F⟮θ⟯ := hθ ▸ mem_top
    rw [← IntermediateField.mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hne : aeval θ (derivative (minpoly F θ)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F θ).aeval_derivative_ne_zero (minpoly.aeval F θ)
  obtain ⟨r, hr⟩ := hsurj (-aeval θ (mapCoeffs (minpoly F θ)) / aeval θ (derivative (minpoly F θ)))
  have hm : aeval θ (implicitDeriv r (minpoly F θ)) = 0 := by
    have : implicitDeriv r (minpoly F θ) = mapCoeffs (minpoly F θ) +
      r * derivative (minpoly F θ) := by simp [implicitDeriv]
    rw [this, map_add, map_mul, hr]
    field_simp
    ring
  have hker : ∀ g : F[X], (aeval θ).toRingHom.toIntAlgHom g = (0 : M) →
      (aeval θ).toRingHom.toIntAlgHom (implicitDeriv r g) = (0 : M) := by
    intro g hg
    obtain ⟨s, rfl⟩ := minpoly.dvd F θ hg
    change aeval θ (implicitDeriv r (minpoly F θ * s)) = 0
    rw [Derivation.leibniz]
    simp [hm]
  refine ⟨Derivation.liftOfSurjective (f := (aeval θ).toRingHom.toIntAlgHom) hsurj
    (d := implicitDeriv r) hker, fun a => ?_⟩
  have := Derivation.liftOfSurjective_apply (f := (aeval θ).toRingHom.toIntAlgHom) hsurj hker (C a)
  exact (this.trans (congrArg (aeval θ) (implicitDeriv_C r a))).trans (aeval_C θ a′) |> fun h =>
    (congrArg _ (aeval_C θ a).symm).trans h

/-- Step 2: the claim for a finite extension `L` of `F`, by summing over a Galois group. -/
theorem finiteStep {L : Type*} [Field L] [Differential L] [Algebra F L] [DifferentialAlgebra F L]
    [FiniteDimensional F L] {α : F} {v : L} {n : ℕ} (u : Fin n → L) (c : Fin n → F)
    (hu : ∀ i, u i ≠ 0) (hc : ∀ i, (c i)′ = 0)
    (h : algebraMap F L α = v′ + ∑ i, algebraMap F L (c i) * ((u i)′ / u i)) : Form F α := by
  classical
  -- a finite Galois extension `M` of `F` that contains `L`
  let M := normalClosure F L (AlgebraicClosure L)
  have hfin : FiniteDimensional F M := normalClosure.is_finiteDimensional F L _
  have hnormal : Normal F M := normalClosure.normal F L _
  have hgal : IsGalois F M := ⟨⟩
  let j : L →ₐ[F] M := IsScalarTower.toAlgHom F L M
  obtain ⟨D, hD⟩ := extend (F := F) M
  let _ : Differential M := ⟨D⟩
  have hDF : ∀ a : F, (algebraMap F M a)′ = algebraMap F M a′ := hD
  -- it agrees with the derivative of `L`
  have hj : ∀ x : L, (j x)′ = j x′ := fun x => sub_eq_zero.1 <|
    unique j ((Differential.deriv (R := M)).toLinearMap.toAddMonoidHom.comp j.toRingHom.toAddMonoidHom -
        j.toRingHom.toAddMonoidHom.comp (Differential.deriv (R := L)).toLinearMap.toAddMonoidHom)
      (fun x y => by
        change (j (x * y))′ - j (x * y)′ = j x * ((j y)′ - j y′) + j y * ((j x)′ - j x′)
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring)
      (fun a => by
        change (j (algebraMap F L a))′ - j (algebraMap F L a)′ = 0
        rw [j.commutes, hDF, deriv_algebraMap, j.commutes, sub_self]) x
  -- it commutes with the group
  have hσ : ∀ (σ : M ≃ₐ[F] M) (x : M), (σ x)′ = σ x′ := fun σ x => sub_eq_zero.1 <|
    unique (σ : M →ₐ[F] M)
      ((Differential.deriv (R := M)).toLinearMap.toAddMonoidHom.comp σ.toRingEquiv.toRingHom.toAddMonoidHom -
        σ.toRingEquiv.toRingHom.toAddMonoidHom.comp (Differential.deriv (R := M)).toLinearMap.toAddMonoidHom)
      (fun x y => by
        change (σ (x * y))′ - σ (x * y)′ = σ x * ((σ y)′ - σ y′) + σ y * ((σ x)′ - σ x′)
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring)
      (fun a => by
        change (σ (algebraMap F M a))′ - σ (algebraMap F M a)′ = 0
        rw [σ.commutes, hDF, σ.commutes, sub_self]) x
  have hfix : ∀ x : M, (∀ σ : M ≃ₐ[F] M, σ x = x) → ∃ a : F, algebraMap F M a = x := fun x hx =>
    IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 hx)
  obtain ⟨V, hV⟩ := hfix (∑ σ : M ≃ₐ[F] M, σ (j v)) fun τ => by
    rw [map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  choose U hU using fun i => hfix (∏ σ : M ≃ₐ[F] M, σ (j (u i))) fun τ => by
    rw [map_prod]; exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
  have hju : ∀ i (σ : M ≃ₐ[F] M), σ (j (u i)) ≠ 0 := fun i σ => by simpa using hu i
  have hU0 : ∀ i, U i ≠ 0 := fun i h0 => by
    have := hU i
    rw [h0, map_zero] at this
    exact Finset.prod_ne_zero_iff.2 (fun σ _ => hju i σ) this.symm
  -- the conjugates of the formula
  have hconj : ∀ σ : M ≃ₐ[F] M, algebraMap F M α =
      (σ (j v))′ + ∑ i, algebraMap F M (c i) * Differential.logDeriv (σ (j (u i))) := fun σ => by
    have := congrArg (fun x => σ (j x)) h
    simp only [j.commutes, σ.commutes, map_add, map_sum, map_mul, map_div₀] at this
    simp only [Differential.logDeriv, hσ, hj]
    exact this
  -- their sum
  have hk : (Fintype.card (M ≃ₐ[F] M) : F) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : (Fintype.card (M ≃ₐ[F] M) : F) * α = V′ + ∑ i, c i * ((U i)′ / U i) := by
    apply (algebraMap F M).injective
    have h1 : ∑ _σ : M ≃ₐ[F] M, algebraMap F M α = (∑ σ : M ≃ₐ[F] M, σ (j v))′ +
        ∑ i, algebraMap F M (c i) * Differential.logDeriv (∏ σ : M ≃ₐ[F] M, σ (j (u i))) := by
      rw [Finset.sum_congr rfl fun σ _ => hconj σ, Finset.sum_add_distrib, map_sum,
        Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Differential.logDeriv_prod _ _ _ fun σ _ => hju i σ, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hV, ← hU,
      Differential.logDeriv, hDF] at h1
    simpa using h1
  -- division by the degree
  refine ⟨V / Fintype.card (M ≃ₐ[F] M), n, U, fun i => c i / Fintype.card (M ≃ₐ[F] M), hU0,
    fun i => ?_, ?_⟩
  · simp [Derivation.leibniz_div, hc]
  · have h1 : (V / (Fintype.card (M ≃ₐ[F] M) : F))′ = V′ / Fintype.card (M ≃ₐ[F] M) := by
      simp [Derivation.leibniz_div]
      field_simp
    rw [h1]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
    rw [← hsum]; field_simp

end Algebraic

end Arche.Lessons.MissingAlgebra.Liouville.Algebraic
