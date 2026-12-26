import Arche.Lessons.Next.N3Layers.Multiplicity
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Polynomials of degree one in the variable `t`, and the number of different roots

Used by `fld.layers.eg-powers`, `fld.layers.false-p-fold.witness`,
`x.fld.layers.degree-twelve.solution` and the example in `fld.layers.matrix`.
-/

namespace Arche.Lessons.Next.N3Layers.SharedLinear

open Polynomial

universe u v

/-- In every extension `L` of `K` over which `f` is a product of factors of degree `1`, there are
exactly `n` different roots of `f`, and each has the multiplicity `e`. -/
def HasRoots {K : Type u} [Field K] (f : K[X]) (n e : ℕ) : Prop :=
  ∀ (L : Type v) [Field L] [Algebra K L], (f.map (algebraMap K L)).Splits →
    (f.rootSet L).ncard = n ∧
      ∀ a ∈ f.rootSet L, (f.map (algebraMap K L)).rootMultiplicity a = e

/-- The formula of `fld.layers.equal-multiplicity` in characteristic `p`. -/
theorem hasRoots_of_largest {K : Type u} [Field K] {f : K[X]} (hi : Irreducible f) (p : ℕ)
    [hp : Fact p.Prime] [hc : CharP K p] {d : ℕ}
    (hd : IsGreatest {d : ℕ | ∀ i, f.coeff i ≠ 0 → p ^ d ∣ i} d) :
    HasRoots.{u, v} f (f.natDegree / p ^ d) (p ^ d) := by
  intro L _ _ hs
  obtain ⟨e, -, he, ⟨-, hn⟩, -, h⟩ := Multiplicity.equal_multiplicity hi hs
  obtain ⟨d', hd', rfl⟩ := h p hp.out hc
  obtain rfl := hd'.unique hd
  exact ⟨hn, he⟩

section Linear

variable {F : Type u} [Field F]

/-- The variable `t` of the field `F(t)`. -/
noncomputable abbrev t : RatFunc F := RatFunc.X

/-- Let `u, v` be polynomials over `F` without a common factor, `v ≠ 0`. As a polynomial in `t`,
`u + t v` has degree `1` and no nonconstant factor in `F[X]`. So it is irreducible in `F[X][t]`, and
by Gauss's lemma over `F(t)`. -/
theorem irreducible_linear {u v : F[X]} (hc : IsCoprime u v) (hv : v ≠ 0)
    (hdeg : (u.map (algebraMap F (RatFunc F)) + C t * v.map (algebraMap F (RatFunc F))).natDegree
      ≠ 0) :
    Irreducible (u.map (algebraMap F (RatFunc F)) + C t * v.map (algebraMap F (RatFunc F))) := by
  -- in `F[X][t]`
  have h1 : Irreducible (C v * X + C u : F[X][X]) := irreducible_C_mul_X_add_C hv hc.symm.isRelPrime
  -- the same polynomial in `F[t][X]`
  have h2 : Irreducible (u.map C + C X * v.map C : F[X][X]) := by
    have h := (MulEquiv.irreducible_iff (Bivariate.swap (R := F))).mpr h1
    rwa [map_add, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_Y, add_comm,
      mul_comm] at h
  have hm : (u.map C + C X * v.map C : F[X][X]).map (algebraMap F[X] (RatFunc F)) =
      u.map (algebraMap F (RatFunc F)) + C t * v.map (algebraMap F (RatFunc F)) := by
    have e : (algebraMap F[X] (RatFunc F)).comp C = algebraMap F (RatFunc F) :=
      (IsScalarTower.algebraMap_eq F F[X] (RatFunc F)).symm
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, map_C, e,
      RatFunc.algebraMap_X]
  -- Gauss's lemma
  have hp : (u.map C + C X * v.map C : F[X][X]).IsPrimitive := by
    refine h2.isPrimitive fun h => hdeg ?_
    rw [← hm]
    exact Nat.le_zero.mp (natDegree_map_le.trans h.le)
  rw [← hm]
  exact (hp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mp h2

/-- `X^n` and `X^k + 1` have no common factor for `k ≥ 1`. -/
theorem coprime_pow (n : ℕ) {k : ℕ} (hk : 0 < k) : IsCoprime (X ^ n : F[X]) (X ^ k + 1) := by
  refine IsCoprime.pow_left ⟨-X ^ (k - 1), 1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one, pow_succ]
  ring

/-- `X^n + t X^k + t` is irreducible over `F(t)` for `n > k ≥ 1`. -/
theorem irreducible_trinomial {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    Irreducible (X ^ n + C t * X ^ k + C t : (RatFunc F)[X]) ∧
      (X ^ n + C t * X ^ k + C t : (RatFunc F)[X]).natDegree = n := by
  have hd : (X ^ n + C t * X ^ k + C t : (RatFunc F)[X]).natDegree = n := by
    have h : (C t * X ^ k + C t : (RatFunc F)[X]).natDegree ≤ k := by compute_degree
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  have e : (X ^ n + C t * X ^ k + C t : (RatFunc F)[X]) = (X ^ n : F[X]).map (algebraMap F _) +
      C t * (X ^ k + 1 : F[X]).map (algebraMap F _) := by
    simp only [Polynomial.map_pow, map_X, Polynomial.map_add, Polynomial.map_one]
    ring
  refine ⟨?_, hd⟩
  rw [e]
  refine irreducible_linear (coprime_pow n hk) ?_ (by rw [← e, hd]; omega)
  exact (monic_X_pow_add_C (1 : F) hk.ne').ne_zero

/-- `X^n + t` is irreducible over `F(t)` for `n ≥ 1`. -/
theorem irreducible_pow_add {n : ℕ} (hn : 0 < n) : Irreducible (X ^ n + C t : (RatFunc F)[X]) := by
  have e : (X ^ n + C t : (RatFunc F)[X]) = (X ^ n : F[X]).map (algebraMap F _) +
      C t * (1 : F[X]).map (algebraMap F _) := by simp
  rw [e]
  exact irreducible_linear isCoprime_one_right one_ne_zero (by rw [← e, natDegree_X_pow_add_C]; omega)

/-- `X^n - t` is irreducible over `F(t)` for `n ≥ 1`. -/
theorem irreducible_pow_sub {n : ℕ} (hn : 0 < n) : Irreducible (X ^ n - C t : (RatFunc F)[X]) := by
  have e : (X ^ n - C t : (RatFunc F)[X]) = (X ^ n : F[X]).map (algebraMap F _) +
      C t * (-1 : F[X]).map (algebraMap F _) := by simp [sub_eq_add_neg]
  rw [e]
  exact irreducible_linear isCoprime_one_right.neg_right (neg_ne_zero.mpr one_ne_zero)
    (by rw [← e, natDegree_X_pow_sub_C]; omega)

end Linear

end Arche.Lessons.Next.N3Layers.SharedLinear
