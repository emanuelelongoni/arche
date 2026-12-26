import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# The product over the numbers of one order

`Φₙ` is defined here as in `ring.witt.cyclotomic`: the product of `X - ζ` over the complex numbers `ζ`
of multiplicative order `n`. Mathlib's own cyclotomic polynomials are not used.
-/

namespace Arche.Lessons.Next.N3Finite.Cyclotomic

open Polynomial

/-- `ring.witt.cyclotomic`: the product of `X - ζ` over the complex numbers `ζ` of order `n`. -/
noncomputable def Phi (n : ℕ) : ℂ[X] := ∏ᶠ ζ ∈ {ζ : ℂ | orderOf ζ = n}, (X - C ζ)

/-- The complex numbers `ζ` with `ζ ^ m = 1`, as the roots of `X ^ m - 1`. -/
noncomputable def solutions (m : ℕ) : Finset ℂ := (X ^ m - 1 : ℂ[X]).roots.toFinset

lemma monic {m : ℕ} (hm : 0 < m) : (X ^ m - 1 : ℂ[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : ℂ) hm.ne'

lemma mem_solutions {m : ℕ} (hm : 0 < m) (ζ : ℂ) : ζ ∈ solutions m ↔ ζ ^ m = 1 := by
  rw [solutions, Multiset.mem_toFinset, mem_roots (monic hm).ne_zero]
  simp [sub_eq_zero]

/-- The derivative `m X ^ (m - 1)` vanishes only at `0`, which is not a root: no root is repeated. -/
lemma simple_roots {m : ℕ} (hm : 0 < m) : (X ^ m - 1 : ℂ[X]).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro ζ
  rw [count_roots]
  by_contra h
  obtain ⟨root, der⟩ := (one_lt_rootMultiplicity_iff_isRoot (monic hm).ne_zero).mp (not_le.mp h)
  have h0 : ζ = 0 := by
    have : (m : ℂ) * ζ ^ (m - 1) = 0 := by simpa [IsRoot, derivative_X_pow] using der
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by exact_mod_cast hm.ne'))
  rw [IsRoot, h0] at root
  simp [hm.ne'] at root

/-- Step 1. `X ^ m - 1` is the product of the factors `X - ζ` over the `ζ` with `ζ ^ m = 1`. -/
lemma step1 {m : ℕ} (hm : 0 < m) : (X ^ m - 1 : ℂ[X]) = ∏ ζ ∈ solutions m, (X - C ζ) := by
  conv_lhs => rw [(IsAlgClosed.splits (X ^ m - 1 : ℂ[X])).eq_prod_roots_of_monic (monic hm)]
  rw [Finset.prod, solutions, Multiset.toFinset_val, (simple_roots hm).dedup]

/-- `ζ ^ m = 1` exactly if the order of `ζ` divides `m`; so the solutions of order `e ∣ m` are all
the numbers of order `e`. -/
lemma phi_eq {m e : ℕ} (hm : 0 < m) (he : e ∣ m) :
    Phi e = ∏ ζ ∈ solutions m with orderOf ζ = e, (X - C ζ) := by
  rw [Phi, ← finprod_mem_coe_finset]
  congr 1
  ext1 ζ
  have : ζ ∈ {ζ : ℂ | orderOf ζ = e} ↔ ζ ∈ (({ζ ∈ solutions m | orderOf ζ = e} : Finset ℂ) : Set ℂ) := by
    rw [Finset.mem_coe, Finset.mem_filter, mem_solutions hm, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h => ⟨h ▸ he, h⟩, fun h => h.2⟩
  simp only [this]

/-- `ring.witt.product.proof`. For every positive `m` the product of the `Φₑ` over the divisors `e`
of `m` is `X ^ m - 1`. -/
theorem product (m : ℕ) (hm : 0 < m) : ∏ e ∈ m.divisors, Phi e = X ^ m - 1 := by
  -- Step 2: each factor of step 1 stands in exactly one of the products
  have sorted : ∀ ζ ∈ solutions m, orderOf ζ ∈ m.divisors := fun ζ h =>
    Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr ((mem_solutions hm ζ).mp h), hm.ne'⟩
  rw [step1 hm, ← Finset.prod_fiberwise_of_maps_to sorted]
  exact Finset.prod_congr rfl fun e he => phi_eq hm (Nat.dvd_of_mem_divisors he)

lemma phi_monic {n : ℕ} (hn : 0 < n) : (Phi n).Monic := by
  rw [phi_eq hn dvd_rfl]
  exact monic_prod_of_monic _ _ fun ζ _ => monic_X_sub_C ζ

lemma phi_one : Phi 1 = X - 1 := by
  have : {ζ : ℂ | orderOf ζ = 1} = {1} := by ext; simp
  rw [Phi, this, finprod_mem_singleton, C_1]

/-- `ring.witt.integral.proof`. For `n > 0` the polynomial `Φₙ` has integer coefficients. -/
theorem integral (n : ℕ) (hn : 0 < n) : ∃ A : ℤ[X], A.map (Int.castRingHom ℂ) = Phi n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain rfl | h1 : n = 1 ∨ 1 < n := by omega
  · exact ⟨X - 1, by rw [phi_one]; simp⟩
  -- Step 1: the product `Q` of the other factors is an integer polynomial with leading coefficient 1
  have pos : ∀ e ∈ n.properDivisors, 0 < e := fun e he => Nat.pos_of_mem_properDivisors he
  choose! B hB using fun e (he : e ∈ n.properDivisors) =>
    ih e (Nat.mem_properDivisors.mp he).2 (pos e he)
  let Q : ℤ[X] := ∏ e ∈ n.properDivisors, B e
  have hQ : Q.map (Int.castRingHom ℂ) = ∏ e ∈ n.properDivisors, Phi e := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl hB
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have monicQ : Q.Monic := monic_prod_of_monic _ _ fun e he =>
    monic_of_injective inj (by rw [hB e he]; exact phi_monic (pos e he))
  have split : (X ^ n - 1 : ℂ[X]) = Q.map (Int.castRingHom ℂ) * Phi n := by
    rw [hQ, ← product n hn, ← Nat.insert_self_properDivisors hn.ne',
      Finset.prod_insert Nat.self_notMem_properDivisors, mul_comm]
  -- Step 2: division with remainder over the integers, and uniqueness over the complex numbers
  let A := (X ^ n - 1 : ℤ[X]) /ₘ Q
  let R := (X ^ n - 1 : ℤ[X]) %ₘ Q
  have division : R + Q * A = X ^ n - 1 := modByMonic_add_div _ _
  have small : R.degree < Q.degree := degree_modByMonic_lt _ monicQ
  have monicQ' := monicQ.map (Int.castRingHom ℂ)
  have first := div_modByMonic_unique (f := (X ^ n - 1 : ℂ[X])) (A.map (Int.castRingHom ℂ))
    (R.map (Int.castRingHom ℂ)) monicQ' ⟨by
      rw [← Polynomial.map_mul, ← Polynomial.map_add, division]; simp, by
      rwa [degree_map_eq_of_injective inj, degree_map_eq_of_injective inj]⟩
  have second := div_modByMonic_unique (f := (X ^ n - 1 : ℂ[X])) (Phi n) 0 monicQ' ⟨by
    rw [zero_add, split], by
    rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr monicQ'.ne_zero)⟩
  exact ⟨A, first.1.symm.trans second.1⟩

end Arche.Lessons.Next.N3Finite.Cyclotomic
