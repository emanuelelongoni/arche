import Arche.Lessons.First.W7Extensions.AlgebraicElements
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Int.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! An algebraic extension of infinite degree: the union of the fields `ℚ(c_n)`, where `c_0 = 2`
and `c_{n+1}` is the square root of `c_n`. -/

namespace Arche.Lessons.First.W7Extensions.FalseFinite

open Polynomial IntermediateField Module

/-- Eisenstein's criterion and the passage from `ℤ` to `ℚ`: `X ^ n - p` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_sub {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    Irreducible (X ^ n - C (p : ℚ) : ℚ[X]) := by
  have monic : (X ^ n - C (p : ℤ) : ℤ[X]).Monic := monic_X_pow_sub_C _ hn
  have deg : (X ^ n - C (p : ℤ) : ℤ[X]).natDegree = n := natDegree_X_pow_sub_C _
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have overZ : Irreducible (X ^ n - C (p : ℤ) : ℤ[X]) := by
    apply irreducible_of_eisenstein_criterion (P := Ideal.span {(p : ℤ)})
    · exact (Ideal.span_singleton_prime prime.ne_zero).mpr prime
    · rw [monic.leadingCoeff, Ideal.mem_span_singleton]
      exact fun h => prime.not_isUnit (isUnit_of_dvd_one h)
    · intro i hi
      have hin : i < n := by
        rw [← deg]; exact coe_lt_degree.mp hi
      rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, ite_eq_right hin.ne, coeff_C]
      split_ifs <;> simp
    · rw [← natDegree_pos_iff_degree_pos, deg]; omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
        ite_eq_right hn.symm, coeff_C_zero, zero_sub, dvd_neg, pow_two]
      intro h
      have := (mul_dvd_mul_iff_left prime.ne_zero).mp (h.trans (mul_one (p : ℤ)).symm.dvd)
      exact prime.not_isUnit (isUnit_of_dvd_one this)
    · exact monic.isPrimitive
  have := (monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp overZ
  simpa using this

/-- So a root of `X ^ n - p` has degree `n` over `ℚ`. -/
theorem finrank_root {F : Type*} [Field F] [Algebra ℚ F] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    {x : F} (hx : x ^ n = p) : IsIntegral ℚ x ∧ finrank ℚ ℚ⟮x⟯ = n := by
  have monic : (X ^ n - C (p : ℚ) : ℚ[X]).Monic := monic_X_pow_sub_C _ hn
  have root : aeval x (X ^ n - C (p : ℚ) : ℚ[X]) = 0 := by simp [hx]
  have ix : IsIntegral ℚ x := ⟨_, monic, root⟩
  refine ⟨ix, ?_⟩
  rw [adjoin.finrank ix, ← minpoly.eq_of_irreducible_of_monic
    (irreducible_X_pow_sub hp hn) root monic, natDegree_X_pow_sub_C]

/-- The numbers `2, √2, √√2, …`. -/
noncomputable def c : ℕ → ℝ
  | 0 => 2
  | n + 1 => √(c n)

theorem c_pos : ∀ n, 0 < c n
  | 0 => two_pos
  | n + 1 => Real.sqrt_pos.mpr (c_pos n)

theorem c_sq (n : ℕ) : c (n + 1) ^ 2 = c n := Real.sq_sqrt (c_pos n).le

theorem c_pow : ∀ n, c n ^ 2 ^ n = 2
  | 0 => by simp [c]
  | n + 1 => by rw [pow_succ', pow_mul, c_sq, c_pow n]

theorem chain : Monotone fun n => ℚ⟮c n⟯ := by
  refine monotone_nat_of_le_succ fun n => adjoin_simple_le_iff.mpr ?_
  rw [← c_sq n]
  exact pow_mem (mem_adjoin_simple_self ℚ _) 2

/-- The union of the chain. Two elements lie in one of the fields, so the union is a field. -/
def union : IntermediateField ℚ ℝ where
  carrier := {x | ∃ n, x ∈ ℚ⟮c n⟯}
  algebraMap_mem' q := ⟨0, _root_.algebraMap_mem _ q⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    exact ⟨max m n, add_mem (chain (le_max_left m n) hx) (chain (le_max_right m n) hy)⟩
  mul_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    exact ⟨max m n, mul_mem (chain (le_max_left m n) hx) (chain (le_max_right m n) hy)⟩
  inv_mem' := by
    rintro x ⟨n, hx⟩
    exact ⟨n, inv_mem hx⟩

/-- `[ℚ(c_n) : ℚ] = 2 ^ n`, because `X ^ (2 ^ n) - 2` is irreducible. -/
theorem degree (n : ℕ) : IsIntegral ℚ (c n) ∧ finrank ℚ ℚ⟮c n⟯ = 2 ^ n :=
  finrank_root Nat.prime_two (by positivity) (by simpa using c_pow n)

/-- Every element lies in a finite extension `ℚ(c_n)`, so it is algebraic. -/
theorem algebraic (x : union) : IsAlgebraic ℚ x := by
  obtain ⟨x, n, hx⟩ := x
  have := adjoin.finiteDimensional (degree n).1
  obtain ⟨p, p0, -, hp⟩ := AlgebraicElements.step2 ℚ⟮c n⟯ hx
  refine ⟨p, p0, (algebraMap union ℝ).injective ?_⟩
  rw [← aeval_algebraMap_apply, map_zero]
  exact hp

/-- If the degree were a finite number `N`, then `2 ^ n` would divide `N` for every `n`. -/
theorem not_finite : ¬ FiniteDimensional ℚ union := by
  intro fin
  have pos : 0 < finrank ℚ union := finrank_pos
  have dvd : 2 ^ finrank ℚ union ∣ finrank ℚ union := by
    have le : ℚ⟮c (finrank ℚ union)⟯ ≤ union := fun x hx => ⟨_, hx⟩
    have := finrank_dvd_of_le_right le
    rwa [(degree _).2] at this
  exact absurd (Nat.le_of_dvd pos dvd) (not_le.mpr Nat.lt_two_pow_self)

/-- fld.extensions.false-finite.witness -/
theorem witness :
    ((∀ n, 0 < c n ∧ c n ^ 2 ^ n = 2 ∧ c (n + 1) ^ 2 = c n) ∧ c 0 = 2 ∧ c 1 = √2) ∧
    (∀ n, ℚ⟮c n⟯ ≤ ℚ⟮c (n + 1)⟯) ∧ (∀ x, x ∈ union ↔ ∃ n, x ∈ ℚ⟮c n⟯) ∧
    (∀ n, Irreducible (X ^ 2 ^ n - C 2 : ℚ[X]) ∧ minpoly ℚ (c n) = X ^ 2 ^ n - C 2 ∧
      finrank ℚ ℚ⟮c n⟯ = 2 ^ n) ∧
    (∀ x : union, IsAlgebraic ℚ x) ∧ ¬ FiniteDimensional ℚ union ∧
    -- no single finite extension contains all the elements
    (¬ ∃ M : IntermediateField ℚ ℝ, FiniteDimensional ℚ M ∧ union ≤ M) ∧
    -- the refuted claim
    ¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L],
      (∀ x : L, IsAlgebraic K x) → FiniteDimensional K L := by
  refine ⟨⟨fun n => ⟨c_pos n, c_pow n, c_sq n⟩, rfl, rfl⟩, fun n => chain n.le_succ,
    fun _ => Iff.rfl, fun n => ?_, algebraic, not_finite, ?_, fun h => not_finite (h ℚ union algebraic)⟩
  · have irr : Irreducible (X ^ 2 ^ n - C 2 : ℚ[X]) := by
      simpa using irreducible_X_pow_sub Nat.prime_two (n := 2 ^ n) (by positivity)
    exact ⟨irr, (minpoly.eq_of_irreducible_of_monic irr (by simp [c_pow])
      (monic_X_pow_sub_C _ (by positivity))).symm, (degree n).2⟩
  · rintro ⟨M, fin, le⟩
    exact not_finite (FiniteDimensional.of_injective (inclusion le).toLinearMap
      (inclusion_injective le))

end Arche.Lessons.First.W7Extensions.FalseFinite
