import Arche.Lessons.First.W7Extensions.MinimalPolynomial
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the section "What does it generate?". `aeval a f` is the value `f(a)`.
-/

open Polynomial

/-- `m` is the minimal polynomial of `a` over `K`, as the reading introduces it: `m` is monic, it
vanishes at `a`, and no polynomial over `K` other than 0 that vanishes at `a` has a smaller
degree. -/
structure IsMinimal {K L : Type*} [Field K] [Field L] [Algebra K L] (a : L) (m : K[X]) : Prop where
  monic : m.Monic
  root : aeval a m = 0
  least : ∀ f : K[X], f ≠ 0 → aeval a f = 0 → m.natDegree ≤ f.natDegree

/-- The minimal polynomial is irreducible. -/
theorem IsMinimal.irreducible {K L : Type*} [Field K] [Field L] [Algebra K L] {a : L} {m : K[X]}
    (h : IsMinimal a m) : Irreducible m :=
  ((Arche.Lessons.First.W7Extensions.MinimalPolynomial.minimal_polynomial a m h.monic h.root).1.out
    1 3).mp h.least

/-- The claim `m3`. The coefficient `cᵢ` of `m` is `m.coeff i`, and `n` is `m.natDegree`. -/
theorem certificate :
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (a : L) (m : K[X]),
      a ≠ 0 → IsMinimal a m →
        -- `m` has positive degree `n`, and `c₀` is not 0
        0 < m.natDegree ∧ m.coeff 0 ≠ 0 ∧
        -- `a` times `-(c₁ + c₂ a + ... + a ^ (n - 1)) / c₀` is 1
        a * (-((∑ i ∈ Finset.range (m.natDegree - 1), algebraMap K L (m.coeff (i + 1)) * a ^ i)
          + a ^ (m.natDegree - 1)) / algebraMap K L (m.coeff 0)) = 1) ∧
    -- the example
    ∀ a : ℂ, a ^ 3 = 2 → a * (a ^ 2 / 2) = 1 := by
  refine ⟨fun K L _ _ _ a m ha hm => ?_, fun a h => by linear_combination h / 2⟩
  have pos : 0 < m.natDegree := hm.irreducible.natDegree_pos
  -- otherwise `m` is a multiple of `X`, so it is `X`, which does not vanish at `a`
  have c0 : m.coeff 0 ≠ 0 := by
    intro h
    have hX : X = m := eq_of_monic_of_associated monic_X hm.monic
      (irreducible_X.associated_of_dvd hm.irreducible (X_dvd_iff.mpr h))
    have := hm.root
    rw [← hX, aeval_X] at this
    exact ha this
  have c0' : algebraMap K L (m.coeff 0) ≠ 0 := (_root_.map_ne_zero _).mpr c0
  refine ⟨pos, c0, ?_⟩
  have value := hm.root
  obtain ⟨k, hk⟩ : ∃ k, m.natDegree = k + 1 := ⟨m.natDegree - 1, by omega⟩
  have top : m.coeff (k + 1) = 1 := hk ▸ hm.monic.coeff_natDegree
  rw [aeval_eq_sum_range, hk, Finset.sum_range_succ', Finset.sum_range_succ, top] at value
  simp only [Algebra.smul_def, map_one, one_mul, pow_zero, mul_one] at value
  have shift : ∑ i ∈ Finset.range k, algebraMap K L (m.coeff (i + 1)) * a ^ (i + 1) =
      a * ∑ i ∈ Finset.range k, algebraMap K L (m.coeff (i + 1)) * a ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [shift] at value
  rw [hk, Nat.add_sub_cancel, mul_div_assoc', div_eq_one_iff_eq c0']
  linear_combination -value

end Arche.Developments.OneEquationOrNone.Claim3
