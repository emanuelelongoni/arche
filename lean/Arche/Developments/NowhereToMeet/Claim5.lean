import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.near.nested.nowhere-to-meet`, stated after the map of the
two proofs and in the note there.

The field is `ℂ_[2]`. It begins with the 2-adic size of the fractions, for which `4^n/3` is small.
What is missing is added (`ℚ_[2]`), then all roots of polynomials (`PadicAlgCl 2`), and then again
what is missing. The sequence consists of roots of 1, one of each exact order 3, 9, 27, …: any two of these
numbers have a distance of at least 1.
-/

namespace Arche.Developments.NowhereToMeet.Claim5

open Filter Topology Finset

/-- The size of a fraction in `ℂ_[2]` is its 2-adic size. -/
theorem norm_fraction (q : ℚ) : ‖(q : ℂ_[2])‖ = padicNorm 2 q := by
  rw [← Padic.eq_padicNorm, ← PadicComplex.norm_extends' 2 (q : ℚ_[2])]
  congr 1
  exact (map_ratCast (algebraMap ℚ_[2] ℂ_[2]) q).symm

/-- In `ℂ_[2]` the number 3 has the size 1, and so have its powers. -/
theorem norm_three_pow (k : ℕ) : ‖((3 ^ k : ℕ) : ℂ_[2])‖ = 1 := by
  have h : ‖((3 ^ k : ℕ) : ℚ_[2])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact Nat.Coprime.pow_right k (by norm_num)
  rw [← h, ← PadicComplex.norm_extends' 2 ((3 ^ k : ℕ) : ℚ_[2])]
  congr 1
  exact (map_natCast (algebraMap ℚ_[2] ℂ_[2]) _).symm

/-- `4^n/3` has the size `(1/4)^n`. -/
theorem norm_four_pow (n : ℕ) : ‖(4 ^ n / 3 : ℂ_[2])‖ = (1 / 4) ^ n := by
  have three : ‖(3 : ℂ_[2])‖ = 1 := by simpa using norm_three_pow 1
  have two : ‖(2 : ℂ_[2])‖ = 1 / 2 := by
    have := norm_fraction 2
    rw [show ((2 : ℚ) : ℂ_[2]) = 2 by norm_num] at this
    rw [this, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p one_lt_two]
    norm_num
  have four : ‖(4 : ℂ_[2])‖ = 1 / 4 := by
    rw [show (4 : ℂ_[2]) = 2 * 2 by norm_num, norm_mul, two]
    norm_num
  rw [norm_div, norm_pow, three, four, div_one]

/-- A number `a ≠ 1` with `a ^ (3 ^ k) = 1` is not closer to 1 than 1. For otherwise the sum
`1 + a + a² + ⋯` with `3 ^ k` terms, which is 0, would be close to `3 ^ k`, which has the size 1. -/
theorem far {a : ℂ_[2]} {k : ℕ} (ha : a ^ 3 ^ k = 1) (h1 : a ≠ 1) : 1 ≤ ‖a - 1‖ := by
  have na : ‖a‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg a) (pow_ne_zero k three_ne_zero)).1
    (by rw [← norm_pow, ha, norm_one])
  have pow_le : ∀ i : ℕ, ‖a ^ i - 1‖ ≤ ‖a - 1‖ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : a ^ (i + 1) - 1 = a * (a ^ i - 1) + (a - 1) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      rwa [norm_mul, na, one_mul]
  have sum0 : ∑ i ∈ range (3 ^ k), a ^ i = 0 := by
    have := geom_sum_mul a (3 ^ k)
    rw [ha, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have e : ∑ i ∈ range (3 ^ k), (a ^ i - 1) = -((3 ^ k : ℕ) : ℂ_[2]) := by
    rw [sum_sub_distrib, sum0, sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub]
  rw [← norm_three_pow k, ← norm_neg, ← e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => pow_le i

/-- Roots of 1, one of each exact order 3, 9, 27, …: they have the size 1, and any two are at least 1 apart. -/
theorem roots : ∃ z : ℕ → ℂ_[2], (∀ k, ‖z k‖ = 1) ∧ ∀ j k, j < k → 1 ≤ dist (z j) (z k) := by
  have ex : ∀ k : ℕ, ∃ a : ℂ_[2], IsPrimitiveRoot a (3 ^ (k + 1)) := fun k => by
    have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero _ three_ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[2] (3 ^ (k + 1))
  choose z hz using ex
  have nz : ∀ k, ‖z k‖ = 1 := fun k =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (k + 1) three_ne_zero)).1
      (by rw [← norm_pow, (hz k).pow_eq_one, norm_one])
  refine ⟨z, nz, fun j k hjk => ?_⟩
  have z0 : z k ≠ 0 := norm_ne_zero_iff.1 (by rw [nz]; exact one_ne_zero)
  have pj : z j ^ 3 ^ (k + 1) = 1 :=
    ((hz j).pow_eq_one_iff_dvd _).2 (pow_dvd_pow 3 (by omega))
  have ne : z j / z k ≠ 1 := fun h => by
    have e : z j = z k := (div_eq_one_iff_eq z0).1 h
    have o := (hz j).unique (e ▸ hz k)
    have := Nat.pow_right_injective (le_refl 3 |>.trans' (by norm_num)) o
    omega
  have f := far (by rw [div_pow, pj, (hz k).pow_eq_one, div_one]) ne
  have e : z j - z k = z k * (z j / z k - 1) := by field_simp
  rwa [dist_eq_norm, e, norm_mul, nz, one_mul]

/-- The claim `m5`. The norm of a `NontriviallyNormedField` is an absolute value (`|ab| = |a||b|`
and the triangle inequality), and some number has a size above 1. -/
theorem certificate :
    -- how `ℂ_[2]` is made: the fractions with the 2-adic size,
    ((∀ q : ℚ, ‖(q : ℚ_[2])‖ = padicNorm 2 q) ∧
      -- then what is missing,
      CompleteSpace ℚ_[2] ∧ DenseRange (fun q : ℚ => (q : ℚ_[2])) ∧
      -- then all roots of polynomials,
      IsAlgClosed (PadicAlgCl 2) ∧ Algebra.IsAlgebraic ℚ_[2] (PadicAlgCl 2) ∧
      (∀ x : ℚ_[2], ‖(x : PadicAlgCl 2)‖ = ‖x‖) ∧
      -- and then again what is missing
      DenseRange (fun x : PadicAlgCl 2 => (x : ℂ_[2])) ∧
      ∀ x : PadicAlgCl 2, ‖(x : ℂ_[2])‖ = ‖x‖) ∧
    -- there `4^n/3` is small
    ((∀ n : ℕ, ‖(4 ^ n / 3 : ℂ_[2])‖ = (1 / 4) ^ n) ∧
      Tendsto (fun n : ℕ => ‖(4 ^ n / 3 : ℂ_[2])‖) atTop (𝓝 0)) ∧
    -- numbers that settle converge, but bounded numbers need not pile up
    (CompleteSpace ℂ_[2] ∧ ∃ x : ℕ → ℂ_[2], (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ a, Tendsto (fun n => x (φ n)) atTop (𝓝 a)) ∧
    -- so there is a field of this kind
    ∃ (K : Type) (_ : NontriviallyNormedField K), CompleteSpace K ∧
      ∃ x : ℕ → K, (∀ n, ‖x n‖ ≤ 1) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ a, Tendsto (fun n => x (φ n)) atTop (𝓝 a) := by
  have main : ∃ x : ℕ → ℂ_[2], (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ a, Tendsto (fun n => x (φ n)) atTop (𝓝 a) := by
    obtain ⟨z, nz, apart⟩ := roots
    refine ⟨z, fun n => (nz n).le, ?_⟩
    rintro φ hφ ⟨a, ha⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq 1 one_pos
    exact absurd (hN N le_rfl (N + 1) N.le_succ) (not_lt.2 (apart _ _ (hφ N.lt_succ_self)))
  refine ⟨⟨fun q => Padic.eq_padicNorm q, inferInstance, Padic.denseRange_ratCast 2, inferInstance,
    inferInstance, PadicAlgCl.norm_extends 2, UniformSpace.Completion.denseRange_coe,
    PadicComplex.norm_extends 2⟩, ⟨norm_four_pow, ?_⟩, ⟨inferInstance, main⟩,
    ℂ_[2], inferInstance, inferInstance, main⟩
  simp only [norm_four_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end Arche.Developments.NowhereToMeet.Claim5
