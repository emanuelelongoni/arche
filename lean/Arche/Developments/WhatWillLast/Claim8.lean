import Arche.Lessons.Places.Primitive

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim8

open MvPolynomial PadicInt Filter Topology
open Arche.Lessons.Padic.InverseLimit Arche.Lessons.Places

/-!
Certificate for the claim `m8` of `dev.nt.padic.hensel.what-will-last`, the exercise "From all powers
to a solution". The terms of `f` may have different degrees.
-/

/-- The claim `m8`. The value of `f` at p-adic integers is `aeval x f`. -/
theorem certificate (p : ℕ) [Fact p.Prime] (k : ℕ) (f : MvPolynomial (Fin k) ℤ)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ y : Fin k → ℤ, (¬ ∀ i, (p : ℤ) ∣ y i) ∧ (p : ℤ) ^ n ∣ eval y f) :
    ∃ x : Fin k → ℤ_[p], (¬ ∀ i, (p : ℤ_[p]) ∣ x i) ∧ aeval x f = 0 := by
  choose y hj hy using fun n => h (n + 1) (by omega)
  simp only [not_forall] at hj
  choose j hj using hj
  -- one place `i` occurs for infinitely many `n`
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, j n = i :=
    frequently_exists.mp (Eventually.of_forall fun n => ⟨j n, rfl⟩).frequently
  obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hi
  -- a subsequence that converges in each unknown
  let : CompactSpace ℤ_[p] := isCompact_univ_iff.mp (inverseLimit (p := p)).2.2.isCompact
  obtain ⟨x, ψ, hψ, hx⟩ := CompactSpace.tendsto_subseq
    (fun n l => (y (φ n) l : ℤ_[p]) : ℕ → Fin k → ℤ_[p])
  have size : ‖x i‖ = 1 := by
    refine tendsto_nhds_unique ((tendsto_pi_nhds.mp hx) i).norm
      (tendsto_const_nhds.congr fun n => ?_)
    have := hj (φ (ψ n))
    rw [hφi] at this
    exact ((Primitive.unitInt _).mpr this).symm
  have cont : Continuous (Primitive.value (p := p) f) := by
    unfold Primitive.value
    simp_rw [eval₂_eq_eval_map]
    exact continuous_eval _
  have small : Tendsto (fun n => Primitive.value f (fun l => (y n l : ℤ_[p]))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _
      ((shrink (p := p)).comp (tendsto_add_atTop_nat 1))
    intro n
    change ‖_ - 0‖ ≤ radius p (n + 1)
    rw [sub_zero, Primitive.valueInt, radius, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact norm_int_le_pow_iff_dvd.mpr (hy n)
  have zero : Primitive.value f x = 0 := tendsto_nhds_unique (cont.continuousAt.tendsto.comp hx)
    (small.comp (hφ.comp hψ).tendsto_atTop)
  refine ⟨x, fun hall => ?_, zero⟩
  have := (norm_lt_one_iff_dvd _).mpr (hall i)
  rw [size] at this
  exact lt_irrefl _ this

end Arche.Developments.WhatWillLast.Claim8
