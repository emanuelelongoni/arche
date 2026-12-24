import Arche.Lessons.AnalyticPrimes.Characters

/-! Auxiliary facts on Dirichlet characters for the certificates of the family
`nt.dedekind-zeta`: the word "primitive" as the atoms use it, and the ordered convergence
of the series `L(s, χ)` for `Re s > 0` to Mathlib's `LFunction`. -/

namespace Arche.Lessons.DedekindZeta.SharedCharacters
open Complex Filter Set
open Arche.Lessons.AnalyticPrimes
open scoped Topology LSeries.notation
noncomputable section

/-- A divisor `c` of `q` is admissible for `χ` if `χ n = 1` for all `n` coprime to `q`
with `n ≡ 1` modulo `c`. -/
def Admissible {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℕ) : Prop :=
  c ∣ q ∧ ∀ n : ℤ, IsCoprime n q → n ≡ 1 [ZMOD c] → χ n = 1

/-- The definition of the atom: no divisor `c < q` of `q` is admissible. -/
def Primitive {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ c, c < q → ¬ Admissible χ c

/-- Every class that is coprime to a divisor `c` of `q` contains an integer coprime to `q`. -/
lemma exists_coprime {q c : ℕ} [NeZero q] (h : c ∣ q) (a : ℤ) (ha : IsCoprime a c) :
    ∃ n : ℤ, IsCoprime n q ∧ n ≡ a [ZMOD c] := by
  have u : IsUnit (a : ZMod c) := (ZMod.isUnit_intCast_iff_isCoprime a c).mpr ha.symm
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective h u.unit
  refine ⟨((v : ZMod q).val : ℤ), ?_, ?_⟩
  · refine ((ZMod.isUnit_intCast_iff_isCoprime _ q).mp ?_).symm
    simp
  · rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg Units.val hv
    rw [ZMod.unitsMap_val, IsUnit.unit_spec] at this
    rw [← this]
    rw [Int.cast_natCast, ZMod.natCast_val]

/-- An inverse modulo `q`. -/
lemma exists_inverse {q : ℕ} (n : ℤ) (h : IsCoprime n q) :
    ∃ n' : ℤ, IsCoprime n' q ∧ n * n' ≡ 1 [ZMOD q] := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨u, ⟨n, v, by linear_combination e⟩, ?_⟩
  exact (Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -e⟩)

lemma congr {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℤ} (h : a ≡ b [ZMOD q]) : χ a = χ b := by
  rw [(ZMod.intCast_eq_intCast_iff a b q).mpr h]

/-- For the comparison with Mathlib: admissible divisors are those the character factors through. -/
lemma admissible_iff {q c : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : c ∣ q) :
    Admissible χ c ↔ χ.FactorsThrough c := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap h]
  constructor
  · rintro ⟨-, H⟩ u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hn := H ((u : ZMod q).val : ℤ) ((ZMod.isUnit_intCast_iff_isCoprime _ q).mp (by simp)).symm
      (by
        rw [← ZMod.intCast_eq_intCast_iff]
        have := congrArg Units.val hu
        rw [ZMod.unitsMap_val] at this
        rw [Int.cast_one, ← Units.val_one, ← this]
        rw [Int.cast_natCast, ZMod.natCast_val])
    ext
    simpa using hn
  · refine fun H => ⟨h, fun n hn h1 => ?_⟩
    have u : IsUnit (n : ZMod q) := (ZMod.isUnit_intCast_iff_isCoprime n q).mpr hn.symm
    have : u.unit ∈ (ZMod.unitsMap h).ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [ZMod.unitsMap_val, IsUnit.unit_spec, ZMod.cast_intCast h]
      simpa using (ZMod.intCast_eq_intCast_iff n 1 c).mpr h1
    have := congrArg Units.val (MonoidHom.mem_ker.mp (H this))
    simpa using this

/-- For the comparison with Mathlib: the atom's definition is Mathlib's `IsPrimitive`. -/
lemma primitive_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Primitive χ ↔ χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro H
    by_contra hne
    have lt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level) hne
    exact H _ lt ((admissible_iff χ χ.conductor_dvd_level).mpr χ.factorsThrough_conductor)
  · intro e c hc H
    have := Nat.sInf_le (show c ∈ χ.conductorSet from (admissible_iff χ H.1).mp H)
    rw [← DirichletCharacter.conductor, e] at this
    omega

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
/-- For `Re s > 1` the partial sums tend to the sum of the series. -/
lemma tendsto_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => Characters.partialSums χ N s) atTop (𝓝 (LSeries ↗χ s)) := by
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  have H := ((Characters.product χ hs).1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine H.congr fun N => ?_
  rw [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, add_zero,
    Characters.partialSums]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpow_neg, div_eq_mul_inv]
  push_cast
  rfl

/-- For a character that is not principal the partial sums converge for `Re s > 0`, and the
sum is Mathlib's `LFunction`. The identity theorem compares the two continuations. -/
theorem tendsto_LFunction (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N => Characters.partialSums χ N s) atTop (𝓝 (χ.LFunction s)) := by
  have U : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have P : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have A : AnalyticOnNhd ℂ (fun z => z * Characters.I χ z) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (Characters.nonprincipal χ hχ hw).2.differentiableWithinAt) U
  have B : AnalyticOnNhd ℂ χ.LFunction {w : ℂ | 0 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd U
  have E : (fun z => z * Characters.I χ z) =ᶠ[𝓝 2] χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by simp)] with w hw
    have hw' : 1 < w.re := hw
    rw [χ.LFunction_eq_LSeries hw']
    exact tendsto_nhds_unique (Characters.nonprincipal χ hχ (by linarith)).1
      (tendsto_of_one_lt χ hw')
  have := A.eqOn_of_preconnected_of_eventuallyEq B P (show (2 : ℂ) ∈ {w : ℂ | (0 : ℝ) < w.re} by simp) E hs
  rw [← this]
  exact (Characters.nonprincipal χ hχ hs).1

end
end Arche.Lessons.DedekindZeta.SharedCharacters
