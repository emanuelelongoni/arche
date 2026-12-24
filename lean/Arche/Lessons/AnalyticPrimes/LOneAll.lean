import Mathlib
import Arche.Lessons.AnalyticPrimes.Landau
import Arche.Lessons.AnalyticPrimes.LocalFactors
import Arche.Lessons.AnalyticPrimes.Shared

namespace Arche.Lessons.AnalyticPrimes.LOneAll
open Complex LSeries Filter Shared LocalFactors
open scoped ComplexOrder LSeries.notation Topology

/-- nt.analytic.l-one.proof-by-all-characters, harmonic comparison in step 2.
Even just the bases congruent to one suffice. -/
theorem harmonic (q : ℕ) (hq : 0 < q) :
    ¬ Summable (fun n : ℕ => if n.Coprime q then (1 : ℝ) / n else 0) := by
  intro h
  have inj : Function.Injective (fun i => q*i+1) := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.succ.inj e)
  have H := (h.comp_injective inj).mul_left (q : ℝ)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine H.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  have c : (q*n+1).Coprime q := by rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right]; simp
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [ite_eq_left c]
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- nt.analytic.l-one.proof-by-all-characters. The lower bound on the m-th
powers already diverges at the proposed evaluation point. -/
theorem powers (q m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    ¬ Summable (fun k : ℕ => if k.Coprime q then
      (1 : ℝ) / ((k^m : ℕ) : ℝ) ^ ((1 : ℝ) / m) else 0) := by
  convert harmonic q hq using 2
  funext k
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel
    (by positivity : (m : ℝ) ≠ 0), Real.rpow_one]

/-- nt.analytic.l-one.proof-by-all-characters, step 1. The product of all the series is
the series of the coefficients. -/
theorem productSeries (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (a q) s (∏ ψ : DirichletCharacter ℂ q, LSeries ↗ψ s) := by
  classical
  have single (ψ : DirichletCharacter ℂ q) :
      LSeriesSummable (toArithmeticFunction fun n => ψ n) s ∧
      LSeries (toArithmeticFunction fun n => ψ n) s = LSeries ↗ψ s := by
    have e : ∀ {n : ℕ}, n ≠ 0 → ψ n = (toArithmeticFunction fun n => ψ n) n := by
      intro n hn
      simp [toArithmeticFunction, hn]
    exact ⟨(LSeriesSummable_congr s e).mp (Characters.product ψ hs).1, (LSeries_congr e s).symm⟩
  have all (T : Finset (DirichletCharacter ℂ q)) :
      LSeriesSummable (∏ ψ ∈ T, toArithmeticFunction fun n => ψ n : ArithmeticFunction ℂ) s ∧
      LSeries (∏ ψ ∈ T, toArithmeticFunction fun n => ψ n : ArithmeticFunction ℂ) s =
        ∏ ψ ∈ T, LSeries ↗ψ s := by
    induction T using Finset.induction_on with
    | empty =>
      have o : ⇑(1 : ArithmeticFunction ℂ) = delta := ArithmeticFunction.one_eq_delta
      rw [Finset.prod_empty, Finset.prod_empty]
      refine ⟨?_, by rw [o, LSeries_delta]; rfl⟩
      refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
      have : n ≠ 1 := by simpa using hn
      by_cases h : n = 0 <;> simp [term_def, h, this]
    | insert ψ T hψ ih =>
      rw [Finset.prod_insert hψ, Finset.prod_insert hψ]
      exact ⟨ArithmeticFunction.LSeriesSummable_mul (single ψ).1 ih.1, by
        rw [ArithmeticFunction.LSeries_mul' (single ψ).1 ih.1, (single ψ).2, ih.2]⟩
  have := all Finset.univ
  rw [← this.2]
  exact Summable.hasSum this.1

/-- nt.analytic.l-one.proof-by-all-characters, step 2. The series of the coefficients
diverges at the reciprocal group order. -/
theorem divergence (q : ℕ) [NeZero q] :
    ¬ LSeriesSummable (a q) ((1 / (Fintype.card (ZMod q)ˣ : ℝ) : ℝ) : ℂ) := by
  set m := Fintype.card (ZMod q)ˣ with hmd
  intro h
  have hm : 0 < m := Fintype.card_pos
  have hs : Summable (fun n => ‖term (a q) ((1 / (m : ℝ) : ℝ) : ℂ) n‖) := Summable.norm h
  apply powers q m (NeZero.pos q) hm
  refine (hs.comp_injective (Nat.pow_left_injective hm.ne')).of_nonneg_of_le ?_ ?_
  · intro k
    split <;> positivity
  intro k
  simp only [Function.comp_apply, norm_term_eq, ofReal_re]
  by_cases hk : k = 0
  · subst k
    simp [zero_pow hm.ne', Real.zero_rpow (by positivity : (m : ℝ)⁻¹ ≠ 0)]
  rw [ite_eq_right (pow_ne_zero m hk)]
  split
  · rename_i hc
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact (Complex.le_def.mp ((coefficients q).2 k (Nat.pos_of_ne_zero hk) hc)).1.trans
      (re_le_norm _)
  · positivity

/-- nt.analytic.l-one.proof-by-all-characters, step 2. A zero of one factor cancels the
simple pole of the principal one, so the product is holomorphic for positive real part. -/
theorem cancelled {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1)
    (zero : value χ 1 = 0) : ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Z s = ∏ ψ : DirichletCharacter ℂ q, LSeries ↗ψ s := by
  classical
  let T : Finset (DirichletCharacter ℂ q) := {1, χ}
  refine ⟨fun s => (∏ ψ ∈ Finset.univ \ T, value ψ s) * (G q s * dslope (value χ) 1 s), ?_, ?_⟩
  · have mem1 : H ∈ 𝓝 (1 : ℂ) := openH.mem_nhds (by simp [H])
    refine DifferentiableOn.mul (DifferentiableOn.fun_finsetProd fun ψ hψ =>
      value_differentiableOn ψ ?_) (G_differentiableOn.mul
        ((Complex.differentiableOn_dslope mem1).mpr (value_differentiableOn χ h)))
    rintro rfl
    simp [T] at hψ
  · intro s hs
    have hn : s ≠ 1 := by rintro rfl; simp at hs
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun ψ hψ => (value_eq ψ ?_ hs).symm
      rintro rfl
      simp [T] at hψ
    · rw [Finset.prod_insert (by simpa using h.symm), Finset.prod_singleton, value_eq χ h hs,
        G_eq hs, dslope_of_ne _ hn, slope_def_field, zero, sub_zero]
      have := sub_ne_zero.mpr hn
      field_simp

/-- nt.analytic.l-one.proof-by-all-characters, step 2. By Landau's lemma the series would
converge where it diverges. -/
theorem nonzero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) :
    value χ 1 ≠ 0 := by
  intro zero
  obtain ⟨Z, hol, eq⟩ := cancelled h zero
  have hm : 0 < (Fintype.card (ZMod q)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have series (z : ℂ) (hz : 1 < z.re) :
      Tendsto (fun N => ∑ n ∈ Finset.range N, term (a q) z n) atTop (𝓝 (Z z)) := by
    rw [eq z hz]
    exact HasSum.tendsto_sum_nat (productSeries q hz)
  have pos : 0 ≤ (a q : ℕ → ℂ) := fun n => (coefficients q).1 n
  have conv := Landau.landau pos hol series ((1 / (Fintype.card (ZMod q)ˣ : ℝ) : ℝ) : ℂ)
    (by rw [ofReal_re]; positivity)
  exact divergence q (LSeriesHasSum.LSeriesSummable conv)

/-- The example of nt.analytic.l-one, from the character modulo 4. -/
private lemma oddSeries (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) / ((n : ℂ)+1))
        atTop (𝓝 l) ∧ l ≠ 0) :
    ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℂ)^i / (2*i+1))
      atTop (𝓝 l) ∧ l ≠ 0 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have val (n : ℕ) : χ n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl
  have ne : χ ≠ 1 := by
    intro e
    have h3 := val 3
    rw [e, ZMod.χ₄_nat_three_mod_four (by norm_num),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num))] at h3
    norm_num at h3
  obtain ⟨l, hl, h0⟩ := H 4 χ ne
  refine ⟨l, (hl.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).congr fun N => ?_, h0⟩
  simp only [Function.comp_apply, id]
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : χ ((2*N : ℕ) + 1 : ZMod 4) = (-1)^N := by
      rw [← Nat.cast_succ, val, ZMod.χ₄_eq_neg_one_pow (by omega),
        show (2*N).succ / 2 = N by omega]
      push_cast; rfl
    have e2 : χ ((2*N+1 : ℕ) + 1 : ZMod 4) = 0 := by
      rw [← Nat.cast_succ, val, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]
      simp
    rw [show 2*(N+1) = 2*N+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, e1, e2]
    push_cast
    ring

/-- nt.analytic.l-one.proof-by-all-characters, the statement nt.analytic.l-one with its
example: for a nonprincipal character the ordered series of χ(n)/n converges to a
nonzero number, and so does the alternating series of the odd reciprocals. -/
theorem lOne :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) / ((n : ℂ)+1))
        atTop (𝓝 l) ∧ l ≠ 0) ∧
    ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (-1 : ℂ)^i / (2*i+1))
      atTop (𝓝 l) ∧ l ≠ 0 := by
  have main : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∃ l : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) / ((n : ℂ)+1))
        atTop (𝓝 l) ∧ l ≠ 0 :=
    fun q _ χ h => ⟨value χ 1, value_one χ h, nonzero h⟩
  exact ⟨main, oddSeries main⟩

end Arche.Lessons.AnalyticPrimes.LOneAll
