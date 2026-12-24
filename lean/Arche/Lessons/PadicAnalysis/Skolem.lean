import Arche.Lessons.PadicAnalysis.Integers
import Arche.Lessons.PadicAnalysis.SkolemMatrices
import Arche.Lessons.PadicAnalysis.Strassmann
import Mathlib.RingTheory.Polynomial.Pochhammer

open Filter Topology Finset Matrix
namespace Arche.Lessons.PadicAnalysis.Skolem
open Shared Sums LogarithmTerms

section interpolation
variable {p : ℕ} [hp : Fact p.Prime]

/-- Step 2. The numbers `p^k / k!` tend to zero for `p ≥ 3`, since `1/p < p^(-1/(p-1))`. -/
lemma quotients_tendsto (odd : p ≠ 2) :
    Tendsto (fun k : ℕ => ‖(p:ℚ_[p])^k / k.factorial‖) atTop (𝓝 0) := by
  have small : ‖(p:ℚ_[p])‖ < rho p := by
    rw [Padic.norm_p]
    exact Integers.inv_lt_rho odd
  exact tendsto_zero_iff_norm_tendsto_zero.mp (exp_sums p small).tendsto

/-- The coefficients of the polynomial `x (x-1) ⋯ (x-k+1)`. -/
noncomputable def falling (k j : ℕ) : ℤ := (descPochhammer ℤ k).coeff j

lemma falling_zero {k j : ℕ} (h : k < j) : falling k j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree])

lemma falling_sum (x : ℤ_[p]) (k : ℕ) :
    ∏ i ∈ range k, ((x:ℚ_[p]) - i) = ∑ j ∈ range (k+1), (falling k j : ℚ_[p]) * (x:ℚ_[p])^j := by
  rw [← descPochhammer_eval_eq_prod_range, ← descPochhammer_map (Int.castRingHom ℚ_[p]),
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (n := k+1)
      (by rw [descPochhammer_natDegree]; omega)]
  rfl

/-- Step 2. A series `∑ b k * p^k * binom x k` with `b k` in `ℤ_p` can be ordered by powers of `x`,
by the theorem on double series. The new coefficients do not depend on `x`. -/
theorem power_series (odd : p ≠ 2) (b : ℕ → ℤ_[p]) :
    ∃ a : ℕ → ℚ_[p], Tendsto a atTop (𝓝 0) ∧ ∀ (x : ℤ_[p]) (s : ℚ_[p]),
      Sums (fun k => (b k : ℚ_[p]) * p^k * binom x k) s → Sums (fun j => a j * (x:ℚ_[p])^j) s := by
  let t (j k : ℕ) : ℚ_[p] := b k * (p^k / k.factorial) * falling k j
  have few (x : ℤ_[p]) : FewLarge fun j k => t j k * (x:ℚ_[p])^j := by
    refine fewLarge (quotients_tendsto odd) (fun j k => ?_) fun j k h => ?_
    · have one : ‖(b k : ℚ_[p])‖ ≤ 1 := (b k).2
      have two : ‖(falling k j : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
      have three : ‖(x : ℚ_[p])^j‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) x.2
      simp only [t, norm_mul _ (falling k j : ℚ_[p]), norm_mul (b k : ℚ_[p]), norm_mul _ (_^j)]
      calc _ ≤ 1 * ‖(p:ℚ_[p])^k / k.factorial‖ * 1 * 1 := by gcongr
        _ = _ := by ring
    · simp [t, falling_zero h]
  have base := few 1
  simp only [PadicInt.coe_one, one_pow, mul_one] at base
  choose a ha using fun j => converges (row_tendsto base j)
  refine ⟨a, rows_tendsto base ha, fun x s hs => ?_⟩
  obtain ⟨r, c, l, hr, hc, hl, hl'⟩ := double _ (few x)
  have row (j : ℕ) : r j = a j * (x:ℚ_[p])^j := (hr j).unique ((ha j).mul_right _)
  have col (k : ℕ) : c k = b k * p^k * binom x k := by
    rw [(hc k).unique (sums_finite (k+1) fun j hj => by
      simp [t, falling_zero (show k < j by omega)]), binom, falling_sum]
    simp only [t, mul_assoc, ← mul_sum]
    ring
  have : l = s := hl'.unique (hs.congr fun k => (col k).symm)
  exact this ▸ hl.congr row

end interpolation

/-- nt.padic-analysis.skolem.proof (Skolem, Mahler, Lech). Let `u n` be rational numbers with
`u (n+d) = c 1 * u (n+d-1) + ⋯ + c d * u n` for all `n`, and `c d ≠ 0`. There is `N ≥ 1` such that in
each class modulo `N` either all or only finitely many `u n` are zero. -/
theorem skolem (d : ℕ) (hd : 1 ≤ d) (c u : ℕ → ℚ) (hc : c d ≠ 0)
    (h : ∀ n, u (n+d) = ∑ i ∈ Icc 1 d, c i * u (n+d-i)) :
    ∃ N, 1 ≤ N ∧ ∀ r < N, (∀ m, u (r + N*m) = 0) ∨ {m : ℕ | u (r + N*m) = 0}.Finite := by
  obtain ⟨p, prime, odd, N, hN, M, B, l, w, formula⟩ := SkolemMatrices.matrices u c d hd hc h
  refine ⟨N, hN, fun r _ => or_iff_not_imp_right.mpr fun inf => ?_⟩
  let b (k : ℕ) : ℤ_[p] := l ⬝ᵥ (M^r * B^k) *ᵥ w
  obtain ⟨a, ta, ha⟩ := power_series odd b
  -- the binomial formula for `(1 + pB)^m`
  have series (m : ℕ) : Sums (fun j => a j * (m:ℚ_[p])^j) (u (r + N*m)) := by
    rw [← PadicInt.coe_natCast]
    refine ha m _ ?_
    have fin := sums_finite (x := fun k => (b k : ℚ_[p]) * p^k * binom (m:ℤ_[p]) k) (m+1)
      fun k hk => by rw [binom_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    have e : (1 + (p:ℤ_[p]) • B)^m = ∑ k ∈ range (m+1), ((p:ℤ_[p])^k * m.choose k) • B^k := by
      rw [add_comm, (Commute.one_right _).add_pow]
      refine sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul,
        mul_comm]
    have : (l ⬝ᵥ (M^r * (1 + (p:ℤ_[p]) • B)^m) *ᵥ w : ℤ_[p]) =
        ∑ k ∈ range (m+1), b k * p^k * m.choose k := by
      rw [e, mul_sum, sum_mulVec, dotProduct_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    rw [formula, this, PadicInt.coe_sum]
    simpa [binom_nat] using fin
  -- infinitely many zeros, so all coefficients are zero
  have zero : a = 0 := by
    refine Strassmann.same_coefficients a 0 ta tendsto_const_nhds ?_
    refine (Set.Infinite.image (f := fun m : ℕ => (m : ℚ_[p])) (Nat.cast_injective.injOn) inf).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨by simpa using Padic.norm_int_le_one (p := p) m, 0, ?_, by simp [Shared.Sums]⟩
    have := series m
    rwa [show u (r + N*m) = 0 from hm, Rat.cast_zero] at this
  intro m
  have := (series m).unique (m := 0) (by simp [zero, Shared.Sums])
  exact_mod_cast this

end Arche.Lessons.PadicAnalysis.Skolem
