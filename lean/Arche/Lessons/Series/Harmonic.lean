import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Series.Harmonic

def term (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
def H (n : ℕ) := ∑ i ∈ range n, term i

private lemma pos (n : ℕ) : 0 ≤ term n := by unfold term; positivity

private lemma growth (h : ¬ Summable term) : Tendsto H atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have ex : ∃ n, b < H n := by
    by_contra! e
    exact h (summable_of_sum_range_le pos e)
  obtain ⟨n,hn⟩ := ex
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => pos i))

/-- ana.series.harmonic.proof-by-blocks. -/
theorem blocks : (∀ k : ℕ, 1 + (k:ℝ)/2 ≤ H (2^k)) ∧
    ¬ Summable term ∧ Tendsto H atTop atTop := by
  have step (k : ℕ) : 1 + (k:ℝ)/2 ≤ H (2^k) := by
    induction k with
    | zero => norm_num [H, term]
    | succ k ih =>
      have bound : 1/2 ≤ ∑ i ∈ Ico (2^k) (2^(k+1)), term i := by
        calc
          _ = ∑ _i ∈ Ico (2^k) (2^(k+1) : ℕ), 1 / (2:ℝ)^(k+1) := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Ico, pow_succ, Nat.mul_two,
              Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
            field_simp
          _ ≤ _ := by
            apply sum_le_sum
            intro i hi
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (mem_Ico.mp hi).2
      unfold H at *
      rw [← sum_range_add_sum_Ico term (show 2^k ≤ (2:ℕ)^(k+1) by rw [pow_succ]; omega)]
      push_cast
      linarith
  have div : ¬ Summable term := by
    intro hs
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * ∑' i, term i)
    have h := (step k).trans (hs.sum_le_tsum _ (fun i _ => pos i))
    linarith
  exact ⟨step, div, growth div⟩

/-- ana.series.harmonic.proof-by-logarithms. -/
theorem logarithms : (∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ H n) ∧
    ¬ Summable term ∧ Tendsto H atTop atTop := by
  have diff (n : ℕ) : Real.log ((n:ℝ)+1+1) - Real.log (n+1) ≤ term n := by
    rw [← Real.log_div (by positivity) (by positivity), Real.log_le_iff_le_exp (by positivity)]
    calc
      _ = term n + 1 := by unfold term; field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have bound (n : ℕ) : Real.log ((n:ℝ)+1) ≤ H n := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      unfold H at *
      rw [sum_range_succ, Nat.cast_succ]
      linarith [diff n]
  have div : ¬ Summable term := by
    intro hs
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (∑' i, term i))
    have h := (bound n).trans (hs.sum_le_tsum _ (fun i _ => pos i))
    rw [Real.log_le_iff_le_exp (by positivity)] at h
    linarith
  exact ⟨bound, div, growth div⟩

/-- ana.series.harmonic.proof-by-odd-and-even-terms. Index zero denotes the first odd denominator. -/
theorem parity : ¬ Summable term ∧ Tendsto H atTop atTop := by
  have div : ¬ Summable term := by
    intro hs
    let S := ∑' i, term i
    let odd := fun k => term (2*k)
    let even := fun k => term (2*k+1)
    have sub (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k) : Summable (fun k => term (f k)) := by
      apply summable_of_sum_range_le (fun k => pos _) (c := S)
      intro n
      apply le_trans _ (hs.sum_le_tsum (range n) (fun i _ => pos i))
      apply sum_le_sum
      intro i _
      unfold term
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hf i) 1)
    have ho : Summable odd := sub _ (by intro k; omega)
    have he : Summable even := sub _ (by intro k; omega)
    have half : HasSum even (S/2) := by
      rw [div_eq_mul_inv]
      apply (hs.hasSum.mul_right (2:ℝ)⁻¹).congr_fun
      intro k
      unfold even term
      push_cast
      field_simp
      ring
    have split : (∑' k, odd k) + S/2 = S :=
      (HasSum.even_add_odd (f := term) ho.hasSum half).unique hs.hasSum
    have gap (k : ℕ) : even k < odd k := by
      unfold even odd term
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast
      linarith
    have hd := ho.sub he
    have lower := hd.sum_le_tsum {0} (fun k _ => sub_nonneg.mpr (gap k).le)
    rw [sum_singleton, ho.tsum_sub he, half.tsum_eq] at lower
    have first : odd 0 - even 0 = 1/2 := by norm_num [odd, even, term]
    linarith
  exact ⟨div, growth div⟩

end Arche.Lessons.Series.Harmonic
