import Arche.Lessons.Astra.ClaimsDevTopFiltersUnorderedSumsNoFirstTerm1.Ordered
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopFiltersUnorderedSumsNoFirstTerm1.Unordered
open Finset Filter

lemma positive (p : ℝ) : Summable (fun k : ℕ => ((k:ℝ)+1)^(-p)) ↔ 1 < p := by
  simpa using (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ)^(-p)) 1).trans
    (Real.summable_nat_rpow.trans (by constructor <;> intro h <;> linarith : -p < -1 ↔ 1 < p))

lemma signed (p : ℝ) :
    Summable (fun k : ℕ => (-1:ℝ)^((k+1)+1) * ((k:ℝ)+1)^(-p)) ↔ 1 < p := by
  rw [← summable_abs_iff]
  have eq (k : ℕ) : |(-1:ℝ)^((k+1)+1) * ((k:ℝ)+1)^(-p)| = ((k:ℝ)+1)^(-p) := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by positivity)]
  simp only [eq]
  exact positive p

lemma tails (p : ℝ) (h : p ≤ 1) (m : ℕ) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ n ∈ s, m < n ∧ Odd n) ∧
      B < ∑ n ∈ s, (-1:ℝ)^(n+1) * (n:ℝ)^(-p) := by
  let a (k : ℕ) := ((k:ℝ)+1)^(-(1:ℝ))
  have hn : ¬ Summable (fun k : ℕ => a (k+m)) :=
    fun t => (lt_irrefl (1:ℝ)) ((positive 1).mp ((summable_nat_add_iff m).mp t))
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun k : ℕ => a (k+m)) (by intro k; unfold a; positivity)).mp hn
  obtain ⟨N,hN⟩ := (ht.eventually (eventually_gt_atTop (2*B))).exists
  let f (k : ℕ) := 2*(k+m)+1
  refine ⟨(range N).image f, ?_, ?_⟩
  · intro n hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hn
    exact ⟨by unfold f; omega, ⟨k+m,rfl⟩⟩
  · rw [sum_image (by intro x _ y _ e; unfold f at e; omega)]
    have cmp (k : ℕ) : a (k+m) ≤ 2 * ((-1:ℝ)^(f k+1) * (f k:ℝ)^(-p)) := by
      have even : Even (f k + 1) := ⟨k+m+1, by unfold f; omega⟩
      rw [even.neg_one_pow,one_mul]
      have ge : (1:ℝ) ≤ f k := by exact_mod_cast (show 1 ≤ f k by unfold f; omega)
      have bound := Real.rpow_le_rpow_of_exponent_le ge (show -(1:ℝ) ≤ -p by linarith)
      apply le_trans _ (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2))
      unfold a
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      rw [← one_div,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
      unfold f
      push_cast
      linarith
    have hs := sum_le_sum (s := range N) (fun k _ => cmp k)
    rw [← mul_sum] at hs
    linarith

theorem certificate (p : ℝ) (hp : 0 < p) :
    (Summable (fun k : ℕ => ((k:ℝ)+1)^(-p)) ↔ 1 < p) ∧
    (Summable (fun k : ℕ => (-1:ℝ)^((k+1)+1) * ((k:ℝ)+1)^(-p)) ↔ 1 < p) ∧
    (∃ l : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ range N,
      (-1:ℝ)^((k+1)+1) * ((k:ℝ)+1)^(-p)) atTop (nhds l)) ∧
    (p ≤ 1 → ∀ (m : ℕ) (B : ℝ), ∃ s : Finset ℕ, (∀ n ∈ s, m < n ∧ Odd n) ∧
      B < ∑ n ∈ s, (-1:ℝ)^(n+1) * (n:ℝ)^(-p)) :=
  ⟨positive p, signed p, Ordered.certificate p hp, tails p⟩
end Arche.Lessons.Astra.ClaimsDevTopFiltersUnorderedSumsNoFirstTerm1.Unordered
