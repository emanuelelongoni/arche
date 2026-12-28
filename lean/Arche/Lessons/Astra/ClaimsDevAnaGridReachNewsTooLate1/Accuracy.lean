import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Evolve
import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Samples

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Accuracy
open Shared Evolve
noncomputable section

private def start (n : ℕ) (j : ℤ) := hump (mesh n j)

private lemma zero (n : ℕ) (hn : 0 < n) (j : ℤ) (far : (n : ℤ) < |j|) :
    start n j = 0 := by
  unfold start hump mesh
  rw [ite_eq_right]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*(n:ℝ)), not_lt,
    le_div_iff₀ (by positivity)]
  have e : (n:ℝ) < |(j:ℝ)| := by exact_mod_cast far
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma support (n : ℕ) (hn : 0 < n) (both : Bool) (k : ℕ) (j : ℤ)
    (far : (n : ℤ) + k < |j|) : (update both)^[k] (start n) j = 0 := by
  induction k generalizing j with
  | zero => exact zero n hn j (by omega)
  | succ k ih =>
    have := abs_le.mp (show |j| ≤ |j+1| + 1 by simpa using abs_sub (j+1) 1)
    have hp : |j| ≤ |j+1| + 1 := by simpa using abs_sub (j+1) 1
    have hm : |j| ≤ |j-1| + 1 := by simpa using abs_add_le (j-1) 1
    rw [Function.iterate_succ_apply', update, ih j (by omega),
      ih (j+1) (by omega), ih (j-1) (by omega)]
    simp

private lemma finite (n : ℕ) (hn : casesN n) (both : Bool) :
    (Set.range (error n both)).Finite := by
  have pos : 0 < n := by unfold casesN at hn; omega
  refine ((Set.finite_Icc (-(2*(n:ℤ))) (2*n)).image (error n both)).insert 0 |>.subset ?_
  rintro _ ⟨j,rfl⟩
  by_cases near : |j| ≤ 2*(n:ℤ)
  · exact Or.inr ⟨j, abs_le.mp near, rfl⟩
  left
  unfold error
  rw [← Samples.translate n hn]
  change |(update both)^[n] (start n) j - start n (j - (↑(n/2 : ℕ) : ℤ))| = 0
  have hm : |j| ≤ |j-(↑(n/2 : ℕ) : ℤ)| + (↑(n/2 : ℕ) : ℤ) := by
    simpa only [sub_add_cancel, abs_of_nonneg (Int.natCast_nonneg (n/2))] using abs_add_le (j-(↑(n/2 : ℕ) : ℤ)) (↑(n/2 : ℕ) : ℤ)
  rw [support n pos both n j (by omega), zero n pos _ (by omega), sub_zero, abs_zero]

/-- At each step the integer stencil magnifies the absolute error by at most
the sum of the absolute coefficients, bounded by six for either rule. -/
private lemma evolve (c : ℕ → ℤ) (n : ℕ) (both : Bool)
    (base : ∀ j, |(initial c n j : ℝ) - D * hump (mesh n j)| ≤ 1) (k : ℕ) (j : ℤ) :
    |(approx c n both k j : ℝ) - (D:ℝ)*4^k * (update both)^[k] (start n) j| ≤ 6^k := by
  induction k generalizing j with
  | zero => simpa [start,approx] using base j
  | succ k ih =>
    have mid := abs_le.mp (ih j)
    have left := abs_le.mp (ih (j-1))
    have right := abs_le.mp (ih (j+1))
    rw [Function.iterate_succ_apply', approx, pow_succ, pow_succ, update]
    unfold stencil
    cases both <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;>
      push_cast <;> rw [abs_le] <;> constructor <;> linarith [show (0:ℝ) ≤ 6^k by positivity]

private def diff (c : ℕ → ℤ) (n : ℕ) (both : Bool) (j : ℤ) : ℤ :=
  |approx c n both n j - 4^n * initial c n (j - (↑(n/2 : ℕ) : ℤ))|

private lemma enclose (c : ℕ → ℤ) (n : ℕ) (hn : casesN n) (both : Bool)
    (base : ∀ j, |(initial c n j : ℝ) - D * hump (mesh n j)| ≤ 1) (j : ℤ) :
    |(diff c n both j : ℝ) - (D:ℝ)*4^n * error n both j| ≤ 6^n + 4^n := by
  let i := j - (↑(n/2 : ℕ) : ℤ)
  have init := mul_le_mul_of_nonneg_left (base i) (show (0:ℝ) ≤ 4^n by positivity)
  have cast : (diff c n both j : ℝ) = |(approx c n both n j:ℝ) - 4^n * (initial c n i:ℝ)| := by
    unfold diff i
    push_cast
    rfl
  change |(diff c n both j : ℝ) - (D:ℝ)*4^n *
    (|(update both)^[n] (start n) j - hump (mesh n j - 1/4)|)| ≤ _
  rw [cast, ← Samples.translate n hn, ← abs_of_nonneg (show (0:ℝ) ≤ (D:ℝ)*4^n by unfold D; positivity),
    ← abs_mul]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 4^n by positivity), ← abs_mul] at init
  rw [abs_of_nonneg (show (0:ℝ) ≤ 4^n by positivity)] at init
  have e := abs_le.mp (evolve c n both base n j)
  have h := abs_le.mp init
  unfold i at h ⊢
  rw [abs_le]
  constructor <;> linarith

theorem accurate (c : ℕ → ℤ)
    (bound : ∀ i : ℕ, i ≤ 64 → |(c i : ℝ) - 10^40 * Real.cos (Real.pi * i / 64)| ≤ 1)
    (n : ℕ) (hn : casesN n) (both : Bool) (a b : ℤ)
    (upper : ∀ j, 200*(|approx c n both n j - 4^n * initial c n (j - (↑(n/2 : ℕ) : ℤ))| +
      (6^n + 4^n)) < b * (D * 4^n))
    (lower : ∃ j, a * (D * 4^n) < 200*(|approx c n both n j -
      4^n * initial c n (j - (↑(n/2 : ℕ) : ℤ))| - (6^n + 4^n))) :
    ∃ m, IsGreatest (Set.range (error n both)) m ∧ (a:ℝ)/200 < m ∧ m < (b:ℝ)/200 := by
  have mx := (finite n hn both).isCompact.isGreatest_sSup (Set.range_nonempty _)
  have estimate (j : ℤ) := abs_le.mp (enclose c n hn both (Samples.sample c bound n hn) j)
  have dp : 0 < (D:ℝ)*4^n := by unfold D; positivity
  refine ⟨_,mx,?_,?_⟩
  · obtain ⟨j,h⟩ := lower
    have low : (a:ℝ) * (D * 4^n) < 200*((diff c n both j:ℝ) - (6^n+4^n)) := by
      exact_mod_cast h
    apply lt_of_lt_of_le _ (mx.2 (Set.mem_range_self j))
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith [estimate j]
  · obtain ⟨j,e⟩ := mx.1
    have high : 200*((diff c n both j:ℝ) + (6^n+4^n)) < (b:ℝ) * (D * 4^n) := by
      exact_mod_cast upper j
    rw [← e]
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith [estimate j]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Accuracy
