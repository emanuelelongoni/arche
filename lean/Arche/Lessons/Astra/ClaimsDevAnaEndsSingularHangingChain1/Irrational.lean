import Mathlib

open Nat Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Irrational

private def scaled (q n : ℕ) : ℝ := (q.factorial : ℝ)^2 * (1 / (n.factorial : ℝ)^2)

private lemma pos (q n : ℕ) : 0 < scaled q n := by
  have h := Nat.factorial_pos q
  have g := Nat.factorial_pos n
  unfold scaled
  positivity

private lemma bound {q : ℕ} (hq : 0 < q) (j : ℕ) :
    scaled q (q+j) ≤ (1/4 : ℝ)^j := by
  induction j with
  | zero =>
    have h : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
    simp [scaled, h]
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    have h : (2 : ℝ) ≤ ((q+j+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q+j+1)
    have hs : (4 : ℝ) ≤ ((q+j+1 : ℕ) : ℝ)^2 := by nlinarith
    unfold scaled
    rw [factorial_succ, Nat.cast_mul, mul_pow]
    have hp : (0 : ℝ) < ((q+j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    field_simp
    nlinarith

private lemma head (q : ℕ) :
    ∃ z : ℤ, (z : ℝ) = ∑ i ∈ range (q+1), scaled q i := by
  refine ⟨↑(∑ i ∈ range (q+1), (q.factorial / i.factorial)^2), ?_⟩
  rw [Int.cast_natCast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd := Nat.factorial_dvd_factorial (show i ≤ q by simpa using mem_range.mp hi)
  have hp : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  rw [Nat.cast_pow, Nat.cast_div hd hp, div_pow]
  unfold scaled
  ring

private lemma whole (r : ℚ) :
    ∃ z : ℤ, (z : ℝ) = (r.den.factorial : ℝ)^2 * (r : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial r.den_pos (le_refl _)
  refine ⟨↑r.den * (k : ℤ)^2 * r.num, ?_⟩
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def, hk]
  push_cast
  field_simp

theorem certificate : Irrational (∑' n : ℕ, 1 / (n.factorial : ℝ)^2) := by
  rintro ⟨r, hr⟩
  let q := r.den
  let tail := fun j => scaled q (j+(q+1))
  have ht (j : ℕ) : tail j ≤ 1/4 * (1/4 : ℝ)^j := by
    unfold tail
    rw [show j+(q+1) = q+(j+1) by omega, ← pow_succ' (1/4 : ℝ) j]
    exact bound r.den_pos _
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) < 1)
  have hs : Summable tail :=
    Summable.of_nonneg_of_le (fun j => (pos q _).le) ht (hg.mul_left _)
  have lower : 0 < ∑' j, tail j := hs.tsum_pos (fun j => (pos q _).le) 0 (pos q _)
  have upper : ∑' j, tail j ≤ 1/3 := by
    refine (hs.tsum_le_tsum ht (hg.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum : Summable (scaled q) := (summable_nat_add_iff (q+1)).mp hs
  obtain ⟨a, ha⟩ := head q
  obtain ⟨b, hb⟩ := whole r
  rw [hr, ← tsum_mul_left] at hb
  have he : (a : ℝ) + (∑' j, tail j) = (b : ℝ) := by
    rw [ha, hb]
    exact hsum.sum_add_tsum_nat_add (q+1)
  have hlt : a < b := by exact_mod_cast (by linarith : (a : ℝ) < b)
  have hge : a + 1 ≤ b := by omega
  have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hge
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Irrational
