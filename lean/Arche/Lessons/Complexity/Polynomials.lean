import Mathlib

namespace Arche.Lessons.Complexity.Polynomials

open Polynomial Finset ZMod
noncomputable section
variable {n : ℕ} [NeZero n]

def pad (p : ℂ[X]) (x : ZMod n) := p.coeff x.val

lemma evaluate (p : ℂ[X]) (hp : p.natDegree < n) (k : ZMod n) :
    𝓕 (pad p) k = p.eval (stdAddChar (-k)) := by
  rw [dft_apply, eval_eq_sum_range' hp]
  refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt) ?_ ?_ ?_
  · intro j _ l _ h
    simpa using congrArg (fun t : ℕ => (t : ZMod n)) h
  · intro i hi
    exact ⟨i,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro j _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
      mul_neg, smul_eq_mul, mul_comm]
    rfl

/-- logic.complexity.polynomials.proof. Recover every padded product coefficient. -/
theorem recover (m : ℕ) (f g : ℂ[X]) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (hn : 2*m ≤ n) (x : ZMod n) :
    (n : ℂ)⁻¹ * 𝓕 (fun k : ZMod n => 𝓕 (pad f) k * 𝓕 (pad g) k) (-x) =
      (f*g).coeff x.val := by
  have hh : (f*g).natDegree < n := lt_of_le_of_lt natDegree_mul_le (by omega)
  have point : (fun k : ZMod n => 𝓕 (pad f) k * 𝓕 (pad g) k) =
      𝓕 (pad (f*g) : ZMod n → ℂ) := by
    funext k
    rw [evaluate f (by omega), evaluate g (by omega), evaluate _ hh, eval_mul]
  rw [point, dft_dft]
  simp [smul_eq_mul, pad, NeZero.ne n]

lemma padding (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2*n := by
  refine ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl, ?_⟩
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have lt : 2^k < n := Nat.pow_lt_of_lt_clog (by omega : k < Nat.clog 2 n)
    rw [pow_succ]
    omega

open Real

def fftCost (r : ℕ) : ℝ := 3/2 * r * 2^r

/-- logic.complexity.polynomials.proof. Three cited transforms, products and scaling. -/
theorem budget (m : ℕ) (hm : 1 ≤ m) :
    let r := Nat.clog 2 (2*m)
    2*m ≤ 2^r ∧
    2*fftCost r + 2^r + (fftCost r + 2^r) ≤ 44*m*(1 + logb 2 m) := by
  intro r
  obtain ⟨lo,hi⟩ := padding (2*m) (by omega)
  refine ⟨lo,?_⟩
  have b : (2:ℝ)^r ≤ 2*(2*(m:ℝ)) := by exact_mod_cast hi
  have lr := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) b
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [logb_pow, logb_mul (by norm_num) (by positivity),
    logb_mul (by norm_num) mp.ne', show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at lr
  have lm : 0 ≤ logb 2 m := div_nonneg (log_nonneg (by exact_mod_cast hm))
    (log_nonneg (by norm_num))
  unfold fftCost
  calc
    _ = (9/2*(r:ℝ)+2)*2^r := by ring
    _ ≤ (9/2*(2+logb 2 m)+2)*(2*(2*m)) := by
      gcongr
      linarith
    _ ≤ _ := by nlinarith
end

end Arche.Lessons.Complexity.Polynomials
