import Arche.Lessons.LinearOde.SplitExponential

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
open Arche.Lessons.LinearOde.Exponential Arche.Lessons.LinearOde.SplitExponential

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Periods
variable {n : ℕ}

lemma vanishes (B : M n) (h : exp B = 1) (m : ℕ) (hm : B ^ (m+1) = 0) : B = 0 := by
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    have e := (exp_series_hasSum_exp' (𝕂 := ℂ) B).mul_right (B ^ m)
    have f := e.tsum_eq.trans (congrArg (· * B ^ m) h)
    rw [one_mul, tsum_eq_sum (s := Finset.range 2)] at f
    · simp [Finset.sum_range_succ, ← pow_succ'] at f
      exact ih f
    · intro k hk
      rw [smul_mul_assoc, ← pow_add, pow_eq_zero_of_le _ hm, smul_zero]
      simp only [Finset.mem_range] at hk
      omega

lemma fixed {A : M n} {T : ℝ} (h : exp (T • A) = 1) (μ : ℂ) (he : Eigenvalue A μ) :
    Complex.exp (T * μ) = 1 := by
  obtain ⟨v, v0, hv⟩ := he
  have sol : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s * μ) • v)
      (A *ᵥ Complex.exp (t * μ) • v) t := by
    intro t
    rw [mulVec_smul, hv, smul_smul]
    simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const μ).cexp.smul_const v
  have e := congrFun ((initialValue A 0 v).2.2 _ (by simp) sol) T
  rw [sub_zero, h, one_mulVec] at e
  exact smul_left_injective ℂ v0 (e.trans (one_smul ℂ v).symm)

def Diag (A : M n) := ∃ (S : (M n)ˣ) (d : Fin n → ℂ), A = S.val * diagonal d * S.inv

lemma returns (S : (M n)ˣ) (d : Fin n → ℂ) (T : ℝ)
    (h : ∀ i, Complex.exp (T * d i) = 1) :
    exp (T • (S.val * diagonal d * S.inv)) = 1 := by
  rw [exp_diagonalisable, funext h, diagonal_one, mul_one, S.val_inv]

lemma criterion (A : M n) (T : ℝ) (ht : 0 < T) :
    exp (T • A) = 1 ↔ Diag A ∧
      ∀ μ, Eigenvalue A μ → ∃ k : ℤ, μ = 2 * Real.pi * Complex.I * k / (T : ℂ) := by
  constructor
  · intro h
    obtain ⟨S,d,N,hs⟩ := exists_split A
    have e := returns S d T fun i => fixed h _ (hs.eigenvalue i)
    have hN := h
    rw [hs.exp_eq, e, one_mul] at hN
    obtain ⟨m,hm⟩ := hs.nil
    have z := vanishes _ hN m (by rw [smul_pow, pow_succ N, hm, zero_mul, smul_zero])
    have nz := (smul_eq_zero.mp z).resolve_left ht.ne'
    refine ⟨⟨S,d,by simpa [nz] using hs.sum⟩, fun μ he => ?_⟩
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (fixed h μ he)
    refine ⟨k,(eq_div_iff (by exact_mod_cast ht.ne')).mpr ?_⟩
    rw [mul_comm, hk, mul_comm]
  · rintro ⟨⟨S,d,h⟩,he⟩
    have hs : Split A S d 0 := ⟨by rw [add_zero, h], Commute.zero_right _, ⟨1, pow_one _⟩⟩
    rw [h]
    apply returns
    intro i
    obtain ⟨k,hk⟩ := he _ (hs.eigenvalue i)
    refine Complex.exp_eq_one_iff.mpr ⟨k,?_⟩
    have : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hk]
    field_simp

def swings : M 4 := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-2,0]

lemma frequency (T r : ℝ) (h : exp (T • swings) = 1)
    (he : Eigenvalue swings (r * Complex.I)) :
    ∃ k : ℤ, T * r = k * (2 * Real.pi) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (fixed h _ he)
  exact ⟨k,by simpa using congrArg Complex.im hk⟩

lemma noPeriod (T : ℝ) (ht : 0 < T) : exp (T • swings) ≠ 1 := by
  intro h
  have e₁ : Eigenvalue swings ((1 : ℝ) * Complex.I) := by
    refine ⟨![1, Complex.I, 0, 0], fun e => ?_, ?_⟩
    · simpa using congrFun e 0
    · funext i
      fin_cases i <;> simp [swings, mulVec, dotProduct, Fin.sum_univ_succ]
  have e₂ : Eigenvalue swings (Real.sqrt 2 * Complex.I) := by
    refine ⟨![0, 0, 1, Real.sqrt 2 * Complex.I], fun e => ?_, ?_⟩
    · simpa using congrFun e 2
    · funext i
      fin_cases i <;> simp [swings, mulVec, dotProduct, Fin.sum_univ_succ]
      rw [← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  obtain ⟨k,hk⟩ := frequency T 1 h e₁
  obtain ⟨l,hl⟩ := frequency T _ h e₂
  rw [mul_one] at hk
  have kn : (k : ℝ) ≠ 0 := by intro hz; rw [hz,zero_mul] at hk; exact ht.ne' hk
  apply irrational_sqrt_two
  refine ⟨(l : ℚ) / k, ?_⟩
  push_cast
  apply (div_eq_iff kn).mpr
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  rw [mul_assoc, ← hk, ← hl, mul_comm]

theorem certificate (A : M n) (T : ℝ) (ht : 0 < T) :
    (exp (T • A) = 1 ↔ Diag A ∧
      ∀ μ, Eigenvalue A μ → ∃ k : ℤ, μ = 2 * Real.pi * Complex.I * k / (T : ℂ)) ∧
    exp (T • swings) ≠ 1 :=
  ⟨criterion A T ht, noPeriod T ht⟩

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Periods
