import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Corner

open Matrix

def B (n : ℕ) (c : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  of fun i j => if i.val+1 = j.val then 1 else if i = Fin.last n ∧ j = 0 then c else 0

lemma equation (n : ℕ) (c μ : ℂ) (x : Fin (n+1) → ℂ) (hx : x ≠ 0)
    (e : B n c *ᵥ x = μ • x) : μ^(n+1) = c := by
  have step (i j : Fin (n+1)) (h : i.val+1 = j.val) : x j = μ*x i := by
    have ne : i ≠ Fin.last n := by intro eq; subst i; simp at h; omega
    have h' := congrFun e i
    rw [mulVec, dotProduct, Finset.sum_eq_single j] at h'
    · simpa [B,h,ne] using h'
    · intro k _ hk
      have nn : i.val+1 ≠ k.val := fun H => hk (Fin.ext (by omega))
      simp [B,nn,ne]
    · simp
  have last : c*x 0 = μ*x (Fin.last n) := by
    have h' := congrFun e (Fin.last n)
    rw [mulVec,dotProduct,Finset.sum_eq_single 0] at h'
    · simpa [B] using h'
    · intro k _ hk
      have nn : n+1 ≠ k.val := by omega
      simp [B,nn,hk]
    · simp
  have formula (k : ℕ) (hk : k < n+1) : x ⟨k,hk⟩ = μ^k*x 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step ⟨k,by omega⟩ ⟨k+1,hk⟩ rfl,ih (by omega),pow_succ',mul_assoc]
  have h0 : x 0 ≠ 0 := by
    intro he
    apply hx
    ext i
    simpa [he] using formula i.val i.isLt
  have endv : x (Fin.last n) = μ^n*x 0 := formula n (by omega)
  apply mul_right_cancel₀ h0
  rw [last,endv,pow_succ',mul_assoc]

lemma magnitude (μ : ℂ) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r)
    (h : μ^n = (r:ℂ)^n) : ‖μ‖ = r := by
  have e := congrArg norm h
  rw [norm_pow,norm_pow, Complex.norm_real,Real.norm_of_nonneg hr.le] at e
  exact (pow_left_strictMonoOn₀ hn.ne').injOn (norm_nonneg μ) hr.le e

theorem corner :
    (∀ n c μ x, x ≠ 0 → B n c *ᵥ x = μ • x → μ^(n+1) = c) ∧
    (∀ μ : ℂ, μ^2 = 1/10000 → ‖μ‖ = 1/100 ∧ 1/‖μ‖ = 100) ∧
    (∀ μ : ℂ, μ^3 = 1/1000 → ‖μ‖ = 1/10 ∧ 1/‖μ‖ = 10) ∧
    (∀ μ : ℂ, μ^4 = 1/10000 → ‖μ‖ = 1/10 ∧ 1/‖μ‖ = 10) := by
  refine ⟨equation, ?_, ?_, ?_⟩
  · intro μ h
    rw [magnitude μ 2 (by decide) (1/100) (by norm_num) (by rw [h]; norm_num)]
    norm_num
  · intro μ h
    rw [magnitude μ 3 (by decide) (1/10) (by norm_num) (by rw [h]; norm_num)]
    norm_num
  · intro μ h
    rw [magnitude μ 4 (by decide) (1/10) (by norm_num) (by rw [h]; norm_num)]
    norm_num

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Corner
