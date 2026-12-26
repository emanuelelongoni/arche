import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Swing

open Matrix
noncomputable section

def step (h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + h * (x.2 - h*x.1), x.2 - h*x.1)

def form (c : ℝ) (x : ℝ × ℝ) : ℝ := x.1^2 + x.2^2 + c*x.1*x.2

theorem six :
    step 1 (1,0) = (0,-1) ∧ step 1 (0,-1) = (-1,-1) ∧ step 1 (-1,-1) = (-1,0) ∧
    step 1 (-1,0) = (0,1) ∧ step 1 (0,1) = (1,1) ∧ step 1 (1,1) = (1,0) ∧
    ∀ c : ℝ, (∃ r : ℝ, form c (1,0) = r ∧ form c (0,-1) = r ∧ form c (-1,-1) = r ∧
      form c (-1,0) = r ∧ form c (0,1) = r ∧ form c (1,1) = r) ↔ c = -1 := by
  refine ⟨by norm_num [step], by norm_num [step], by norm_num [step], by norm_num [step],
    by norm_num [step], by norm_num [step], fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨r, h, _, _, _, _, h'⟩
    norm_num [form] at h h'
    linarith
  · rintro rfl
    exact ⟨1, by norm_num [form]⟩

theorem positive {h : ℝ} (hp : 0 < h) (hu : h < 2) (q p : ℝ) :
    0 ≤ q^2 + p^2 - h*q*p ∧ (q^2 + p^2 - h*q*p = 0 ↔ q = 0 ∧ p = 0) ∧
    (q ≠ 0 ∨ p ≠ 0 → 0 < q^2 + p^2 - h*q*p) := by
  have bound : (2-h)/2 * (q^2+p^2) ≤ q^2+p^2-h*q*p := by
    nlinarith [mul_nonneg hp.le (sq_nonneg (q-p))]
  have pos : q ≠ 0 ∨ p ≠ 0 → 0 < q^2 + p^2 - h*q*p := by
    intro he
    apply lt_of_lt_of_le _ bound
    have : 0 < 2-h := by linarith
    rcases he with hq|hp' <;> positivity
  refine ⟨le_trans (mul_nonneg (by linarith) (by positivity)) bound, ⟨?_, ?_⟩, pos⟩
  · intro e
    by_contra! hn
    exact (pos (by tauto)).ne e.symm
  · rintro ⟨rfl, rfl⟩
    simp

def M (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1-h^2, h; -h, 1]

lemma apply_step (h : ℝ) (x : ℝ × ℝ) :
    M h *ᵥ ![x.1, x.2] = ![(step h x).1, (step h x).2] := by
  ext i
  fin_cases i <;> simp [M, step, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma returns (h : ℝ) (n : ℕ) (hn : M h ^ n = 1) : (step h)^[n] = id := by
  have iter (k : ℕ) (x : ℝ × ℝ) :
      M h ^ k *ᵥ ![x.1, x.2] = ![((step h)^[k] x).1, ((step h)^[k] x).2] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, apply_step, Function.iterate_succ_apply']
  funext x
  have e := iter n x
  rw [hn, Matrix.one_mulVec] at e
  exact Prod.ext (congrFun e.symm 0) (congrFun e.symm 1)

theorem back :
    (∀ h x, M h *ᵥ ![x.1, x.2] = ![(step h x).1, (step h x).2]) ∧
    (∀ h : ℝ, (M h).det = 1 ∧ (M h).trace = 2-h^2 ∧ M h ^ 2 = (2-h^2) • M h - 1) ∧
    M 1 ^ 3 = -1 ∧ M 1 ^ 6 = 1 ∧ M (√2) ^ 2 = -1 ∧ M (√2) ^ 4 = 1 ∧
    (step 1)^[6] = id ∧ (step (√2))^[4] = id := by
  have eq (h : ℝ) : M h ^ 2 = (2-h^2) • M h - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h3 : M 1 ^ 3 = -1 := by
    have h2 := eq 1
    norm_num at h2
    rw [pow_succ, h2, sub_mul, one_mul, ← sq, h2]
    abel
  have h6 : M 1 ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, h3, neg_sq, one_pow]
  have h2 : M (√2) ^ 2 = -1 := by rw [eq, Real.sq_sqrt (by norm_num)]; simp
  have h4 : M (√2) ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, h2, neg_sq, one_pow]
  refine ⟨apply_step, fun h => ⟨?_, ?_, eq h⟩, h3, h6, h2, h4, returns _ _ h6, returns _ _ h4⟩
  · simp [M, Matrix.det_fin_two]
    ring
  · simp [M, Matrix.trace, Fin.sum_univ_two]
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Swing
