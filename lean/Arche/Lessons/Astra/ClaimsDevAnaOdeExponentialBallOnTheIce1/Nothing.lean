import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Nothing
open Matrix
open NormedSpace (exp)
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma positive (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (i j : ι) :
    0 ≤ exp B i j := by
  have hn (n : ℕ) (a b : ι) : 0 ≤ (B ^ n) a b := by
    induction n generalizing a b with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih a k) (hB k b)
  have s := Matrix.hasSum_iff.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B) i j
  apply s.nonneg
  intro n
  rw [Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) (hn _ _ _)

lemma shift (A : Matrix ι ι ℝ) (off : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : ι) :
    0 ≤ exp A i j := by
  let c := ∑ k, |A k k|
  let B := A + c • (1 : Matrix ι ι ℝ)
  have hB (a b) : 0 ≤ B a b := by
    simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : a = b
    · subst b
      rw [one_apply_eq,mul_one]
      have hc : -A a a ≤ c := (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun k => |A k k|) (fun k _ => abs_nonneg _) (Finset.mem_univ a))
      linarith
    · rw [one_apply_ne h,mul_zero,add_zero]; exact off _ _ h
  have e : A = algebraMap ℝ (Matrix ι ι ℝ) (-c) + B := by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul]
    unfold B
    abel
  have h1 : exp (algebraMap ℝ (Matrix ι ι ℝ) (-c)) =
      algebraMap ℝ (Matrix ι ι ℝ) (Real.exp (-c)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have commute : Commute (algebraMap ℝ (Matrix ι ι ℝ) (-c)) B := Algebra.commutes _ _
  rw [e,Matrix.exp_add_of_commute _ _ commute,h1,← Algebra.smul_def,
    Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (positive _ hB _ _)

lemma columns (A : Matrix ι ι ℝ) (h : ∀ j, ∑ i, A i j = 0) (j : ι) :
    ∑ i, exp A i j = 1 := by
  have kill (M : Matrix ι ι ℝ) : ∑ i, (A * M) i j = 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,h]
  have s := hasSum_sum (s := Finset.univ) fun i _ =>
    Matrix.hasSum_iff.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A) i j
  apply s.unique
  refine hasSum_single 0 ?_ |>.trans_eq ?_
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,pow_succ',kill,mul_zero]
  · simp [Matrix.one_apply]

lemma stationary [Nonempty ι] (A : Matrix ι ι ℝ) (off : ∀ i j, i ≠ j → 0 ≤ A i j)
    (h : ∀ j, ∑ i, A i j = 0) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ A *ᵥ w = 0 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  have e : (1 : ι → ℝ) ᵥ* A = 0 := by
    funext j
    simp [vecMul,dotProduct,h]
  obtain ⟨v,hv,av⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr
    (Matrix.exists_vecMul_eq_zero_iff.mp ⟨1,one_ne_zero,e⟩)
  let u := fun i => |v i|
  have ge (i : ι) : 0 ≤ (A *ᵥ u) i := by
    have eq : ∑ j, A i j * v j = 0 := congrFun av i
    change 0 ≤ ∑ j, A i j * |v j|
    rcases le_total 0 (v i) with hi | hi
    · rw [← eq]
      apply Finset.sum_le_sum
      intro j _
      by_cases he : i = j
      · subst j; rw [abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (off i j he)
    · have en : ∑ j, A i j * (-v j) = 0 := by simp [Finset.sum_neg_distrib,eq]
      calc
        _ = ∑ j, A i j * (-v j) := en.symm
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          by_cases he : i = j
          · subst j; rw [abs_of_nonpos hi]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (off i j he)
  have total : ∑ i, (A *ᵥ u) i = 0 := by
    simp only [mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,h]
  have au : A *ᵥ u = 0 := funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ge j)).mp total i (Finset.mem_univ _)
  have pos : 0 < ∑ i, u i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨i,Finset.mem_univ _,abs_pos.mpr hi⟩
  let w := (∑ i, u i)⁻¹ • u
  have hw : ∑ i, w i = 1 := by
    simp only [w,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ pos.ne']
  exact ⟨w,fun hz => by simp [hz] at hw, by unfold w; rw [Matrix.mulVec_smul,au,smul_zero],
    fun i => mul_nonneg (inv_nonneg.mpr pos.le) (abs_nonneg _),hw⟩

theorem certificate {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (h : ∀ j, ∑ i, A i j = 0) :
    (∀ t : ℝ, 0 ≤ t → (∀ i j, 0 ≤ exp (t • A) i j) ∧ ∀ j, ∑ i, exp (t • A) i j = 1) ∧
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ A *ᵥ w = 0 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun t ht => ⟨shift _ (fun i j hij => mul_nonneg ht (off i j hij)),columns _ ?_⟩,
    stationary A off h⟩
  intro j
  simp [← Finset.mul_sum,h]

end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Nothing
