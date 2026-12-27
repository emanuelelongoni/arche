import Arche.Lessons.Quantum.Shared2

/-! Two coin tosses that exchange a bit. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.RootOfNot

/-- The matrix `V`. -/
def V : Op (Fin 2) :=
  (1 / 2 : ℂ) • !![1 + Complex.I, 1 - Complex.I; 1 - Complex.I, 1 + Complex.I]

/-- The real matrix whose square is `1`. -/
def H : Matrix (Fin 2) (Fin 2) ℝ := (1 / √2) • !![1, 1; 1, -1]

/-- The basis vector `e_i`. -/
abbrev e (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

/-- The probability of the outcome `i` if `A` is applied to `e_j` and the bit is measured. -/
def prob (A : Op (Fin 2)) (j i : Fin 2) : ℂ := mean (ketbra (A *ᵥ e j)) (ketbra (e i))

theorem prob_eq (A : Op (Fin 2)) (j i : Fin 2) : prob A j i = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [prob, prob_coord, mulVec_single_one, col_apply]

theorem norm_V (i j : Fin 2) : ‖V i j‖ ^ 2 = 1 / 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  fin_cases i <;> fin_cases j <;> simp [V, Complex.normSq_apply] <;> norm_num

/-- The entry of `V²` is the sum over the two ways. -/
theorem V_sq : V * V = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V, X, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp <;> norm_num

/-- After a look with the outcome `i` the state is `e_i`. -/
theorem after_look {v : Fin 2 → ℂ} {i : Fin 2} (h : v i ≠ 0) :
    after (ketbra v) (ketbra (e i)) = ketbra (e i) := by
  have p : ketbra (e i) *ᵥ v = v i • e i := by
    rw [ketbra_mulVec, ← Pi.single_star, star_one, single_dotProduct, one_mul]
  have c : ketbra (e i) * ketbra v * ketbra (e i) = (v i * star (v i)) • ketbra (e i) := by
    have := conj_ketbra (ketbra (e i)) v
    rw [ketbra_herm, p] at this
    rw [this]
    ext a b
    simp only [ketbra_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
    ring
  have m : mean (ketbra v) (ketbra (e i)) = v i * star (v i) := by
    rw [prob_coord, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [after, c, m, smul_smul, inv_mul_cancel₀ (mul_ne_zero h (star_ne_zero.2 h)), one_smul]

/-- ana.quantum.eg-root-of-not. -/
theorem root_of_not :
    -- the lengths and the inner product of the columns, and `V` is unitary
    (∀ j, star (V *ᵥ e j) ⬝ᵥ (V *ᵥ e j) = 1) ∧ star (V *ᵥ e 0) ⬝ᵥ (V *ᵥ e 1) = 0 ∧
    Vᴴ * V = 1 ∧
    -- one step is a coin toss
    (∀ j i, prob V j i = 1 / 2) ∧
    -- a look with the outcome `i`, then the second step with the outcome `k`; the sum over `i`
    (∀ j k, ∑ i, prob V j i *
      mean (V * after (ketbra (V *ᵥ e j)) (ketbra (e i)) * Vᴴ) (ketbra (e k)) = 1 / 2) ∧
    -- two steps without a look
    V * V = X ∧ prob (V * V) 0 1 = 1 ∧ prob (V * V) 1 0 = 1 ∧
    -- the ways from `0` to `0` and to `1`
    V 0 0 * V 0 0 = Complex.I / 2 ∧ V 0 1 * V 1 0 = -(Complex.I / 2) ∧
    V 1 0 * V 0 0 = 1 / 2 ∧ V 1 1 * V 1 0 = 1 / 2 ∧
    -- real numbers
    (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B * B = !![0, 1; 1, 0]) ∧
    H * H = 1 ∧ (H.map ((↑) : ℝ → ℂ))ᴴ * H.map ((↑) : ℝ → ℂ) = 1 ∧
    ∀ j i, prob (H.map ((↑) : ℝ → ℂ)) j i = 1 / 2 := by
  have coin (j i : Fin 2) : prob V j i = 1 / 2 := by rw [prob_eq, norm_V]; norm_num
  have col (i j : Fin 2) : (V *ᵥ e j) i = V i j := by rw [mulVec_single_one, col_apply]
  have len (j : Fin 2) : star (V *ᵥ e j) ⬝ᵥ (V *ᵥ e j) = 1 := by
    have t (i : Fin 2) : star (V i j) * V i j = 1 / 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_V]
      norm_num
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, col, t]
    norm_num
  have inner : star (V *ᵥ e 0) ⬝ᵥ (V *ᵥ e 1) = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, col]
    simp [V]
    ring_nf
    simp
  have inner' : star (V *ᵥ e 1) ⬝ᵥ (V *ᵥ e 0) = 0 := by
    have := congrArg star inner
    rwa [star_dotProduct, star_star, star_zero] at this
  have r2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have r3 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← one_div]; exact r2
  have hh : H * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] <;> simp <;>
      linarith [r3]
  have hs : (H.map ((↑) : ℝ → ℂ))ᴴ = H.map ((↑) : ℝ → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  refine ⟨len, inner, ?_, coin, ?_, V_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh, ?_, ?_⟩
  · ext a b
    have : (Vᴴ * V) a b = star (V *ᵥ e a) ⬝ᵥ (V *ᵥ e b) := by
      simp only [Matrix.mul_apply, dotProduct, Pi.star_apply, col, conjTranspose_apply]
    rw [this]
    fin_cases a <;> fin_cases b
    · exact len 0
    · exact inner
    · exact inner'
    · exact len 1
  · intro j k
    have nz (i : Fin 2) : (V *ᵥ e j) i ≠ 0 := by
      rw [col]
      intro z
      have := norm_V i j
      rw [z] at this
      norm_num at this
    have second (i : Fin 2) :
        mean (V * after (ketbra (V *ᵥ e j)) (ketbra (e i)) * Vᴴ) (ketbra (e k)) = 1 / 2 := by
      rw [after_look (nz i), conj_ketbra]
      exact coin i k
    simp only [second, coin, Fin.sum_univ_two]
    norm_num
  · rw [prob_eq, V_sq]; simp [X]
  · rw [prob_eq, V_sq]; simp [X]
  · simp [V]; ring_nf; simp
  · simp [V]; ring_nf; simp
  · simp [V]; ring_nf; simp; norm_num
  · simp [V]; ring_nf; simp; norm_num
  · rintro ⟨B, hB⟩
    have := congrArg det hB
    rw [det_mul, det_fin_two_of] at this
    nlinarith [mul_self_nonneg B.det]
  · rw [hs, show H.map ((↑) : ℝ → ℂ) * H.map ((↑) : ℝ → ℂ) = (H * H).map ((↑) : ℝ → ℂ) from
      (Matrix.map_mul (f := Complex.ofRealHom)).symm, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro j i
    rw [prob_eq]
    have : ‖(H.map ((↑) : ℝ → ℂ)) i j‖ ^ 2 = 1 / 2 := by
      rw [map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      fin_cases i <;> fin_cases j <;> simp [H]
    rw [this]; norm_num

end Arche.Lessons.Next.N13QuantumB.RootOfNot
