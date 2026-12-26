import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
open Matrix
noncomputable section

def B (K : Type*) [Ring K] : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]

lemma square {K : Type*} [Field K] {v : Fin 2 → K} {a : K}
    (hv : v ≠ 0) (he : B K *ᵥ v = a • v) : a^2 = 2 := by
  have sq : B K * B K = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, mul_fin_two, Matrix.one_apply]
  have h := congrArg (fun x => B K *ᵥ x) he
  change B K *ᵥ B K *ᵥ v = B K *ᵥ a • v at h
  rw [mulVec_mulVec, sq, smul_mulVec, one_mulVec, mulVec_smul, he, smul_smul] at h
  rw [pow_two]
  exact smul_left_injective K hv h.symm

lemma noRat (a : ℚ) (h : a^2 = 2) : False := by
  apply irrational_sqrt_two.ne_rat |a|
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  have : (a : ℝ)^2 = 2 := by exact_mod_cast h
  rw [this]

theorem only_rational :
    (∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℚ, M.IsSymm →
      ∀ (u v : Fin n → ℚ) (a : ℚ), M *ᵥ u = a • u →
      (∀ b : ℚ, M *ᵥ v = b • v → a ≠ b → u ⬝ᵥ v = 0) ∧
      (u ⬝ᵥ v = 0 → u ⬝ᵥ M *ᵥ v = 0)) ∧
    (B ℚ).IsSymm ∧
    (∀ (v : Fin 2 → ℝ) (a : ℝ), v ≠ 0 → B ℝ *ᵥ v = a • v → a^2 = 2) ∧
    (¬ ∃ (v : Fin 2 → ℚ) (a : ℚ), v ≠ 0 ∧ B ℚ *ᵥ v = a • v) ∧
    (¬ ∃ b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ),
      (∀ i j, i ≠ j → b i ⬝ᵥ b j = 0) ∧ ∀ i, ∃ a : ℚ, B ℚ *ᵥ b i = a • b i) ∧
    (∀ v : Fin 2 → ℚ, v ≠ 0 → ∀ a : ℝ, B ℝ *ᵥ (fun i => (v i : ℝ)) ≠
      a • (fun i => (v i : ℝ))) := by
  refine ⟨?_, by unfold IsSymm; ext i j; fin_cases i <;> fin_cases j <;> rfl, fun _ _ => square, ?_, ?_, ?_⟩
  · intro n M hM u v a hu
    have h : u ⬝ᵥ M *ᵥ v = a * (u ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, hu, smul_dotProduct, smul_eq_mul]
    constructor
    · intro b hv ne
      rw [hv,dotProduct_smul,smul_eq_mul] at h
      exact (mul_eq_zero.mp (show (a - b) * (u ⬝ᵥ v) = 0 by rw [sub_mul,h,sub_self])).resolve_left
        (sub_ne_zero.mpr ne)
    · intro h0; rw [h,h0,mul_zero]
  · rintro ⟨v,a,hv,h⟩
    exact noRat a (square hv h)
  · rintro ⟨b,_,h⟩
    obtain ⟨a,ha⟩ := h 0
    exact noRat a (square (b.ne_zero 0) ha)
  · intro v hv a ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    have hi' : (v i : ℝ) ≠ 0 := by exact_mod_cast hi
    have hn : (fun j => (v j : ℝ)) ≠ 0 := fun e => hi' (congrFun e i)
    have e : a = ↑((B ℚ *ᵥ v) i / v i) := by
      rw [Rat.cast_div,eq_div_iff hi']
      have t := congrFun ha i
      simp [B,mulVec,dotProduct,Fin.sum_univ_two] at t ⊢
      fin_cases i <;> simp_all
    rw [e] at ha
    exact noRat _ (by exact_mod_cast square hn ha)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def A : Mat := !![1, 3, 0; 3, 1, 2; 0, 2, 5]
def R (c s : ℝ) : Mat := !![c, -s, 0; s, c, 0; 0, 0, 1]
def turned (c s : ℝ) := (R c s)ᵀ * A * R c s
def diagSq (M : Mat) := ∑ i, M i i ^ 2
def allSq (M : Mat) := ∑ i, ∑ j, M i j ^ 2
def offSq (M : Mat) := ∑ i, ∑ j ∈ Finset.univ.erase i, M i j ^ 2

lemma entries (c s : ℝ) (h : c^2+s^2=1) :
    turned c s = !![1+6*c*s, 3*(c^2-s^2), 2*s;
      3*(c^2-s^2), 1-6*c*s, 2*c; 2*s, 2*c, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [turned,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> simp [R,A] <;>
    first | ring1 | linear_combination h

theorem one_turn :
    diagSq A = 27 ∧ allSq A = 53 ∧
    (∃ c s : ℝ, c^2+s^2=1 ∧ turned c s 0 1 = 0) ∧
    ∀ c s : ℝ, c^2+s^2=1 →
      (R c s)ᵀ * R c s = 1 ∧
      (turned c s 0 2)^2 + (turned c s 1 2)^2 = 4 ∧
      allSq (turned c s) = 53 ∧
      (turned c s 0 1 = 0 → diagSq (turned c s) = 45 ∧ offSq (turned c s) = 8) := by
  refine ⟨by norm_num [diagSq,A,Fin.sum_univ_three],by norm_num [allSq,A,Fin.sum_univ_three],
    ?_,?_⟩
  · have h : (Real.sqrt 2 / 2)^2 + (Real.sqrt 2 / 2)^2 = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    refine ⟨_,_,h,?_⟩
    rw [entries _ _ h]
    simp
  intro c s h
  have ha : allSq (turned c s) = 53 := by
    rw [entries _ _ h]
    simp [allSq,Fin.sum_univ_three]
    linear_combination (18*(c^2+s^2+1)+8)*h
  refine ⟨?_,?_,ha,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> simp [R] <;>
      first | ring1 | linear_combination h
  · rw [entries _ _ h]
    simp
    linear_combination 4*h
  · intro hz
    have hd : diagSq (turned c s) = 45 := by
      rw [entries _ _ h] at hz ⊢
      simp [diagSq,Fin.sum_univ_three] at hz ⊢
      linear_combination 18*(c^2+s^2+1)*h - 18*(c^2-s^2)*hz
    refine ⟨hd,?_⟩
    have e (M : Mat) : offSq M + diagSq M = allSq M := by
      unfold offSq diagSq allSq
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_erase_add _ _ (Finset.mem_univ i)
    linarith [e (turned c s)]

end
end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
