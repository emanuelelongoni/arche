import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
open Matrix
noncomputable section

def B (K : Type*) [Ring K] : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]

lemma square {K : Type*} [Field K] {v : Fin 2 → K} {a : K}
    (hv : v ≠ 0) (he : B K *ᵥ v = a • v) : a^2 = 2 := by
  have sq : B K * B K = (2 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, mul_fin_two, Matrix.one_apply] <;> ring
  have h := congrArg (fun x => B K *ᵥ x) he
  change B K *ᵥ B K *ᵥ v = B K *ᵥ a • v at h
  rw [mulVec_mulVec, sq, smul_mulVec, one_mulVec, mulVec_smul, he, smul_smul] at h
  rw [sq a]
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
  refine ⟨?_, by rfl, fun _ _ => square, ?_, ?_, ?_⟩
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
