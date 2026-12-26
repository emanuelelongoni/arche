import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Powers
open Filter Topology Matrix Polynomial

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ
def Dies (G : Mat) := ∀ x : Vec, Tendsto (fun k : ℕ => G^k *ᵥ x) atTop (𝓝 0)

lemma triangular {a : ℝ} (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    Dies !![a,b;0,a] := by
  intro x
  let G : Mat := !![a,b;0,a]
  have h (k : ℕ) : G^k *ᵥ x =
      ![a^k * x 0 + (k : ℝ) * a^k * (b/a*x 1), a^k*x 1] := by
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ',← mulVec_mulVec,ih]
      ext i
      fin_cases i <;> simp [G,mulVec,dotProduct,Fin.sum_univ_two,pow_succ] <;> field_simp
      ring
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
  have q := tendsto_self_mul_const_pow_of_lt_one ha.le ha'
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun k : ℕ => (G^k *ᵥ x) i) atTop (𝓝 0)
  simp_rw [h]
  fin_cases i
  · simpa using (p.mul_const (x 0)).add (q.mul_const (b/a*x 1))
  · simpa using (p.mul_const (x 1))

lemma paired {G : Mat} (hg : G^2 = (0.6 : ℝ) • (1 : Mat)) : Dies G := by
  intro x
  have even (y : Vec) : Tendsto (fun k : ℕ => G^(2*k) *ᵥ y) atTop (𝓝 0) := by
    have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.6)
      (by norm_num : (0.6 : ℝ) < 1)
    simpa only [pow_mul,hg,_root_.smul_pow,one_pow,smul_mulVec,one_mulVec,zero_smul] using
      (show Tendsto (fun k : ℕ => (0.6 : ℝ)^k • y) atTop (𝓝 ((0 : ℝ) • y)) from
        p.smul tendsto_const_nhds)
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((even x).eventually hU |>.and ((even (G *ᵥ x)).eventually hU))
  refine eventually_atTop.2 ⟨2*N,fun k hk => ?_⟩
  obtain ⟨he,ho⟩ := hN (k/2) (by omega)
  change G^k *ᵥ x ∈ U
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with e | e
  · rw [e]
    exact he
  · rw [e,pow_succ,← mulVec_mulVec]
    exact ho

lemma survives {G : Mat} {x : Vec} {r : ℝ} (hx : x 0 = 1) (h : G *ᵥ x = r • x)
    (hr : 1 ≤ |r|) : ¬ Tendsto (fun k : ℕ => G^k *ᵥ x) atTop (𝓝 0) := by
  have he (k : ℕ) : G^k *ᵥ x = r^k • x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ]
  intro ht
  have h0 := tendsto_pi_nhds.mp ht 0
  simp only [he,Pi.smul_apply,smul_eq_mul,hx,mul_one,Pi.zero_apply] at h0
  exact hr.not_gt (by simpa using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp h0)

theorem which_die_out :
    let A : Mat := !![0.9,100;0,0.9]
    let B : Mat := !![0,2;0.3,0]
    let D : Mat := !![0.5,0.6;0.6,0.5]
    let E : Mat := !![-1,0;0,0.5]
    A.charpoly = (X-C 0.9)^2 ∧ B.charpoly = (X-C (Real.sqrt 0.6))*(X+C (Real.sqrt 0.6)) ∧
    D.charpoly = (X-C 1.1)*(X+C 0.1) ∧ E.charpoly = (X+C 1)*(X-C 0.5) ∧
    Dies A ∧ Dies B ∧ ¬ Dies D ∧ ¬ Dies E ∧
    D *ᵥ ![1,1] = (1.1 : ℝ) • ![1,1] ∧ E *ᵥ ![1,0] = (-1 : ℝ) • ![1,0] ∧
    ¬ Tendsto (fun k : ℕ => D^k *ᵥ ![1,1]) atTop (𝓝 0) ∧
    ¬ Tendsto (fun k : ℕ => E^k *ᵥ ![1,0]) atTop (𝓝 0) := by
  intro A B D E
  have hd : D *ᵥ ![1,1] = (1.1 : ℝ) • ![1,1] := by
    ext i
    fin_cases i <;> norm_num [D,mulVec,dotProduct,Fin.sum_univ_two]
  have he : E *ᵥ ![1,0] = (-1 : ℝ) • ![1,0] := by
    ext i
    fin_cases i <;> norm_num [E,mulVec,dotProduct,Fin.sum_univ_two]
  have nd := survives (by rfl) hd (by norm_num)
  have ne := survives (by rfl) he (by norm_num)
  refine ⟨?_,?_,?_,?_,triangular (by norm_num) (by norm_num) _,paired ?_,
    fun h => nd (h _),fun h => ne (h _),hd,he,nd,ne⟩
  · apply Polynomial.funext
    intro w
    norm_num [charpoly_fin_two,A,Matrix.trace,Fin.sum_univ_two,det_fin_two]
    ring
  · apply Polynomial.funext
    intro w
    simp [charpoly_fin_two,B,Matrix.trace,Fin.sum_univ_two,det_fin_two]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.6)]
  · apply Polynomial.funext
    intro w
    norm_num [charpoly_fin_two,D,Matrix.trace,Fin.sum_univ_two,det_fin_two]
    ring
  · apply Polynomial.funext
    intro w
    norm_num [charpoly_fin_two,E,Matrix.trace,Fin.sum_univ_two,det_fin_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B,pow_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem first_worse (x : ℕ → Vec) (h₀ : x 0 = ![0,8])
    (h : ∀ k, x (k+1) = (!![1/2,12;0,1/2] : Mat) *ᵥ x k) :
    x 1 = ![96,4] ∧ x 2 = ![96,2] ∧ x 3 = ![72,1] ∧ x 4 = ![48,1/2] ∧
    (!![1/2,12;0,1/2] : Mat).charpoly = (X-C (1/2))^2 ∧
    Tendsto x atTop (𝓝 0) := by
  let G : Mat := !![1/2,12;0,1/2]
  have he (k : ℕ) : x k = G^k *ᵥ x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [h,ih,pow_succ',← mulVec_mulVec]
  have h₁ := h 0
  rw [h₀] at h₁
  have h₂ := h 1
  rw [h₁] at h₂
  have h₃ := h 2
  rw [h₂] at h₃
  have h₄ := h 3
  rw [h₃] at h₄
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h₁]
    ext i
    fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · rw [h₂]
    ext i
    fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · rw [h₃]
    ext i
    fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · rw [h₄]
    ext i
    fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]
  · apply Polynomial.funext
    intro w
    norm_num [charpoly_fin_two,Matrix.trace,Fin.sum_univ_two,det_fin_two]
    ring
  · have hg : Dies G := triangular (by norm_num) (by norm_num) _
    exact (hg (x 0)).congr (fun k => (he k).symm)

end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Powers
