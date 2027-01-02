import Mathlib

namespace Arche.Lessons.Astra.ProbLine3.Weighings

open Matrix MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m : ℕ} {v : ℝ} {e : Fin n → Ω → ℝ}

structure Noise (μ : Measure Ω) (e : Fin n → Ω → ℝ) (v : ℝ) : Prop where
  pos : 0 < v
  mem : ∀ i, MemLp (e i) 2 μ
  mean : ∀ i, ∫ z, e i z ∂μ = 0
  moments : ∀ i j, ∫ z, e i z * e j z ∂μ = if i = j then v else 0

noncomputable section

def report (X : Matrix (Fin n) (Fin m) ℝ) (β : Fin m → ℝ) (a : Fin n → ℝ)
    (e : Fin n → Ω → ℝ) (z : Ω) :=
  ∑ i, a i * ((X *ᵥ β) i + e i z)

lemma stats (h : Noise μ e v) (X : Matrix (Fin n) (Fin m) ℝ) (β : Fin m → ℝ)
    (a : Fin n → ℝ) :
    (∫ z, report X β a e z ∂μ) = a ⬝ᵥ (X *ᵥ β) ∧
    Var[report X β a e; μ] = v * ∑ i, a i ^ 2 := by
  let L (z : Ω) := ∑ i, a i * e i z
  have hl : MemLp L 2 μ := memLp_finsetSum _ fun i _ => (h.mem i).const_mul (a i)
  have hm (g : Ω → ℝ) (hg : MemLp g 2 μ) :
      (∫ z, g z * L z ∂μ) = ∑ j, a j * ∫ z, g z * e j z ∂μ := by
    simp only [L, Finset.mul_sum, mul_left_comm (g _) (a _)]
    rw [integral_finsetSum (f := fun j z => a j * (g z * e j z)) _
      fun j _ => (hg.integrable_mul (h.mem j)).const_mul (a j)]
    simp only [integral_const_mul]
  have hm0 : (∫ z, L z ∂μ) = 0 := by
    simpa [h.mean] using hm (fun _ => 1) (memLp_const 1)
  have eq : report X β a e = fun z => a ⬝ᵥ (X *ᵥ β) + L z := by
    ext z; simp [report, L, mul_add, Finset.sum_add_distrib,dotProduct]
  rw [eq, variance_const_add hl.aestronglyMeasurable,variance_eq_integral
    hl.aestronglyMeasurable.aemeasurable,hm0,integral_add (integrable_const _)
    (hl.integrable (by norm_num)),hm0]
  refine ⟨by simp,?_⟩
  simp only [sub_zero,sq, hm _ hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (L _) (e j _), hm _ (h.mem j), h.moments]
  simp [mul_ite]
  ring

theorem bound (h : Noise μ e v) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (a : Fin n → ℝ)
    (pans : ∀ i, |X i j| ≤ 1)
    (unbiased : ∀ β, (∫ z, report X β a e z ∂μ) = β j) :
    a ⬝ᵥ X.col j = 1 ∧ ∀ β, v / n ≤ Var[report X β a e; μ] := by
  have eq := unbiased (Pi.single j 1)
  rw [(stats h _ _ _).1,mulVec_single_one,Pi.single_eq_same] at eq
  refine ⟨eq, fun β => ?_⟩
  have le : ∑ i, (X.col j i)^2 ≤ (n:ℝ) := by
    have hp (i) (_ : i ∈ Finset.univ) : (X.col j i)^2 ≤ (1:ℝ) := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (pans i) 2
    simpa using Finset.sum_le_sum hp
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (X.col j)
  unfold dotProduct at eq
  rw [eq,one_pow] at c
  have cs := c.trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [(stats h _ _ _).2,div_le_iff₀ (by positivity : (0:ℝ)<n),mul_assoc]
  exact le_mul_of_one_le_right h.pos.le cs

def H : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; 1,-1,-1,1]

def coeff (j i : Fin 4) := H i j / 4

theorem gram : Hᵀ * H = (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H,Matrix.mul_apply,Fin.sum_univ_succ]

theorem squares (j : Fin 4) : ∑ i, (coeff j i)^2 = 1/4 := by
  fin_cases j <;> norm_num [H,coeff,Fin.sum_univ_succ]

theorem hadamard (D : Matrix (Fin n) (Fin n) ℤ) (hn : 2 < n)
    (sign : ∀ i j, D i j = 1 ∨ D i j = -1)
    (orth : ∀ j k, j ≠ k → ∑ i, D i j * D i k = 0) : 4 ∣ n := by
  have hd : Dᵀ.IsHadamard := by
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · intro i j
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (sign j i)
    · ext i j
      by_cases h : i = j
      · subst j
        have sq (k) : D k i * D k i = 1 := by rcases sign k i with h|h <;> simp [h]
        simp [Matrix.mul_apply,sq]
      · simpa [Matrix.mul_apply,h] using orth i j h
    · exact IsRegular.of_ne_zero (by simp; omega)
  simpa using hd.four_dvd_card (by simpa using hn)

variable {ε : Fin 4 → Ω → ℝ}

theorem design (h : Noise μ ε v) (β : Fin 4 → ℝ) (j : Fin 4) :
    (∫ z, report H β (coeff j) ε z ∂μ) = β j ∧ Var[report H β (coeff j) ε; μ] = v/4 := by
  rw [(stats h _ _ _).1,(stats h _ _ _).2,squares]
  constructor
  · have eq : coeff j ⬝ᵥ (H *ᵥ β) = (Hᵀ *ᵥ (H *ᵥ β)) j / 4 := by
      simp only [coeff,mulVec,dotProduct,transpose_apply,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eq,mulVec_mulVec,gram,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    ring
  · ring

theorem certificate (μ : Measure Ω) [IsProbabilityMeasure μ] (v : ℝ) :
    (∀ ε : Fin 4 → Ω → ℝ, Noise μ ε v →
    (∀ β : Fin 4 → ℝ, ∀ j, (∫ z, β j + ε j z ∂μ) = β j ∧
      Var[fun z => β j + ε j z; μ] = v) ∧
    (∀ Y : Fin 4 → ℝ, ∀ b : Fin 4 → ℝ,
      (∑ i, (Y i - ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ Y) i)^2) ≤
        ∑ i, (Y i - ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ b) i)^2) ∧
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ Hᵀ * H = (4:ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (∀ j, ∑ i, (coeff j i)^2 = 1/4) ∧
    (∀ β j, (∫ z, report H β (coeff j) ε z ∂μ) = β j ∧
      Var[report H β (coeff j) ε; μ] = v/4) ∧
    (∀ t : ℝ, ∀ β : Fin 3 → ℝ,
      (∀ i, (H *ᵥ Fin.cons t β) i = t + ∑ j : Fin 3, H i j.succ * β j) ∧
      ∀ j : Fin 3, (∫ z, report H (Fin.cons t β) (coeff j.succ) ε z ∂μ) = β j ∧
        Var[report H (Fin.cons t β) (coeff j.succ) ε; μ] = v/4)) ∧
    (∀ (k m : ℕ) (e : Fin k → Ω → ℝ), Noise μ e v → 0 < k →
      ∀ (X : Matrix (Fin k) (Fin m) ℝ) (j : Fin m) (a : Fin k → ℝ),
        (∀ i, |X i j| ≤ 1) → (∀ β, (∫ z, report X β a e z ∂μ) = β j) →
        a ⬝ᵥ X.col j = 1 ∧ ∀ β, v / k ≤ Var[report X β a e; μ]) ∧
    (∀ (k : ℕ) (D : Matrix (Fin k) (Fin k) ℤ), 2 < k →
      (∀ i j, D i j = 1 ∨ D i j = -1) →
      (∀ j l, j ≠ l → ∑ i, D i j * D i l = 0) → 4 ∣ k) := by
  refine ⟨?_,fun _ _ _ hk => bound hk,fun _ => hadamard⟩
  intro ε h
  refine ⟨?_,?_,?_,gram,squares,design h,?_⟩
  · intro β j
    rw [integral_add (integrable_const _) ((h.mem j).integrable (by norm_num)),
      variance_const_add (h.mem j).aestronglyMeasurable,
      variance_eq_integral (h.mem j).aestronglyMeasurable.aemeasurable,h.mean j]
    simp [sq,h.moments]
  · intro Y b
    simp
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  · intro t β
    constructor
    · intro i
      have hi : H i 0 = 1 := by fin_cases i <;> simp [H]
      rw [mulVec,dotProduct, Fin.sum_univ_succ]
      simp [hi]
    · intro j
      simpa using design h (Fin.cons t β) j.succ

end
end Arche.Lessons.Astra.ProbLine3.Weighings
