import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places

open ProbabilityTheory MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {σ : ℝ} {ε : Fin n → Ω → ℝ}

structure Errors (μ : Measure Ω) (σ : ℝ) (ε : Fin n → Ω → ℝ) : Prop where
  lp : ∀ i, MemLp (ε i) 2 μ
  cov : ∀ i j, cov[ε i, ε j; μ] = if i = j then σ^2 else 0

def obs (x : Fin n → ℝ) (c d : ℝ) (ε : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :=
  c + d*x i + ε i ω

def weighted (a : Fin n → ℝ) (Y : Fin n → Ω → ℝ) (ω : Ω) := ∑ i, a i * Y i ω

lemma var_weighted (h : Errors μ σ ε) (x : Fin n → ℝ) (c d : ℝ) (a : Fin n → ℝ) :
    Var[weighted a (obs x c d ε); μ] = (∑ i, a i ^ 2) * σ^2 := by
  have lp (i) : MemLp (obs x c d ε i) 2 μ := (memLp_const _).add (h.lp i)
  have hc (i j) : cov[obs x c d ε i, obs x c d ε j; μ] =
      if i = j then σ^2 else 0 := by
    unfold obs
    rw [covariance_const_add_left ((h.lp i).integrable (by norm_num)),
      covariance_const_add_right ((h.lp j).integrable (by norm_num)), h.cov]
  unfold weighted
  rw [variance_fun_sum_mul lp, Finset.sum_mul]
  simp [dotProduct, Matrix.mulVec, hc, ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def loss (x y : Fin n → ℝ) (c d : ℝ) := ∑ i, (y i - c - d*x i)^2

def Fits (x a b : Fin n → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, ∀ c d : ℝ,
    loss x y (∑ i, a i * y i) (∑ i, b i * y i) ≤ loss x y c d

lemma normal (x a b : Fin n → ℝ) (eq : ∀ y : Fin n → ℝ,
    let r := fun i => y i - (∑ j, a j * y j) - (∑ j, b j * y j)*x i
    (∑ i, r i) = 0 ∧ (∑ i, r i * x i) = 0) : Fits x a b := by
  intro y c d
  let A := ∑ i, a i * y i
  let B := ∑ i, b i * y i
  let r := fun i => y i - A - B*x i
  obtain ⟨h₁,h₂⟩ : (∑ i, r i) = 0 ∧ (∑ i, r i * x i) = 0 := eq y
  have e : loss x y c d = loss x y A B + 2*(A-c)*(∑ i, r i) +
      2*(B-d)*(∑ i, r i*x i) + ∑ i, (A-c+(B-d)*x i)^2 := by
    simp only [loss, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [r]
    ring
  rw [e,h₁,h₂,mul_zero,mul_zero,add_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def SlopeRow (x : Fin n → ℝ) (k : ℝ) : Prop :=
  ∃ a b, Fits x a b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} {ε : Fin n → Ω → ℝ}, Errors μ σ ε →
      ∀ c d, Var[weighted b (obs x c d ε); μ] = k*σ^2

lemma row {x a b : Fin n → ℝ} {k : ℝ} (hf : Fits x a b)
    (hk : (∑ i, b i ^ 2) = k) : SlopeRow x k := by
  refine ⟨a,b,hf,?_⟩
  intro Ω _ μ _ σ ε h c d
  rw [var_weighted h, hk]

set_option maxHeartbeats 800000 in
theorem variance_of_a_slope :
    SlopeRow ![-1,0,1] (1/2) ∧ SlopeRow ![0,1,2] (1/2) ∧
    SlopeRow ![-1,-1,1,1] (1/4) ∧ SlopeRow ![0,0,0,4] (1/12) := by
  refine ⟨row (a := ![1/3,1/3,1/3]) (b := ![-1/2,0,1/2]) (normal _ _ _ ?_) ?_,
    row (a := ![5/6,1/3,-1/6]) (b := ![-1/2,0,1/2]) (normal _ _ _ ?_) ?_,
    row (a := ![1/4,1/4,1/4,1/4]) (b := ![-1/4,-1/4,1/4,1/4]) (normal _ _ _ ?_) ?_,
    row (a := ![1/3,1/3,1/3,0]) (b := ![-1/12,-1/12,-1/12,1/4]) (normal _ _ _ ?_) ?_⟩
  all_goals norm_num [Fin.sum_univ_succ]
  all_goals intro y; constructor <;> ring

def height (a b : Fin n → ℝ) (Y : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) :=
  weighted a Y ω + t * weighted b Y ω

lemma var_height (h : Errors μ σ ε) (x : Fin n → ℝ) (c d : ℝ) (a b : Fin n → ℝ) (t : ℝ) :
    Var[height a b (obs x c d ε) t; μ] = (∑ i, (a i + t*b i)^2) * σ^2 := by
  have e : height a b (obs x c d ε) t = weighted (fun i => a i + t*b i) (obs x c d ε) := by
    funext ω
    simp [height, weighted, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [e, var_weighted h]

set_option maxHeartbeats 800000 in
theorem variance_above_a_place {ε : Fin 5 → Ω → ℝ} (h : Errors μ σ ε) (c d : ℝ) :
    let x : Fin 5 → ℝ := ![-2,-1,0,1,2]
    ∃ a b, Fits x a b ∧
      let v := fun t => Var[height a b (obs x c d ε) t; μ]
      (∀ t, v t = (1/5 + t^2/10)*σ^2) ∧ v 0 = 1/5*σ^2 ∧ v 1 = 3/10*σ^2 ∧
        v 2 = 3/5*σ^2 ∧ v 4 = 9/5*σ^2 := by
  intro x
  let a : Fin 5 → ℝ := ![1/5,1/5,1/5,1/5,1/5]
  let b : Fin 5 → ℝ := ![-1/5,-1/10,0,1/10,1/5]
  refine ⟨a,b,normal _ _ _ ?_,?_⟩
  · intro y
    norm_num [x,a,b,Fin.sum_univ_succ]
    constructor <;> ring
  · intro v
    have e (t : ℝ) : v t = (1/5 + t^2/10)*σ^2 := by
      unfold v
      rw [var_height h]
      congr 1
      norm_num [a,b,Fin.sum_univ_succ]
      ring
    exact ⟨e, by rw [e]; ring, by rw [e]; ring, by rw [e]; ring, by rw [e]; ring⟩

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places
