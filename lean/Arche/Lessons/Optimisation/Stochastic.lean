import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.Stochastic
noncomputable section
open Finset Arche.Lessons.Optimisation.Bounds
open scoped RealInnerProductSpace
variable {E Ω : Type} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def mean (K : ℕ) (x : ℕ → Ω → E) (w : Ω) :=
  (K : ℝ)⁻¹ • ∑ k ∈ range K, x k w

-- Dual definition of conditional expectation, tested against all history functions.
def unbiased (p : Ω → ℝ) (x g : ℕ → Ω → E) (G : E → E) (k : ℕ) :=
  ∀ H : (Fin (k+1) → E) → E,
    ∑ w, p w * ⟪g k w,H (fun i => x i.val w)⟫ =
    ∑ w, p w * ⟪G (x k w),H (fun i => x i.val w)⟫

omit [FiniteDimensional ℝ E] in
lemma expand (x a g : E) (s : ℝ) :
    ‖x-s • g-a‖^2 = ‖x-a‖^2 - 2*s*⟪g,x-a⟫ + s^2*‖g‖^2 := by
  rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

set_option maxHeartbeats 600000 in
/-- ana.optimisation.stochastic.proof, finite-space SGD indexed from zero. -/
theorem stochastic {f : E → ℝ} {G : E → E} (hf : COne f G) (hc : Conv f)
    (a : E) (_min : ∀ y, f a ≤ f y) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (total : ∑ w, p w = 1) (x g : ℕ → Ω → E)
    {K : ℕ} (hK : 0 < K) {D M : ℝ} (hd : 0 < D) (hm : 0 < M)
    (init : ∀ w, ‖x 0 w-a‖ ≤ D)
    (step : ∀ k < K, ∀ w, x (k+1) w = x k w - (D/(M*Real.sqrt K)) • g k w)
    (cond : ∀ k < K, unbiased p x g G k)
    (moment : ∀ k < K, ∑ w, p w * ‖g k w‖^2 ≤ M^2) :
    (∑ w, p w * f (mean K x w)) - f a ≤ D*M/Real.sqrt K := by
  let s := D/(M*Real.sqrt K)
  have hs : 0 < s := by unfold s; positivity
  let dist2 := fun k => ∑ w, p w * ‖x k w-a‖^2
  let err := fun k => ∑ w, p w * (f (x k w)-f a)
  have single (k : ℕ) (hk : k < K) :
      2*s*err k ≤ dist2 k - dist2 (k+1) + s^2*M^2 := by
    have eq : dist2 (k+1) = dist2 k - 2*s*(∑ w, p w * ⟪g k w,x k w-a⟫) +
        s^2*(∑ w, p w * ‖g k w‖^2) := by
      unfold dist2
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro w _
      rw [step k hk,expand]
      unfold s; ring
    have cancel := cond k hk (fun y => y ⟨k,by omega⟩ - a)
    dsimp at cancel
    rw [cancel] at eq
    have bound : err k ≤ ∑ w, p w * ⟪G (x k w),x k w-a⟫ := by
      apply sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (hp w)
      have t := support hf hc (x k w) a
      rw [← neg_sub,inner_neg_right] at t
      linarith
    linarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*s by positivity),
      mul_le_mul_of_nonneg_left (moment k hk) (sq_nonneg s)]
  have sum := sum_le_sum (s := range K) (fun k hk => single k (mem_range.mp hk))
  rw [← mul_sum,sum_add_distrib,sum_range_sub',sum_const,card_range,nsmul_eq_mul] at sum
  have start : dist2 0 ≤ D^2 := by
    calc
      _ ≤ ∑ w, p w * D^2 := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (init w) _) (hp w)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have finish : 0 ≤ dist2 K := sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)
  have budget : (∑ k ∈ range K, err k) ≤ D*M*Real.sqrt K := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
    apply sum.trans
    have exactCost : D^2 + K*(s^2*M^2) = 2*s*(D*M*Real.sqrt K) := by
      unfold s
      field_simp
      nlinarith [congrArg (fun t => D^2*t) sq]
    linarith
  have kn : (K : ℝ) ≠ 0 := by positivity
  have jensen (w : Ω) : K*(f (mean K x w)-f a) ≤ ∑ k ∈ range K, (f (x k w)-f a) := by
    let y := mean K x w
    have t := sum_le_sum (s := range K) (fun k _ => support hf hc y (x k w))
    rw [sum_add_distrib,← inner_sum,sum_sub_distrib,sum_const,sum_const,card_range,
      nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ] at t
    have id : (K : ℝ) • y = ∑ k ∈ range K, x k w := by
      unfold y mean
      rw [smul_smul,mul_inv_cancel₀ kn,one_smul]
    rw [id,sub_self,inner_zero_right] at t
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold y at t; linarith
  have avg := sum_le_sum (s := univ) (fun w _ => mul_le_mul_of_nonneg_left (jensen w) (hp w))
  simp only [mul_sum] at avg
  rw [sum_comm] at budget
  have endEq : D*M*Real.sqrt K = K*(D*M/Real.sqrt K) := by
    field_simp
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ) by positivity)
  rw [← endEq]
  apply le_trans _ (avg.trans budget)
  rw [mul_sub,mul_sum]
  have eq : (∑ w, p w * (K * (f (mean K x w)-f a))) =
      ∑ w, (K*(p w*f (mean K x w)) - p w*(K*f a)) :=
    sum_congr rfl fun _ _ => by ring
  rw [eq,sum_sub_distrib,← sum_mul,total,one_mul]
