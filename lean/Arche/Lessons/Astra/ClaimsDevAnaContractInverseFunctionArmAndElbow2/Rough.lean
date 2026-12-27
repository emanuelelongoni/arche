import Mathlib

open Filter Topology Function
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Rough

def step (c x : ℝ) := x + c * (2-x^2)
def attracts (c : ℝ) := ∀ᶠ x in 𝓝 (√2), Tendsto (fun n : ℕ => (step c)^[n] x) atTop (𝓝 (√2))
def factor (c x : ℝ) := |1 - c*(x + √2)|

lemma error (c x : ℝ) :
    dist (step c x) (√2) = factor c x * dist x (√2) := by
  rw [Real.dist_eq,Real.dist_eq,factor,← abs_mul,step]
  congr 1
  linear_combination -c * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

lemma good (c : ℝ) (h : factor c (√2) < 1) : attracts c := by
  have cont : Continuous (factor c) := by unfold factor; fun_prop
  obtain ⟨q,hq,h1⟩ := exists_between h
  have q0 : 0 ≤ q := (abs_nonneg _).trans hq.le
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (cont.continuousAt.preimage_mem_nhds (gt_mem_nhds hq))
  unfold attracts
  filter_upwards [Metric.ball_mem_nhds (√2) hr] with x hx
  have est (n : ℕ) : dist ((step c)^[n] x) (√2) ≤ q^n * dist x (√2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mem : (step c)^[n] x ∈ Metric.ball (√2) r :=
        ih.trans_lt ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ q0 h1.le)).trans_lt hx)
      rw [iterate_succ_apply',error,pow_succ',mul_assoc]
      exact mul_le_mul (le_of_lt (sub mem)) ih dist_nonneg q0
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) est (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 h1).mul_const (dist x (√2)))

lemma bad (c : ℚ) (h : 1 < factor c (√2)) : ¬ attracts c := by
  intro all
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp all
  obtain ⟨x,lo,hi⟩ := exists_rat_btwn (show √2 < √2 + r by linarith)
  let u (n : ℕ) := (step (c:ℝ))^[n] x
  have t : Tendsto u atTop (𝓝 (√2)) := sub (show (x:ℝ) ∈ Metric.ball (√2) r by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have rat (n) : ∃ q : ℚ, (q:ℝ) = u n := by
    induction n with
    | zero => exact ⟨x,rfl⟩
    | succ n ih =>
      obtain ⟨q,eq⟩ := ih
      refine ⟨q + c*(2-q^2),?_⟩
      push_cast
      rw [eq]
      exact (iterate_succ_apply' (step c) n (x:ℝ)).symm
  have cont : Continuous (factor c) := by unfold factor; fun_prop
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((cont.continuousAt.tendsto.comp t).eventually (lt_mem_nhds h))
  have lower (n) (hn : N ≤ n) : dist (u N) (√2) ≤ dist (u n) (√2) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [show u (n+1) = step c (u n) by exact iterate_succ_apply' _ _ _,error]
      exact ih.trans (le_mul_of_one_le_left dist_nonneg (le_of_lt (hN n hn)))
  have z := ge_of_tendsto (tendsto_iff_dist_tendsto_zero.mp t) (eventually_atTop.2 ⟨N,lower⟩)
  obtain ⟨q,eq⟩ := rat N
  exact irrational_sqrt_two ⟨q,eq.trans (dist_eq_zero.mp (le_antisymm z dist_nonneg))⟩

theorem certificate :
    (∀ c, HasDerivAt (step c) (1 - 2*√2*c) (√2)) ∧
    attracts (1/3) ∧ attracts (1/2) ∧ ¬ attracts 1 ∧ ¬ attracts (-1/3) := by
  have lo : (1:ℝ) < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hi : √2 < (3:ℝ)/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨fun c => ?_,good _ ?_,good _ ?_,?_,?_⟩
  · convert (hasDerivAt_id' (√2)).add ((((hasDerivAt_id' (√2)).pow 2).const_sub 2).const_mul c) using 1
    · funext y; simp [step]
    · simp; ring
  · rw [factor,abs_lt]; constructor <;> linarith
  · rw [factor,abs_lt]; constructor <;> linarith
  · simpa using bad 1 (by rw [factor,lt_abs]; push_cast; right; linarith)
  · simpa using bad (-1/3) (by rw [factor,lt_abs]; push_cast; left; linarith)

end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Rough
