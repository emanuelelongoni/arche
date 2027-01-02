import Arche.Lessons.Tauberian.Gaps

open Filter Finset Topology
open Arche.Lessons.Tauberian.Gaps

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Averages

open scoped Classical in
def a (n : ℕ) : ℝ :=
  if n ∈ Set.range (fun j : ℕ => 2^j : ℕ → ℕ) then (-1)^Nat.log 2 n else 0

def s (b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), b i
def avg (b : ℕ → ℝ) (N : ℕ) := (N:ℝ)⁻¹ * ∑ n ∈ range N, s b n

lemma atPower (j : ℕ) : a (2^j) = (-1)^j := by
  have h : 2^j ∈ Set.range (fun j : ℕ => 2^j : ℕ → ℕ) := ⟨j,rfl⟩
  simp [a,h,Nat.log_pow one_lt_two]

lemma outside (n : ℕ) (h : n ∉ Set.range (fun j : ℕ => 2^j : ℕ → ℕ)) : a n = 0 := by
  simp [a,h]

private lemma monoPow : StrictMono (fun j : ℕ => 2^j : ℕ → ℕ) :=
  pow_right_strictMono₀ one_lt_two

private lemma off (n : ℕ) (h : n ∉ Set.range (fun j : ℕ => 2^j : ℕ → ℕ)) :
    (a n : ℂ) = 0 := by rw [outside n h]; simp

private lemma flat (j n : ℕ) (hl : 2^j ≤ n) (hr : n < 2^(j+1)) :
    s a n = s a (2^j) := by
  apply Complex.ofReal_injective
  simpa [s,partialSum] using plateau (fun i => (a i : ℂ)) _ monoPow off (j := j) (n := n) hl hr

private lemma stages (j : ℕ) : s a (2^j) = (1 + (-1)^j)/2 := by
  induction j with
  | zero =>
    have z : a 0 = 0 := outside 0 (by rintro ⟨k,h⟩; exact (pow_ne_zero k two_ne_zero) h)
    norm_num [s,sum_range_succ,z,show a 1 = 1 by simpa using atPower 0]
  | succ j ih =>
    have h : 2^j < (2:ℕ)^(j+1) := monoPow (Nat.lt_succ_self j)
    have prev := flat j (2^(j+1)-1) (by omega) (by omega)
    unfold s at prev
    rw [Nat.sub_add_cancel (by omega)] at prev
    rw [s,sum_range_succ,prev,atPower,← s,ih,pow_succ]
    ring

private lemma noLimit (x : ℝ) : ¬ Tendsto (avg a) atTop (𝓝 x) := by
  intro h
  have hc : Tendsto (fun n : ℕ => (n:ℂ)⁻¹ *
      ∑ k ∈ range n, partialSum (fun i => (a i : ℂ)) k) atTop (𝓝 (x:ℂ)) := by
    simpa [Function.comp_def,avg,s,partialSum] using
      (Complex.continuous_ofReal.tendsto x).comp h
  have g := gaps _ _ _ monoPow off 2 one_lt_two (by
    intro j
    simp [pow_succ,mul_comm]) hc
  have t : Tendsto (s a) atTop (𝓝 x) := by
    unfold s
    simpa [Function.comp_def,partialSum,s] using
      (Complex.continuous_re.tendsto (x:ℂ)).comp g
  have even : StrictMono (fun n : ℕ => 2*n) := by intro i j h; dsimp; omega
  have odd : StrictMono (fun n : ℕ => 2*n+1) := by intro i j h; dsimp; omega
  have te : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 x) := by
    refine ((t.comp monoPow.tendsto_atTop).comp even.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply, stages]
    norm_num [pow_mul]
  have to' : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 x) := by
    refine ((t.comp monoPow.tendsto_atTop).comp odd.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply,stages]
    norm_num [pow_succ,pow_mul]
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds te).trans
    (tendsto_nhds_unique to' tendsto_const_nhds))

private lemma ordinary : Tendsto (avg (fun i => (-1)^i)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, (-1:ℝ)^i) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro n
    rw [norm_mul,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_of_le_one_right (by positivity) (norm_sum_neg_one_pow_le n)
  have hs (n : ℕ) : s (fun i => (-1)^i) n = (1 + (-1)^n)/2 := by
    rw [s,geom_sum_eq (by norm_num : (-1:ℝ) ≠ 1),pow_succ]
    ring
  have ht := (h.const_add 1).div_const 2
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [avg,hs,← Finset.sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem certificate :
    (∀ j : ℕ, a (4^j) = 1 ∧ a (2*4^j) = -1) ∧
    (∀ n, n ∉ Set.range (fun j : ℕ => 2^j : ℕ → ℕ) → a n = 0) ∧
    (∀ j n : ℕ, 2^j ≤ n → n < 2^(j+1) → s a n = (1+(-1)^j)/2) ∧
    (¬ ∃ x : ℝ, Tendsto (avg a) atTop (𝓝 x)) ∧
    Tendsto (avg (fun i => (-1)^i)) atTop (𝓝 (1/2)) := by
  refine ⟨?_,outside,fun j n hl hr => (flat j n hl hr).trans (stages j),
    not_exists.mpr noLimit,ordinary⟩
  intro j
  rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 (2^(2*j)), ← pow_succ,
    atPower, atPower, pow_succ, pow_mul]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Averages
