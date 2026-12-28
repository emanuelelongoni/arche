import Mathlib

noncomputable section

open Finset
namespace Arche.Lessons.Astra.ClaimsStatistics1.Tickets

def draws (k N : ℕ) := (Ioc 0 N).powersetCard k

def M (s : Finset ℕ) := s.sup id

def mean (k N : ℕ) (g : Finset ℕ → ℝ) :=
  (∑ s ∈ draws k N, g s) / (draws k N).card

lemma count (k N : ℕ) : (draws k N).card = N.choose k := by
  simp [draws]

lemma grows (k N : ℕ) : draws k N ⊆ draws k (N+1) := by
  intro s hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  apply mem_powersetCard.mpr
  exact ⟨sub.trans (Ioc_subset_Ioc le_rfl (Nat.le_succ N)),card⟩

def layer (k N : ℕ) := draws k (N+1) \ draws k N

lemma layer_count (k N : ℕ) : (layer (k+1) N).card = N.choose k := by
  rw [layer,card_sdiff_of_subset (grows _ _),count,count,Nat.choose_succ_succ]
  exact Nat.add_sub_cancel _ _

lemma maximum {k N : ℕ} {s : Finset ℕ} (hs : s ∈ layer k N) : M s = N+1 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  have hn : N+1 ∈ s := by
    by_contra hb
    apply h'
    refine mem_powersetCard.mpr ⟨?_,card⟩
    intro i hi
    have := mem_Ioc.mp (sub hi)
    have : i ≠ N+1 := by rintro rfl; contradiction
    exact mem_Ioc.mpr (by omega)
  exact le_antisymm (Finset.sup_le fun i hi => (mem_Ioc.mp (sub hi)).2) (Finset.le_sup (f := id) hn)

lemma step (k N : ℕ) (g : Finset ℕ → ℝ) :
    (∑ s ∈ draws k (N+1), g s) = (∑ s ∈ layer k N, g s) + ∑ s ∈ draws k N, g s :=
  (sum_sdiff (grows k N)).symm

lemma layer_sum (k N : ℕ) (g : ℕ → ℝ) :
    (∑ s ∈ layer (k+1) N, g (M s)) = (N.choose k : ℝ) * g (N+1) := by
  rw [sum_congr rfl (fun s hs => congrArg g (maximum hs)), sum_const, layer_count,nsmul_eq_mul]

lemma choose_inc (n k : ℕ) :
    ((n:ℝ)+1) * (n.choose k) = ((n+1).choose (k+1) : ℝ) * (k+1:ℝ) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n k

lemma first (k N : ℕ) :
    (∑ s ∈ draws (k+1) N, (M s:ℝ)) = ((N+1).choose (k+2) : ℝ) * (k+1:ℝ) := by
  induction N with
  | zero =>
    have e : draws (k+1) 0 = ∅ := card_eq_zero.mp (by rw [count,Nat.choose_eq_zero_of_lt (by omega)])
    simp [e,Nat.choose_eq_zero_of_lt (show 1 < k+2 by omega)]
  | succ N ih =>
    rw [step,ih,layer_sum k N Nat.cast, Nat.choose_succ_succ (N+1) (k+1)]
    push_cast
    linear_combination choose_inc N k

theorem gaps (k N : ℕ) (hk : 1 ≤ k) (hN : k ≤ N) :
    mean k N (fun s => M s) = k * (N+1:ℝ) / (k+1:ℝ) := by
  obtain _|k := k
  · omega
  have h : (0:ℝ) < N.choose (k+1) := by exact_mod_cast Nat.choose_pos hN
  rw [mean,first,count]
  push_cast
  field_simp
  have he := choose_inc N (k+1)
  push_cast at he
  linear_combination -he

def G (m : ℕ) : ℝ := 5/4*m-1

def Unbiased (g : Finset ℕ → ℝ) := ∀ N : ℕ, 4 ≤ N → mean 4 N g = N

def mse (N : ℕ) (g : Finset ℕ → ℝ) := mean 4 N (fun s => (g s-N)^2)

lemma count_pos (N : ℕ) (hN : 4 ≤ N) : 0 < ((draws 4 N).card : ℝ) := by
  rw [count]
  exact_mod_cast Nat.choose_pos hN

lemma unbiased : Unbiased (fun s => G (M s)) := by
  intro N hN
  have he := gaps 4 N (by decide) hN
  norm_num [mean] at he
  have h := count_pos N hN
  rw [mean, div_eq_iff h.ne']
  unfold G
  rw [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  field_simp at he
  linarith

lemma total {g : Finset ℕ → ℝ} (hg : Unbiased g) (N : ℕ) :
    (∑ s ∈ draws 4 N, g s) = N * ((draws 4 N).card : ℝ) := by
  by_cases hn : 4 ≤ N
  · exact (div_eq_iff (count_pos N hn).ne').mp (hg N hn)
  have he : draws 4 N = ∅ := card_eq_zero.mp (by rw [count,Nat.choose_eq_zero_of_lt (by omega)])
  simp [he]

/-- Subtracting consecutive box totals gives equality of the two totals
on each layer, including empty layers. -/
lemma layer_zero {g : Finset ℕ → ℝ} (hg : Unbiased g) (N : ℕ) :
    (∑ s ∈ layer 4 N, (g s - G (M s))) = 0 := by
  have he := (total hg (N+1)).trans (total unbiased (N+1)).symm
  rw [step,step 4 N (fun s => G (M s)),total hg,total unbiased] at he
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (add_right_cancel he)

theorem only_rule (h : ℕ → ℝ) (hh : Unbiased (fun s => h (M s))) (m : ℕ) (hm : 4 ≤ m) :
    h m = 5/4*m-1 := by
  obtain _|n := m
  · omega
  have e := layer_zero hh n
  rw [layer_sum 3 n (fun t => h t - G t)] at e
  have hc : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne')

/-- Orthogonality to every function of the maximum. -/
lemma orthogonal {g : Finset ℕ → ℝ} (hg : Unbiased g) (f : ℕ → ℝ) (N : ℕ) :
    (∑ s ∈ draws 4 N, (g s - G (M s)) * f (M s)) = 0 := by
  induction N with
  | zero =>
    have e : draws 4 0 = ∅ := card_eq_zero.mp (by rw [count]; decide)
    simp [e]
  | succ N ih =>
    rw [step,ih,add_zero]
    calc
      _ = ∑ s ∈ layer 4 N, (g s - G (M s)) * f (N+1) :=
        sum_congr rfl fun s hs => by rw [maximum hs]
      _ = 0 := by rw [← sum_mul, layer_zero hg,zero_mul]

theorem best_unbiased (g : Finset ℕ → ℝ) (hg : Unbiased g) (N : ℕ) (hN : 4 ≤ N) :
    mse N (fun s => 5/4*(M s:ℝ)-1) ≤ mse N g := by
  unfold mse mean
  apply div_le_div_of_nonneg_right _ (count_pos N hN).le
  have he := orthogonal hg (fun m => 2 * (G m - N)) N
  rw [← add_zero (∑ s ∈ draws 4 N, (5/4*(M s:ℝ)-1-N)^2), ← he, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  unfold G
  linarith [sq_nonneg (g s - (5/4*(M s:ℝ)-1))]

lemma rising (k N : ℕ) :
    (∑ s ∈ draws (k+1) N, (M s:ℝ)*((M s:ℝ)+1)) =
      ((N+2).choose (k+3) : ℝ) * (k+2:ℝ) * (k+1:ℝ) := by
  induction N with
  | zero =>
    have e : draws (k+1) 0 = ∅ := card_eq_zero.mp (by rw [count,Nat.choose_eq_zero_of_lt (by omega)])
    simp [e,Nat.choose_eq_zero_of_lt (show 2 < k+3 by omega)]
  | succ N ih =>
    rw [step,ih,layer_sum k N (fun m => (m:ℝ)*(m+1:ℝ)), Nat.choose_succ_succ (N+2) (k+2)]
    have he := choose_inc (N+1) (k+1)
    push_cast at he ⊢
    linear_combination ((N:ℝ)+2) * choose_inc N k + ((k:ℝ)+1) * he

lemma mse_formula (N : ℕ) (hN : 4 ≤ N) (a : ℝ) :
    mse N (fun s => a*M s - 1) =
      a^2 * (2/3 * (N+1:ℝ)*(N+2:ℝ)) -
      (a^2+2*a*(N+1:ℝ)) * (4/5 * (N+1:ℝ)) + (N+1:ℝ)^2 := by
  rw [mse,mean, div_eq_iff (count_pos N hN).ne']
  have poly (m : ℝ) : (a*m-1-N)^2 =
      a^2 * (m*(m+1)) - (a^2+2*a*(N+1:ℝ))*m + (N+1:ℝ)^2 := by ring
  simp only [poly, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [rising 3 N, first 3 N, count]
  have h₁ := choose_inc N 4
  have h₂ := choose_inc (N+1) 5
  norm_num at h₁ h₂ ⊢
  linear_combination
    ((a^2+2*a*(N+1:ℝ))*4/5 - a^2*2/3*(N+2:ℝ))*h₁ - (a^2*10/3)*h₂

theorem smaller_is_better (N : ℕ) (hN : 4 ≤ N) :
    mse N (fun s => 5/4*(M s:ℝ)-1) = ((N:ℝ)-4)*(N+1)/24 ∧
    mse N (fun s => 6/5*(M s:ℝ)-1) =
      (N+1:ℝ)^2/625 + 576/625 * (((N:ℝ)-4)*(N+1)/24) ∧
    (mse N (fun s => 6/5*(M s:ℝ)-1) < mse N (fun s => 5/4*(M s:ℝ)-1) ↔ 9 ≤ N) := by
  rw [mse_formula N hN, mse_formula N hN]
  refine ⟨by ring, by ring, ?_⟩
  have hp : (0:ℝ) < N+1 := by positivity
  constructor
  · intro h
    by_contra hn
    have hu : (N:ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  · intro h
    have hl : (9:ℝ) ≤ N := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hl hp.le]

end Arche.Lessons.Astra.ClaimsStatistics1.Tickets
