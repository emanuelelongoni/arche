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

