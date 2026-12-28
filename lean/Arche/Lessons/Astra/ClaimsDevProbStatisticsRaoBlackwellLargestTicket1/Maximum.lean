import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Maximum

open Finset
noncomputable section

/-- The term indexed by i is the event that the largest ticket is i+1. -/
def avg (N n : ℕ) (f : ℝ → ℝ) :=
  (∑ i ∈ range N, (i.choose (n-1) : ℝ) * f ((i : ℝ)+1)) / (N.choose n : ℝ)

lemma hockey (N n r : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range N, ((i+r).choose (n-1+r) : ℝ) = (N+r).choose (n+r) := by
  induction N with
  | zero => simp [Nat.choose_eq_zero_of_lt (show r < n+r by omega)]
  | succ N ih =>
    rw [sum_range_succ, ih, show N.succ+r = N+r+1 by omega,
      show n+r = n-1+r+1 by omega, Nat.choose_succ_succ', Nat.cast_add, add_comm]

lemma step (i n : ℕ) (hn : 1 ≤ n) :
    (i.choose (n-1) : ℝ) * (i+1 : ℝ) = ((i+1).choose n : ℝ) * n := by
  have h := Nat.add_one_mul_choose_eq i (n-1)
  rw [Nat.sub_add_cancel hn, Nat.mul_comm] at h
  exact_mod_cast h

lemma rising (N n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range N, (i.choose (n-1) : ℝ) * (i+1 : ℝ)) =
      ((N+1).choose (n+1) : ℝ) * n ∧
    (∑ i ∈ range N, (i.choose (n-1) : ℝ) * (i+1 : ℝ) * (i+1+1 : ℝ)) =
      ((N+2).choose (n+2) : ℝ) * (n+1) * n := by
  constructor
  · simp_rw [fun i => step i n hn]
    have h1 := hockey N n 1 hn
    rw [Nat.sub_add_cancel hn] at h1
    rw [← sum_mul, h1]
  · have e (i : ℕ) : (i.choose (n-1) : ℝ) * (i+1 : ℝ) * (i+1+1 : ℝ) =
        ((i+2).choose (n+1) : ℝ) * (n+1) * n := by
      rw [step i n hn, mul_right_comm]
      have h := step (i+1) (n+1) (by omega)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      rw [h]
    simp_rw [e]
    rw [← sum_mul, ← sum_mul, show n+1 = n-1+2 by omega, hockey N n 2 hn]

lemma polynomial (N n : ℕ) (hn : 1 ≤ n) (h : n ≤ N) (f : ℝ → ℝ) (a b c : ℝ)
    (hf : ∀ x, f x = a * x * (x+1) + b * x + c) :
    avg N n f = a * (n:ℝ) * (N+1) * (N+2) / (n+2) + b * n * (N+1) / (n+1) + c := by
  have e (i : ℕ) : (i.choose (n-1) : ℝ) * f ((i:ℝ)+1) =
      a * ((i.choose (n-1) : ℝ) * (i+1 : ℝ) * (i+1+1 : ℝ)) +
      b * ((i.choose (n-1) : ℝ) * (i+1 : ℝ)) + c * (i.choose (n-1) : ℝ) := by
    rw [hf]; ring
  have s : ∑ i ∈ range N, (i.choose (n-1) : ℝ) = N.choose n := by simpa using hockey N n 0 hn
  unfold avg
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    (rising N n hn).1, (rising N n hn).2, s]
  have h1 := step N (n+1) (by omega)
  have h2 := step (N+1) (n+2) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2
  have t : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos h
  have q1 : ((N+1).choose (n+1) : ℝ) = (N.choose n : ℝ)*(N+1)/(n+1) :=
    (eq_div_iff (by positivity)).mpr h1.symm
  have q2 : ((N+2).choose (n+2) : ℝ) = ((N+1).choose (n+1) : ℝ)*(N+1+1)/(n+2) :=
    (eq_div_iff (by positivity)).mpr h2.symm
  rw [q2, q1]
  field_simp
  ring

theorem general {N n : ℕ} (hn : 1 ≤ n) (h : n ≤ N) :
    avg N n (fun _ => 1) = 1 ∧
    avg N n (fun x => (n+1 : ℝ)*x/n - 1) = N ∧
    avg N n (fun x => ((n+1 : ℝ)*x/n - 1 - N)^2) =
      ((N:ℝ)+1)*(N-n)/(n*(n+2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · rw [polynomial N n hn h _ 0 0 1 (by intro x; ring)]
    ring
  · rw [polynomial N n hn h _ 0 ((n+1 : ℝ)/n) (-1) (by intro x; ring)]
    field_simp
    ring
  · let t := ((n:ℝ)+1)/n
    rw [polynomial N n hn h _ (t^2) (-2*t*(N+1)-t^2) ((N+1)^2)
      (by intro x; unfold t; ring)]
    unfold t
    field_simp
    ring

theorem four {N : ℕ} (h : 4 ≤ N) :
    avg N 4 (fun _ => 1) = 1 ∧ avg N 4 (fun x => 5*x/4-1) = N ∧
    avg N 4 (fun x => (5*x/4-1-N)^2) = ((N:ℝ)+1)*(N-4)/24 := by
  have s := general (n := 4) (by decide) h
  norm_num at s
  exact s

/-- Ticket labels are one plus the elements of a sample in range N. -/
lemma largest_mem {n N : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ powersetCard n (range N)) : s.sup id ∈ s := by
  have h : s.Nonempty := card_pos.mp ((mem_powersetCard.mp hs).2.symm ▸ hn)
  simpa using (sup_mem_of_nonempty (f := id) h)

lemma ways {n N i : ℕ} (hn : 1 ≤ n) (hi : i < N) :
    ((powersetCard n (range N)).filter (fun s => s.sup id = i)).card = i.choose (n-1) := by
  have h (s : Finset ℕ) (hs : s ∈ powersetCard (n-1) (range i)) : i ∉ s :=
    fun h => (lt_irrefl i) (mem_range.mp ((mem_powersetCard.mp hs).1 h))
  rw [show i.choose (n-1) = (powersetCard (n-1) (range i)).card by simp]
  refine card_bij' (fun s _ => s.erase i) (fun s _ => insert i s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hS,hm⟩ := mem_filter.mp hs
    have hm' := largest_mem hn hS
    rw [hm] at hm'
    rw [mem_powersetCard, card_erase_of_mem hm', (mem_powersetCard.mp hS).2]
    refine ⟨fun j hj => mem_range.mpr ?_, rfl⟩
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hm ▸ (le_sup (f := id) hj : j ≤ s.sup id)) hji
  · intro s hs
    obtain ⟨hl,hc⟩ := mem_powersetCard.mp hs
    rw [mem_filter,mem_powersetCard,card_insert_of_notMem (h s hs),hc,Nat.sub_add_cancel hn]
    refine ⟨⟨insert_subset (mem_range.mpr hi) (hl.trans (range_mono hi.le)),rfl⟩,?_⟩
    rw [sup_insert,id_eq,max_eq_left_iff]
    exact Finset.sup_le_iff.mpr fun j hj => (mem_range.mp (hl hj)).le
  · intro s hs
    obtain ⟨hS,hm⟩ := mem_filter.mp hs
    exact insert_erase (hm ▸ largest_mem hn hS)
  · exact fun s hs => erase_insert (h s hs)

theorem uniform {N n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    avg N n f = (∑ s ∈ powersetCard n (range N), f (((s.sup id : ℕ) : ℝ)+1)) /
      ((powersetCard n (range N)).card : ℝ) := by
  have h : ∀ s ∈ powersetCard n (range N), s.sup id ∈ range N :=
    fun s hs => (mem_powersetCard.mp hs).1 (largest_mem hn hs)
  rw [avg, card_powersetCard, card_range,
    ← sum_fiberwise_of_maps_to' h (fun i => f ((i:ℝ)+1))]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sum_const,ways hn (mem_range.mp hi),nsmul_eq_mul]

end
theorem certificate :
    (∀ N n : ℕ, 1 ≤ n → n ≤ N →
    avg N n (fun _ => 1) = 1 ∧
    avg N n (fun x => (n+1 : ℝ)*x/n - 1) = N ∧
    avg N n (fun x => ((n+1 : ℝ)*x/n - 1 - N)^2) =
      ((N:ℝ)+1)*(N-n)/(n*(n+2))) ∧
    (∀ N : ℕ, 4 ≤ N →
    avg N 4 (fun _ => 1) = 1 ∧ avg N 4 (fun x => 5*x/4-1) = N ∧
    avg N 4 (fun x => (5*x/4-1-N)^2) = ((N:ℝ)+1)*(N-4)/24) :=
  ⟨fun _ _ => general, fun _ => four⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Maximum
