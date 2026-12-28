import Mathlib

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.PrimeTable
noncomputable section

open List
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Sufficient remaining suffixes. Skip a digit or consume it. -/
def row : ℕ → List (List ℕ)
  | 0 => [[2], [3], [5], [7], [1,1], [1,9], [4,1], [6,1], [8,9], [4,0,9], [4,4,9], [4,9,9], [8,8,1], [9,9,1], [6,4,6,9], [6,9,4,9], [9,0,0,1], [9,0,4,9], [9,6,4,9], [9,9,4,9], [6,0,6,4,9], [6,6,6,6,4,9], [9,4,6,6,6,9], [6,0,0,0,0,0,4,9], [6,6,0,0,0,0,4,9], [6,6,6,0,0,0,4,9]]
  | 1 => [[1], [2], [3], [5], [7], [9]]
  | 2 => [[0,9], [1], [2], [3], [4,9], [5], [7], [8,9], [9,9]]
  | 3 => [[0,0,0,0,0,4,9], [0,6,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,0,0,0,0,4,9], [6,6,0,0,0,4,9], [6,6,6,4,9], [7], [8,9], [9,4,9]]
  | 4 => [[1,1], [2], [3], [4,1], [5], [6,1], [7], [8,1], [9]]
  | 5 => [[0,0,1], [0,4,9], [1,1], [1,9], [2], [3], [4,0,9], [4,1], [4,4,9], [4,6,6,6,9], [4,9,9], [5], [6,1], [6,4,9], [7], [8,8,1], [8,9], [9,1], [9,4,9]]
  | 6 => [[0,0,0,0,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,4,9], [7], [8,9], [9,4,9]]
  | 7 => [[0,9], [1], [2], [3], [4,9], [5], [6,9], [7], [8,9], [9,9]]
  | 8 => [[0,0,0,0,4,9], [0,6,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,0,0,0,4,9], [6,6,4,9], [7], [8,9], [9,4,9]]
  | 9 => [[1], [2], [3], [4,9], [5], [7], [8,9]]
  | 10 => [[0,1], [1,1], [1,9], [2], [3], [4,1], [4,9], [5], [6,1], [7], [8,8,1], [8,9], [9,1]]
  | 11 => [[0,9], [1], [2], [3], [4,9], [5], [6,6,6,9], [7], [8,9], [9,9]]
  | 12 => [[0,0,1], [1,1], [2], [3], [4,1], [5], [6,1], [7], [8,1], [9]]
  | 13 => [[0,0,0,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,4,9], [7], [8,9], [9,4,9]]
  | 14 => [[0,1], [1,1], [2], [3], [4,1], [5], [6,1], [7], [8,1], [9]]
  | 15 => [[0,9], [1], [2], [3], [4,9], [5], [6,6,9], [7], [8,9], [9,9]]
  | 16 => [[0,0,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,4,9], [7], [8,9], [9,4,9]]
  | 17 => [[0,4,9], [1], [2], [3], [4,0,9], [4,4,9], [4,6,9], [4,9,9], [5], [6,4,9], [7], [8,9], [9,4,9]]
  | _ => []

/-- Invariants on the prefix. Row 1 only allows even digits. After 4 followed by
    sixes use mod 7, after 8 followed by zeros use mod 3. Row 9 stays divisible by 3. -/
def inv (n : ℕ) : ℕ → Prop
  | 0 => n = 0
  | 1 => 0 < n ∧ ¬ n.Prime
  | 2 => 4 ≤ n ∧ n % 7 = 4 ∧ 2 ∣ n
  | 3 => n = 6
  | 4 => 8 ≤ n ∧ n % 3 = 2 ∧ 2 ∣ n
  | 5 => n = 9
  | 6 => n = 60
  | 7 => n = 600004 ∨ n = 60004 ∨ n = 6004 ∨ n = 604 ∨ n = 64 ∨ n = 660004 ∨ n = 66004 ∨ n = 6604 ∨ n = 664 ∨ n = 666004 ∨ n = 66604 ∨ n = 6664 ∨ n = 9466
  | 8 => n = 66
  | 9 => 3 < n ∧ 3 ∣ n
  | 10 => n = 90
  | 11 => n = 94
  | 12 => n = 98
  | 13 => n = 600 ∨ n = 660 ∨ n = 666
  | 14 => n = 908 ∨ n = 980
  | 15 => n = 946
  | 16 => n = 6000 ∨ n = 6600 ∨ n = 6660
  | 17 => n = 60000 ∨ n = 66000 ∨ n = 66600
  | _ => False

def hits (i : ℕ) (w : List ℕ) := ∃ t ∈ row i, t <+ w

theorem liftHit {i j d : ℕ} {w : List ℕ}
    (ok : ∀ t ∈ row j, t ∈ row i ∨ d :: t ∈ row i)
    (h : hits j w) : hits i (d :: w) := by
  obtain ⟨t,ht,hs⟩ := h
  rcases ok t ht with h | h
  · exact ⟨t,h,hs.cons d⟩
  · exact ⟨d :: t,h,hs.cons_cons d⟩

theorem direct {i d : ℕ} {w : List ℕ} (h : [d] ∈ row i) : hits i (d :: w) :=
  ⟨[d],h,(nil_sublist w).cons_cons d⟩

theorem composite {n : ℕ} (k : ℕ) (h : k ∣ n) (a : 2 ≤ k) (b : k < n) : ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt h a b

theorem finalState {i n : ℕ} (hi : i < 18) (h : inv n i) : ¬ n.Prime := by
  interval_cases i <;> simp only [inv] at h
  · subst n; norm_num
  · exact h.2
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 3 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · exact composite 3 h.2 (by decide) h.1
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega
  · apply composite 2 <;> omega

def advances (i n d : ℕ) := ∀ w : List ℕ,
  (∀ j, j < 18 → inv (10*n+d) j → hits j w) → hits i (d :: w)

theorem step0 {n d : ℕ} (hn : inv n 0) (hd : d < 10) : advances 0 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 0) (by decide)
    apply ih 0 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · norm_num
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 2) (by decide)
    apply ih 2 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 3) (by decide)
    apply ih 3 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 4) (by decide)
    apply ih 4 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 5) (by decide)
    apply ih 5 (by decide)
    simp only [inv]
    omega

theorem step1 {n d : ℕ} (hn : inv n 1) (hd : d < 10) : advances 1 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)

theorem step2 {n d : ℕ} (hn : inv n 2) (hd : d < 10) : advances 2 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 2) (by decide)
    apply ih 2 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 7 (by omega) (by decide) (by omega)⟩

theorem step3 {n d : ℕ} (hn : inv n 3) (hd : d < 10) : advances 3 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 6) (by decide)
    apply ih 6 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 8) (by decide)
    apply ih 8 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step4 {n d : ℕ} (hn : inv n 4) (hd : d < 10) : advances 4 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 4) (by decide)
    apply ih 4 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 3 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)

theorem step5 {n d : ℕ} (hn : inv n 5) (hd : d < 10) : advances 5 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 10) (by decide)
    apply ih 10 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · exact composite 7 (by decide) (by decide) (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 11) (by decide)
    apply ih 11 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 12) (by decide)
    apply ih 12 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step6 {n d : ℕ} (hn : inv n 6) (hd : d < 10) : advances 6 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 13) (by decide)
    apply ih 13 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step7 {n d : ℕ} (hn : inv n 7) (hd : d < 10) : advances 7 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact composite 11 (by decide) (by decide) (by decide)
    · exact composite 17 (by decide) (by decide) (by decide)
    · exact composite 11 (by decide) (by decide) (by decide)
    · exact composite 23 (by decide) (by decide) (by decide)
    · exact composite 11 (by decide) (by decide) (by decide)
    · exact composite 19 (by decide) (by decide) (by decide)
    · exact composite 13 (by decide) (by decide) (by decide)
    · exact composite 257 (by decide) (by decide) (by decide)
    · exact composite 61 (by decide) (by decide) (by decide)
    · exact composite 11 (by decide) (by decide) (by decide)
    · exact composite 79 (by decide) (by decide) (by decide)
    · exact composite 11 (by decide) (by decide) (by decide)
    · exact composite 41 (by decide) (by decide) (by decide)

theorem step8 {n d : ℕ} (hn : inv n 8) (hd : d < 10) : advances 8 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 13) (by decide)
    apply ih 13 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 13) (by decide)
    apply ih 13 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step9 {n d : ℕ} (hn : inv n 9) (hd : d < 10) : advances 9 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step10 {n d : ℕ} (hn : inv n 10) (hd : d < 10) : advances 10 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · exact composite 17 (by decide) (by decide) (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 14) (by decide)
    apply ih 14 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step11 {n d : ℕ} (hn : inv n 11) (hd : d < 10) : advances 11 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 15) (by decide)
    apply ih 15 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · exact composite 13 (by decide) (by decide) (by decide)

theorem step12 {n d : ℕ} (hn : inv n 12) (hd : d < 10) : advances 12 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 14) (by decide)
    apply ih 14 (by decide)
    simp only [inv]
    omega
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · exact composite 3 (by decide) (by decide) (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)

theorem step13 {n d : ℕ} (hn : inv n 13) (hd : d < 10) : advances 13 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 16) (by decide)
    apply ih 16 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step14 {n d : ℕ} (hn : inv n 14) (hd : d < 10) : advances 14 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl|rfl
    · exact composite 3 (by decide) (by decide) (by decide)
    · exact composite 3 (by decide) (by decide) (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)

theorem step15 {n d : ℕ} (hn : inv n 15) (hd : d < 10) : advances 15 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    refine ⟨by omega, ?_⟩
    rcases hn with rfl
    · exact composite 17 (by decide) (by decide) (by decide)

theorem step16 {n d : ℕ} (hn : inv n 16) (hd : d < 10) : advances 16 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 17) (by decide)
    apply ih 17 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem step17 {n d : ℕ} (hn : inv n 17) (hd : d < 10) : advances 17 n d := by
  intro w ih
  simp only [inv] at hn
  interval_cases d
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · exact direct (by decide)
  · exact direct (by decide)
  · apply liftHit (j := 7) (by decide)
    apply ih 7 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega
  · exact direct (by decide)
  · apply liftHit (j := 1) (by decide)
    apply ih 1 (by decide)
    simp only [inv]
    exact ⟨by omega, composite 2 (by omega) (by decide) (by omega)⟩
  · apply liftHit (j := 9) (by decide)
    apply ih 9 (by decide)
    simp only [inv]
    omega

theorem cover (w : List ℕ) (hw : ∀ d ∈ w, d < 10) (n i : ℕ) (hi : i < 18)
    (h : inv n i) (hp : (Nat.ofDigits 10 w.reverse + 10^w.length * n).Prime) :
    hits i w := by
  induction w generalizing i n with
  | nil => exact (finalState hi h (by simpa using hp)).elim
  | cons d w ih =>
    have hd := hw d mem_cons_self
    have step : advances i n d := by
      interval_cases i
      · exact step0 h hd
      · exact step1 h hd
      · exact step2 h hd
      · exact step3 h hd
      · exact step4 h hd
      · exact step5 h hd
      · exact step6 h hd
      · exact step7 h hd
      · exact step8 h hd
      · exact step9 h hd
      · exact step10 h hd
      · exact step11 h hd
      · exact step12 h hd
      · exact step13 h hd
      · exact step14 h hd
      · exact step15 h hd
      · exact step16 h hd
      · exact step17 h hd
    apply step w
    intro j hj hjn
    apply ih (fun e he => hw e (mem_cons_of_mem d he)) _ _ hj hjn
    rw [reverse_cons, Nat.ofDigits_append, length_reverse, Nat.ofDigits_singleton,
        length_cons, pow_succ] at hp
    convert hp using 1
    ring

def table : List ℕ := [2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649, 9949, 60649, 666649, 946669, 60000049, 66000049, 66600049]

theorem certificate :
    (∀ p : ℕ, p.Prime → ∃ q ∈ table, (Nat.digits 10 q).reverse <+ (Nat.digits 10 p).reverse) ∧
    (∀ q ∈ table, Nat.Prime q) ∧
    (∀ q ∈ table, ∀ r ∈ table, (Nat.digits 10 q).reverse <+ (Nat.digits 10 r).reverse → q = r) := by
  have digits : table.map (fun n => (Nat.digits 10 n).reverse) = row 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t,ht,hs⟩ := cover (Nat.digits 10 p).reverse
      (fun _ h => Nat.digits_lt_base (by decide) (mem_reverse.mp h)) 0 0 (by decide)
      (by rfl) (by simpa [Nat.ofDigits_digits] using hp)
    rw [← digits, mem_map] at ht
    obtain ⟨q,hq,rfl⟩ := ht
    exact ⟨q,hq,hs⟩
  · simp only [table, forall_mem_cons, not_mem_nil, false_implies, forall_const, and_true]
    norm_num
  · have anti : ∀ a ∈ row 0, ∀ b ∈ row 0, a <+ b → a = b := by decide +kernel
    rw [← digits] at anti
    intro q hq r hr sub
    exact Nat.digits_inj_iff.mp (List.reverse_injective (anti _ (mem_map_of_mem hq)
      _ (mem_map_of_mem hr) sub))

end
end Arche.Lessons.Astra.ClaimsFiniteMemory1.PrimeTable
