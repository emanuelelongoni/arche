import Mathlib
import Arche.Lessons.Primes.Elementary
import Arche.Lessons.ArithmeticFunctions.ReciprocalSquares

/-! Counting the numbers that avoid a set of primes: the notions used in `Avoiding`, `Shares`,
`ByShares` and `Thin`. -/

namespace Arche.Lessons.Next.N5Primes.SharedShares
open Finset Filter Topology
noncomputable section
open scoped Classical in
/-- The number of integers `n` with `1 ≤ n ≤ x` that have the property `P`. -/
def number (P : ℕ → Prop) (x : ℝ) : ℕ := ((Icc 1 ⌊x⌋₊).filter P).card

/-- `n` avoids `S`: no element of `S` divides `n`. -/
def Avoids (S : Set ℕ) (n : ℕ) : Prop := ∀ p ∈ S, ¬ p ∣ n

/-- The integers with the property `P` have the share `d`: the number of them up to `x`, divided
by `x`, tends to `d`. -/
def HasShare (P : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => (number P x : ℝ) / x) atTop (𝓝 d)

/-- The product of `1 - 1/p` over a finite set. -/
def share (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ))

/-- The sum of `1/p` over a finite set. -/
def recip (T : Finset ℕ) : ℝ := ∑ p ∈ T, 1 / (p : ℝ)

/-- The finite products over subsets of `S`. -/
def products (S : Set ℕ) : Set ℝ := {d | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ d = share T}

/-- The finite sums of reciprocals over subsets of `S`. -/
def sums (S : Set ℕ) : Set ℝ := {s | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ s = recip T}

/-- `δ_S`, the greatest lower bound of the finite products. -/
def delta (S : Set ℕ) : ℝ := sInf (products S)

lemma number_eq (P : ℕ → Prop) [DecidablePred P] (x : ℝ) :
    number P x = ((Icc 1 ⌊x⌋₊).filter P).card := by
  unfold number; congr

lemma number_mono {P Q : ℕ → Prop} (h : ∀ n, 1 ≤ n → P n → Q n) (x : ℝ) :
    number P x ≤ number Q x := by
  classical
  unfold number
  refine card_le_card fun n hn => ?_
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨hn.1, h n hn.1.1 hn.2⟩

lemma number_congr {P Q : ℕ → Prop} (h : ∀ n, 1 ≤ n → (P n ↔ Q n)) : number P = number Q :=
  funext fun x => le_antisymm (number_mono (fun n hn => (h n hn).1) x)
    (number_mono (fun n hn => (h n hn).2) x)

lemma number_split {P Q R : ℕ → Prop} (h : ∀ n, 1 ≤ n → (P n ↔ Q n ∨ R n))
    (d : ∀ n, 1 ≤ n → Q n → ¬ R n) (x : ℝ) : number P x = number Q x + number R x := by
  classical
  unfold number
  rw [← card_union_of_disjoint, ← filter_or]
  · refine congrArg card (filter_congr fun n hn => h n (mem_Icc.mp hn).1)
  · exact disjoint_filter.mpr fun n hn => d n (mem_Icc.mp hn).1

/-- There are at most `x/p` multiples of `p` up to `x`. -/
lemma multiples (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : (number (p ∣ ·) x : ℝ) ≤ x / p := by
  classical
  have : number (p ∣ ·) x = ⌊x⌋₊ / p := by
    unfold number
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    exact congrArg card (by ext n; simp only [mem_filter, mem_Icc, mem_Ioc, Nat.succ_le_iff])
  rw [this]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg p))

lemma factor {p : ℕ} (hp : p.Prime) : (0:ℝ) < 1 - 1 / (p:ℝ) ∧ 1 - 1 / (p:ℝ) ≤ 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have := (div_lt_one (by linarith : (0:ℝ) < p)).mpr h
  exact ⟨by linarith, by linarith [show (0:ℝ) ≤ 1 / (p:ℝ) by positivity]⟩

lemma share_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < share T :=
  prod_pos fun p hp => (factor (hT p hp)).1

lemma share_le_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : share T ≤ 1 :=
  prod_le_one₀ (fun p hp => (factor (hT p hp)).1.le) fun p hp => (factor (hT p hp)).2

lemma isGLB {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) : IsGLB (products S) (delta S) := by
  refine isGLB_csInf ⟨1, ∅, by simp, by simp [share]⟩ ⟨0, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (share_pos fun p hp => hS p (hT hp)).le

lemma delta_le {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ S) :
    delta S ≤ share T := (isGLB hS).1 ⟨T, hT, rfl⟩

lemma delta_nonneg {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 ≤ delta S := by
  refine (isGLB hS).2 ?_
  rintro _ ⟨T, hT, rfl⟩
  exact (share_pos fun p hp => hS p (hT hp)).le

lemma delta_near {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ share T < delta S + ε := by
  obtain ⟨_, ⟨T, hT, rfl⟩, -, h⟩ := (isGLB hS).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨T, hT, h⟩

/-- For a finite set the greatest lower bound is the product over the whole set. -/
lemma delta_finset {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : delta (T : Set ℕ) = share T := by
  refine le_antisymm (delta_le hT subset_rfl) ((isGLB (S := (T : Set ℕ)) hT).2 ?_)
  rintro _ ⟨U, hU, rfl⟩
  have hU' : U ⊆ T := by exact_mod_cast hU
  unfold share
  rw [← prod_sdiff hU']
  exact mul_le_of_le_one_left (share_pos fun p hp => hT p (hU' hp)).le
    (share_le_one fun p hp => hT p (mem_sdiff.mp hp).1)

/-- If the finite sums are bounded, then all but finitely many elements contribute little. -/
lemma tail {S : Set ℕ} (b : BddAbove (sums S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → Disjoint T F → recip F < ε := by
  have ne : (sums S).Nonempty := ⟨0, ∅, by simp, by simp [recip]⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, h⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup (sums S)) hε)
  refine ⟨T, hT, fun F hF d => ?_⟩
  have := le_csSup b ⟨T ∪ F, by simp [hT, hF], rfl⟩
  have e : recip (T ∪ F) = recip T + recip F := sum_union d
  linarith

/-- Every finite sum of reciprocals of squares is at most `2`. -/
lemma squares_le (T : Finset ℕ) : ∑ n ∈ T, 1 / (n:ℝ)^2 ≤ 2 := by
  have h := Arche.Lessons.ArithmeticFunctions.ReciprocalSquares.reciprocal
  exact (sum_le_hasSum T (fun n _ => by
    unfold ArithmeticFunctions.ReciprocalSquares.z; positivity) h.1).trans h.2.2.1

/-- The set of all primes. -/
def P : Set ℕ := {p | p.Prime}

/-- Only the number `1` avoids all primes. -/
lemma alone {x : ℝ} (hx : 1 ≤ x) : number (Avoids P) x = 1 := by
  classical
  rw [number_eq, card_eq_one]
  refine ⟨1, ext fun n => ?_⟩
  simp only [mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨n1, -⟩, h⟩
    by_contra ne
    obtain ⟨d, -, dn, -, hd, -⟩ := Primes.Elementary.leastDivisor n (by omega)
    exact h d hd dn
  · rintro rfl
    exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hx)⟩, fun p hp d => hp.one_lt.ne'
      (Nat.dvd_one.mp d)⟩

/-- So the numbers that avoid all primes have the share `0`. -/
lemma alone_share : HasShare (Avoids P) 0 := by
  refine (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [alone hx, Nat.cast_one]

end
end Arche.Lessons.Next.N5Primes.SharedShares
