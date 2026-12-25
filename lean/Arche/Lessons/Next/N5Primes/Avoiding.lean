import Mathlib
import Arche.Lessons.Next.N5Primes.SharedShares

/-! Which share of the numbers avoids a set of primes (`nt.spread.avoiding`).

This file is separate from `Shares` because `nt.primes.reciprocals.proof-by-shares` rests on it:
neither it nor its imports contain a certificate of `nt.primes.reciprocals`. -/

namespace Arche.Lessons.Next.N5Primes.Avoiding
open Finset Filter Topology SharedShares
noncomputable section

/-! ### Step 1: count one period -/

private lemma avoids_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    Avoids T n ↔ (∏ p ∈ T, p).Coprime n := by
  rw [Nat.coprime_prod_left_iff]
  exact forall₂_congr fun p hp => ((hT p hp).coprime_iff_not_dvd).symm

/-- `φ(D) = D δ_T`. -/
private lemma totient_eq {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ((∏ p ∈ T, p).totient : ℝ) = ((∏ p ∈ T, p : ℕ) : ℝ) * share T := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (∏ p ∈ T, p))
  rw [Nat.primeFactors_prod hT] at h
  push_cast at h
  simpa [share] using h

/-- Up to `k D` there are `k φ(D)` numbers coprime to `D`. -/
private lemma periods (D k : ℕ) : ((Icc 1 (k * D)).filter (D.Coprime ·)).card = k * D.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Icc 1 ((k+1) * D) = Icc 1 (k * D) ∪ Ico (k * D + 1) (k * D + 1 + D) := by
      ext n; simp only [mem_Icc, mem_union, mem_Ico, add_mul, one_mul]; omega
    have d : Disjoint (Icc 1 (k * D)) (Ico (k * D + 1) (k * D + 1 + D)) :=
      disjoint_left.mpr fun n h h' => by simp only [mem_Icc, mem_Ico] at h h'; omega
    rw [e, filter_union, card_union_of_disjoint (disjoint_filter_filter d), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

/-- Step 1. The number `A_T(x)` differs from `x δ_T` by at most `D`. -/
lemma period {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {x : ℝ} (hx : 0 ≤ x) :
    |(number (Avoids T) x : ℝ) - x * share T| ≤ (∏ p ∈ T, p : ℕ) := by
  classical
  set D := ∏ p ∈ T, p with hD
  have D0 : 0 < D := prod_pos fun p hp => (hT p hp).pos
  have D0' : (0:ℝ) < D := by exact_mod_cast D0
  set N := ⌊x⌋₊ with hN
  set k := N / D with hk
  have kN : k * D ≤ N := Nat.div_mul_le_self N D
  have Nx : (N:ℝ) ≤ x := Nat.floor_le hx
  have kx : (k:ℝ) * D ≤ x := le_trans (by exact_mod_cast kN) Nx
  have xk : x < k * D + D := by
    have h1 : N + 1 ≤ k * D + D := by
      have := Nat.lt_div_mul_add (a := N) D0
      rw [← hk] at this
      exact this
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h1)
  have tot := totient_eq hT
  rw [← hD] at tot
  have num : number (Avoids T) x = ((Icc 1 N).filter (D.Coprime ·)).card := by
    unfold number
    exact congrArg card (filter_congr fun n _ => avoids_iff hT n)
  -- between `k D` and `x`
  have low : k * D.totient ≤ number (Avoids T) x := by
    rw [num, ← periods]
    exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right kN))
  have high : number (Avoids T) x ≤ k * D.totient + (N - k * D) := by
    rw [num, ← periods]
    have : (Icc 1 N).filter (D.Coprime ·) ⊆
        (Icc 1 (k * D)).filter (D.Coprime ·) ∪ Ioc (k * D) N := by
      intro n
      simp only [mem_filter, mem_Icc, mem_union, mem_Ioc]
      intro h
      by_cases c : n ≤ k * D
      · exact Or.inl ⟨⟨h.1.1, c⟩, h.2⟩
      · exact Or.inr ⟨by omega, h.1.2⟩
    exact (card_le_card this).trans ((card_union_le _ _).trans (by simp))
  have low' : (k:ℝ) * (D * share T) ≤ number (Avoids T) x := by
    rw [← tot]; exact_mod_cast low
  have high' : (number (Avoids T) x : ℝ) ≤ k * (D * share T) + (N - k * D) := by
    rw [← tot]
    have : ((N - k * D : ℕ) : ℝ) = N - k * D := by rw [Nat.cast_sub kN]; push_cast; ring
    rw [← this]; exact_mod_cast high
  have s0 := share_pos hT
  have s1 := share_le_one hT
  have a : (k:ℝ) * D * share T ≤ x * share T := mul_le_mul_of_nonneg_right kx s0.le
  have b : x * share T ≤ k * D * share T + D := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Step 2: two exponential bounds -/

/-- Step 2. `4^{-t} ≤ 1 - t ≤ e^{-t}` for `0 ≤ t ≤ 1/2`; the first by convexity. -/
lemma exponential {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) :
    (4:ℝ) ^ (-t) ≤ 1 - t ∧ 1 - t ≤ Real.exp (-t) := by
  constructor
  · have half : (4:ℝ) ^ (-(1/2) : ℝ) = 1/2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have c := (convexOn_rpow_left (b := 4) (by norm_num)).2 (Set.mem_univ 0)
      (Set.mem_univ (-(1/2))) (show 0 ≤ 1 - 2*t by linarith) (show 0 ≤ 2*t by linarith) (by ring)
    simp only [smul_eq_mul, half, Real.rpow_zero] at c
    rw [show (1 - 2*t) * 0 + 2*t * -(1/2) = -t by ring] at c
    linarith
  · linarith [Real.add_one_le_exp (-t)]

/-! ### Step 3: part (b) -/

/-- `4^{-σ_T} ≤ δ_T ≤ e^{-σ_T}`. -/
lemma compare {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (4:ℝ) ^ (-recip T) ≤ share T ∧ share T ≤ Real.exp (-recip T) := by
  have h (p : ℕ) (hp : p ∈ T) := exponential (t := 1/(p:ℝ)) (by positivity)
    (one_div_le_one_div_of_le two_pos (by exact_mod_cast (hT p hp).two_le))
  unfold recip share
  rw [← sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num), Real.exp_sum]
  exact ⟨prod_le_prod₀ (fun p _ => by positivity) fun p hp => (h p hp).1,
    prod_le_prod₀ (fun p hp => (factor (hT p hp)).1.le) fun p hp => (h p hp).2⟩

lemma positive_iff {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < delta S ↔ BddAbove (sums S) := by
  constructor
  · intro pos
    by_contra unb
    rw [not_bddAbove_iff] at unb
    obtain ⟨_, ⟨T, hT, rfl⟩, h⟩ := unb (-Real.log (delta S))
    have := (delta_le hS hT).trans (compare fun p hp => hS p (hT hp)).2
    have l := (Real.log_le_iff_le_exp pos).mpr this
    linarith
  · rintro ⟨C, hC⟩
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) (-C)) ((isGLB hS).2 ?_)
    rintro _ ⟨T, hT, rfl⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hC ⟨T, hT, rfl⟩))).trans
      (compare fun p hp => hS p (hT hp)).1

/-! ### Steps 4 and 5: part (a) -/

private lemma small {D ε x : ℝ} (hε : 0 < ε) (h : 2 * D / ε ≤ x) : D ≤ ε / 2 * x := by
  rw [div_le_iff₀ hε] at h; linarith

/-- Step 4. -/
lemma upper {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, 0 < x → (number (Avoids S) x : ℝ) / x ≤ delta S + ε := by
  obtain ⟨T, hT, near⟩ := delta_near hS (half_pos hε)
  refine ⟨2 * (∏ p ∈ T, p : ℕ) / ε, fun x hx x0 => ?_⟩
  have one := (abs_le.mp (period (fun p hp => hS p (hT hp)) x0.le)).2
  have sub : (number (Avoids S) x : ℝ) ≤ number (Avoids T) x := by
    exact_mod_cast number_mono (P := Avoids S) (Q := Avoids T) (fun n _ h p hp => h p (hT hp)) x
  have D := small hε hx
  rw [div_le_iff₀ x0]
  have := mul_le_mul_of_nonneg_left near.le x0.le
  linarith

/-- Step 5. -/
lemma lower {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, 0 < x → delta S - ε ≤ (number (Avoids S) x : ℝ) / x := by
  classical
  rcases (delta_nonneg hS).eq_or_lt with zero | pos
  · exact ⟨0, fun x _ x0 => by rw [← zero]; have : 0 ≤ (number (Avoids S) x : ℝ) / x := by positivity
                               linarith⟩
  obtain ⟨T, hT, rest⟩ := tail ((positive_iff hS).mp pos) (half_pos hε)
  refine ⟨2 * (∏ p ∈ T, p : ℕ) / ε, fun x hx x0 => ?_⟩
  have one := (abs_le.mp (period (fun p hp => hS p (hT hp)) x0.le)).1
  -- the primes of `S` outside `T` up to `x`
  let F := (Icc 1 ⌊x⌋₊).filter fun p => p ∈ S ∧ p ∉ T
  have hF : recip F < ε / 2 := rest F (fun p hp => (mem_filter.mp hp).2.1)
    (disjoint_left.mpr fun p h h' => (mem_filter.mp h').2.2 h)
  have cover : number (Avoids T) x ≤ number (Avoids S) x + ∑ p ∈ F, number (p ∣ ·) x := by
    simp only [number_eq]
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    intro n hn
    obtain ⟨m, hn⟩ := mem_filter.mp hn
    by_cases a : Avoids S n
    · exact mem_union_left _ (mem_filter.mpr ⟨m, a⟩)
    · unfold Avoids at a
      push Not at a
      obtain ⟨p, hp, d⟩ := a
      obtain ⟨n1, nx⟩ := mem_Icc.mp m
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(hS p hp).pos, (Nat.le_of_dvd n1 d).trans nx⟩, hp, fun h => hn p h d⟩,
        mem_filter.mpr ⟨m, d⟩⟩)
  have cover' : (number (Avoids T) x : ℝ) ≤ number (Avoids S) x + x * recip F := by
    calc (number (Avoids T) x : ℝ) ≤ number (Avoids S) x + ∑ p ∈ F, (number (p ∣ ·) x : ℝ) := by
          exact_mod_cast cover
      _ ≤ _ := by
          unfold recip
          rw [mul_sum]
          exact add_le_add_right (sum_le_sum fun p _ => by
            rw [mul_one_div]; exact multiples p x0.le) _
  have D := small hε hx
  rw [le_div_iff₀ x0]
  have := mul_le_mul_of_nonneg_left (delta_le hS hT) x0.le
  have := mul_le_mul_of_nonneg_left hF.le x0.le
  linarith

lemma has_share {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) : HasShare (Avoids S) (delta S) := by
  rw [HasShare, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a, ha⟩ := upper hS (half_pos hε)
  obtain ⟨b, hb⟩ := lower hS (half_pos hε)
  refine ⟨max 1 (max a b), fun x hx => ?_⟩
  have x1 : 0 < x := by linarith [(le_max_left 1 (max a b)).trans hx]
  have := ha x ((le_max_left a b).trans ((le_max_right 1 _).trans hx)) x1
  have := hb x ((le_max_right a b).trans ((le_max_right 1 _).trans hx)) x1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma thirty (m : ℤ) :
    ((Ico m (m+30)).filter fun n => ¬ (2:ℤ) ∣ n ∧ ¬ (3:ℤ) ∣ n ∧ ¬ (5:ℤ) ∣ n).card = 8 := by
  have e : Ico m (m+30) = (Ico (0:ℤ) 30).map (addLeftEmbedding m) := by simp
  rw [e, filter_map, card_map]
  have c : (Ico (0:ℤ) 30).filter ((fun n => ¬ (2:ℤ) ∣ n ∧ ¬ (3:ℤ) ∣ n ∧ ¬ (5:ℤ) ∣ n) ∘
      (addLeftEmbedding m)) = (Ico (0:ℤ) 30).filter fun i =>
        ¬ (2:ℤ) ∣ m % 30 + i ∧ ¬ (3:ℤ) ∣ m % 30 + i ∧ ¬ (5:ℤ) ∣ m % 30 + i := by
    refine filter_congr fun i _ => ?_
    simp only [Function.comp, addLeftEmbedding_apply]
    omega
  rw [c]
  have l := Int.emod_nonneg m (show (30:ℤ) ≠ 0 by norm_num)
  have u := Int.emod_lt_of_pos m (show (0:ℤ) < 30 by norm_num)
  generalize m % 30 = r at l u
  interval_cases r <;> decide

/-- `nt.spread.avoiding.proof`. For a set `S` of primes, `δ_S` is the greatest lower bound of the
finite products; (a) the numbers that avoid `S` have the share `δ_S`; (b) this is positive if and
only if the finite sums of reciprocals are bounded. Then the example `{2,3,5}`. -/
theorem avoiding :
    (∀ S : Set ℕ, (∀ p ∈ S, p.Prime) →
      IsGLB (products S) (delta S) ∧
      Tendsto (fun x : ℝ => (number (fun n => ∀ p ∈ S, ¬ p ∣ n) x : ℝ) / x) atTop (𝓝 (delta S)) ∧
      (0 < delta S ↔ BddAbove (sums S))) ∧
    delta {2, 3, 5} = 4/15 ∧
    ∀ m : ℤ, ((Ico m (m+30)).filter
      fun n => ¬ (2:ℤ) ∣ n ∧ ¬ (3:ℤ) ∣ n ∧ ¬ (5:ℤ) ∣ n).card = 8 := by
  refine ⟨fun S hS => ⟨isGLB hS, has_share hS, positive_iff hS⟩, ?_, thirty⟩
  have h := delta_finset (T := {2, 3, 5}) (by intro p hp; fin_cases hp <;> norm_num)
  push_cast at h
  rw [h]
  norm_num [share]

end
end Arche.Lessons.Next.N5Primes.Avoiding
