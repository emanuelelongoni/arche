import Mathlib
import Arche.Lessons.Additive.BrunLimits
import Arche.Lessons.Next.N5Primes.Avoiding

/-! Thin sets of primes: compare with the squares, with the twin primes, or count the numbers built from
finitely many primes. -/

namespace Arche.Lessons.Next.N5Primes.Thin
open Finset Filter Topology SharedShares Avoiding
noncomputable section

/-- Step 1. If at most `C √x` elements of `S` are at most `x`, then every finite sum of
reciprocals is at most `2 C²`. -/
lemma root_sums {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) {C : ℝ}
    (thin : ∀ x : ℝ, 1 ≤ x → (number (· ∈ S) x : ℝ) ≤ C * √x)
    {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ S) : recip T ≤ 2 * C^2 := by
  classical
  -- `s` is the `k s`-th element of `S`
  let k (s : ℕ) : ℕ := number (· ∈ S) s
  have k_eq (s : ℕ) : k s = ((Icc 1 s).filter (· ∈ S)).card := by simp [k, number]
  have mono {a b : ℕ} (hb : b ∈ S) (h : a < b) : k a < k b := by
    rw [k_eq, k_eq]
    refine card_lt_card (Finset.ssubset_iff_of_subset
      (filter_subset_filter _ (Icc_subset_Icc_right h.le)) |>.mpr ⟨b, ?_, ?_⟩)
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS b hb).pos, le_rfl⟩, hb⟩
    · simp [h]
  have inj : Set.InjOn k T := by
    intro a ha b hb e
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (mono (hT hb) h).ne
    · exact h
    · exact absurd e (mono (hT ha) h).ne'
  have term (s : ℕ) (hs : s ∈ T) : 1 / (s:ℝ) ≤ C^2 * (1 / (k s:ℝ)^2) := by
    have s1 : (1:ℝ) ≤ s := by exact_mod_cast (hS s (hT hs)).one_le
    have k1 : (0:ℝ) < k s := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (mono (hT hs) (hS s (hT hs)).pos)
    have h : (k s : ℝ) ≤ C * √s := thin s s1
    have sq : (k s : ℝ)^2 ≤ C^2 * s := by
      calc (k s : ℝ)^2 ≤ (C * √s)^2 := pow_le_pow_left₀ k1.le h 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  calc recip T ≤ ∑ s ∈ T, C^2 * (1 / (k s:ℝ)^2) := sum_le_sum term
    _ = C^2 * ∑ n ∈ T.image k, 1 / (n:ℝ)^2 := by rw [← mul_sum, sum_image inj]
    _ ≤ C^2 * 2 := mul_le_mul_of_nonneg_left (squares_le _) (sq_nonneg C)
    _ = _ := by ring

/-- A set of primes with bounded sums of reciprocals leaves a positive share. -/
lemma positive {S : Set ℕ} (hS : ∀ p ∈ S, p.Prime) (b : BddAbove (sums S)) :
    ∃ d : ℝ, 0 < d ∧ HasShare (fun n => ∀ p ∈ S, ¬ p ∣ n) d :=
  ⟨delta S, ((avoiding.1 S hS).2.2).mpr b, (avoiding.1 S hS).2.1⟩

/-- Step 2. The sums over the twin primes are bounded. -/
lemma twin_sums : BddAbove (sums {p | p.Prime ∧ (p+2).Prime}) := by
  have h := Arche.Lessons.Additive.BrunLimits.certificate.2
  have h' := (summable_subtype_iff_indicator (f := fun p : ℕ => 1/(p:ℝ))
    (s := {p | p.Prime ∧ (p+2).Prime})).mp h
  refine ⟨∑' p, Set.indicator {p | p.Prime ∧ (p+2).Prime} (fun p : ℕ => 1/(p:ℝ)) p, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have e : recip T = ∑ p ∈ T, Set.indicator {p | p.Prime ∧ (p+2).Prime} (fun p : ℕ => 1/(p:ℝ)) p :=
    sum_congr rfl fun p hp => (Set.indicator_of_mem (hT hp) (fun p : ℕ => 1/(p:ℝ))).symm
  rw [e]
  exact h'.sum_le_tsum T fun p _ => Set.indicator_nonneg (fun _ _ => by positivity) p

/-- Step 3, the count. At most `2^k √x` numbers up to `x` have all their prime divisors in a set
of `k` elements: such a number is `m² s`, where `s` is a product of different primes of the set. -/
lemma few (F : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (number (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ∈ F) x : ℝ) ≤ 2 ^ F.card * √x := by
  classical
  have cover : (Icc 1 ⌊x⌋₊).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ∈ F) ⊆
      (F.powerset ×ˢ Icc 1 ⌊x⌋₊.sqrt).image fun a => a.2 ^ 2 * ∏ p ∈ a.1, p := by
    intro n hn
    obtain ⟨m, hn⟩ := mem_filter.mp hn
    obtain ⟨n1, nx⟩ := mem_Icc.mp m
    obtain ⟨m, s, e, sf⟩ := exists_sq_mul_squarefree n
    have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at e; omega)
    refine mem_image.mpr ⟨(s.primeFactors, m), mem_product.mpr ⟨mem_powerset.mpr fun p hp => ?_,
      mem_Icc.mpr ⟨m0, ?_⟩⟩, ?_⟩
    · obtain ⟨pp, d, -⟩ := Nat.mem_primeFactors.mp hp
      exact hn p pp (e ▸ dvd_mul_of_dvd_right d _)
    · exact Nat.le_sqrt'.mpr ((Nat.le_of_dvd n1 ⟨s, e.symm⟩).trans nx)
    · simp only [Nat.prod_primeFactors_of_squarefree sf, e]
  have c := (card_le_card cover).trans card_image_le
  rw [card_product, card_powerset, Nat.card_Icc, Nat.add_sub_cancel] at c
  rw [number_eq]
  calc _ ≤ ((2 ^ F.card * ⌊x⌋₊.sqrt : ℕ) : ℝ) := by exact_mod_cast c
    _ = 2 ^ F.card * (⌊x⌋₊.sqrt : ℝ) := by push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.nat_sqrt_le_real_sqrt.trans
        (Real.sqrt_le_sqrt (Nat.floor_le hx))) (by positivity)

/-- The numbers that avoid all primes outside `F` are those with all prime divisors in `F`. -/
lemma built (F : Finset ℕ) (n : ℕ) : Avoids ({p | p.Prime} \ (F : Set ℕ)) n ↔
    ∀ p : ℕ, p.Prime → p ∣ n → p ∈ F :=
  ⟨fun h p hp d => by_contra fun o => h p ⟨hp, o⟩ d, fun h p hp d => hp.2 (h p hp.1 d)⟩

/-- Step 3, the share. -/
lemma cofinite_share (F : Finset ℕ) : HasShare (Avoids ({p | p.Prime} \ (F : Set ℕ))) 0 := by
  have up : Tendsto (fun x : ℝ => (2:ℝ) ^ F.card / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' (Eventually.of_forall fun x => ?_) ?_ up
  · rcases le_total 0 x with h | h
    · positivity
    · simp [number, Nat.floor_of_nonpos h]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := few F hx.le
    rw [← number_congr fun n _ => built F n] at h
    rw [div_le_div_iff₀ hx (Real.sqrt_pos.mpr hx)]
    calc _ ≤ 2 ^ F.card * √x * √x := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg x)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx.le]

/-- Step 3, the conclusion: by part (b) of `nt.spread.avoiding` the sums have no bound. -/
lemma cofinite_sums (F : Finset ℕ) : ¬ BddAbove (sums ({p | p.Prime} \ (F : Set ℕ))) := by
  intro b
  obtain ⟨-, lim, iff⟩ := avoiding.1 ({p | p.Prime} \ (F : Set ℕ)) fun _ h => h.1
  exact (iff.mpr b).ne' (tendsto_nhds_unique lim (cofinite_share F))

/-- `x.nt.spread.thin.solution`. (a) At most `C √x` elements up to `x`: the sums of reciprocals are at
most `2 C²` and the share is positive. (b) The twin primes: the share is positive. (c) All primes
except those of a finite set `F`: at most `2^k √x` numbers up to `x` avoid them, where `k` is the
number of elements of `F`; the share is `0`; so the sums of the reciprocals are not bounded. With
`F` empty these are all primes. -/
theorem thin :
    (∀ S : Set ℕ, (∀ p ∈ S, p.Prime) → S.Infinite → ∀ C : ℝ,
      (∀ x : ℝ, 1 ≤ x → (number (· ∈ S) x : ℝ) ≤ C * √x) →
      (∀ T : Finset ℕ, (T : Set ℕ) ⊆ S → recip T ≤ 2 * C^2) ∧
      ∃ d : ℝ, 0 < d ∧ HasShare (fun n => ∀ p ∈ S, ¬ p ∣ n) d) ∧
    (∃ d : ℝ, 0 < d ∧ HasShare (fun n => ∀ p ∈ {p : ℕ | p.Prime ∧ (p+2).Prime}, ¬ p ∣ n) d) ∧
    ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) →
      (∀ x : ℝ, 0 ≤ x → (number (fun n => ∀ p ∈ ({p | p.Prime} \ (F : Set ℕ) : Set ℕ), ¬ p ∣ n) x : ℝ)
        ≤ 2 ^ F.card * √x) ∧
      HasShare (fun n => ∀ p ∈ ({p | p.Prime} \ (F : Set ℕ) : Set ℕ), ¬ p ∣ n) 0 ∧
      ¬ BddAbove (sums ({p | p.Prime} \ (F : Set ℕ))) := by
  refine ⟨fun S hS _ C h => ⟨fun T hT => root_sums hS h hT, positive hS ⟨2 * C^2, ?_⟩⟩,
    positive (fun _ h => h.1) twin_sums, fun F _ => ⟨fun x hx => ?_, cofinite_share F,
      cofinite_sums F⟩⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact root_sums hS h hT
  · exact (congrArg (fun f => (f x : ℝ)) (number_congr fun n _ => built F n)).trans_le (few F hx)

end
end Arche.Lessons.Next.N5Primes.Thin
