import Mathlib

namespace Arche.Lessons.Primes.Counting
open Finset

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

private lemma splitSquare {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n.sqrt ∧ ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ p ∣ n) ∧ n = m^2 * ∏ p ∈ s, p := by
  let D := (Ioc 0 n.sqrt).filter fun m => m^2 ∣ n
  have one : 1 ∈ D := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by decide, Nat.le_sqrt.mpr (by simpa using (show 1 ≤ n from hn))⟩, by simp⟩
  let m := D.max' ⟨1,one⟩
  obtain ⟨hm,hd⟩ := mem_filter.mp (show m ∈ D from max'_mem _ _)
  obtain ⟨pos,le⟩ := mem_Ioc.mp hm
  obtain ⟨s,hs⟩ := hd
  have sf : Squarefree s := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp d
    have big : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    have dv : (p*m)^2 ∣ n := by
      rw [hs, mul_pow, mul_comm (p^2), sq p]
      exact Nat.mul_dvd_mul_left _ d
    have mem : p*m ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨pos.trans big, Nat.le_sqrt.mpr (by simpa [sq] using Nat.le_of_dvd hn dv)⟩,dv⟩
    exact big.not_ge (le_max' _ _ mem)
  refine ⟨m,pos,le,s.primeFactors,?_,by rw [Nat.prod_primeFactors_of_squarefree sf, ← hs]⟩
  intro p h
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨pr, hs.symm ▸ dvd_mul_of_dvd_right d _⟩

private lemma countSmall (N : ℕ) (S B : Finset ℕ)
    (sub : B ⊆ Ioc 0 N)
    (small : ∀ n ∈ B, ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    B.card ≤ 2^S.card * N.sqrt := by
  let f := fun a : Finset ℕ × ℕ => a.2^2 * ∏ p ∈ a.1, p
  have cover : B ⊆ (S.powerset ×ˢ Ioc 0 N.sqrt).image f := by
    intro n hn
    obtain ⟨pos,le⟩ := mem_Ioc.mp (sub hn)
    obtain ⟨m,hm,l,s,h,e⟩ := splitSquare pos
    refine mem_image.mpr ⟨(s,m),mem_product.mpr ⟨mem_powerset.mpr ?_,
      mem_Ioc.mpr ⟨hm,l.trans (Nat.sqrt_le_sqrt le)⟩⟩,e.symm⟩
    exact fun p hp => small n hn p (h p hp).1 (h p hp).2
  simpa [card_product] using (card_le_card cover).trans card_image_le

lemma countBound (N : ℕ) (hn : 1 ≤ N) : N ≤ 4^(primes N).card := by
  have count := countSmall N (primes N) (Ioc 0 N) (Subset.refl _) (by
    intro n hn p hp d
    obtain ⟨l,r⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_of_dvd l d).trans r)),hp⟩)
  simp only [Nat.card_Ioc, Nat.sub_zero] at count
  have squared := Nat.pow_le_pow_left count 2
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul] at squared
  have ss : N.sqrt^2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  rw [sq N] at squared
  exact Nat.le_of_mul_le_mul_right (squared.trans (Nat.mul_le_mul_left _ ss)) hn

/-- nt.primes.infinite.proof-squares-times-squarefree -/
theorem infiniteSquares : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  let K := fin.toFinset.card
  let N := 4^K + 1
  have sub : primes N ⊆ fin.toFinset :=
    fun _ h => fin.mem_toFinset.mpr (mem_filter.mp h).2
  have bound : N ≤ 4^K := (countBound N (Nat.succ_pos _)).trans
    (Nat.pow_le_pow_right (by decide) (card_le_card sub))
  exact Nat.not_succ_le_self _ bound

private lemma factorialBound (n : ℕ) (_hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n.factorial + 1 := by
  have pos := Nat.factorial_pos n
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show n.factorial + 1 ≠ 1 by omega)
  refine ⟨p,hp,?_,Nat.le_of_dvd (by omega) d⟩
  by_contra! h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_factorial hp.pos h)).mpr d)

noncomputable abbrev primeAt := Nat.nth Nat.Prime

private lemma primeIndex (i : ℕ) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite (p := Nat.Prime) infiniteSquares i

private lemma doublePower (i : ℕ) : primeAt i ≤ 2^(2^i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have mono := Nat.nth_strictMono (p := Nat.Prime) infiniteSquares
    cases i with
    | zero =>
      have h := mono.monotone (Nat.zero_le (Nat.count Nat.Prime 2))
      rw [Nat.nth_count Nat.prime_two] at h
      rw [pow_zero, pow_one]
      exact h
    | succ k =>
      let M := ∏ j ∈ range (k+1), primeAt j
      have pos : 0 < M := prod_pos fun j _ => (primeIndex j).pos
      obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show M+1 ≠ 1 by omega)
      have newPrime : k+1 ≤ Nat.count Nat.Prime q := by
        by_contra! lt
        have dvd : q ∣ M := by
          have t := dvd_prod_of_mem primeAt (mem_range.mpr lt)
          simpa only [primeAt, Nat.nth_count hq] using t
        exact hq.not_dvd_one ((Nat.dvd_add_iff_right dvd).mpr d)
      have lower := mono.monotone newPrime
      rw [Nat.nth_count hq] at lower
      let E := ∑ j ∈ range (k+1), (2:ℕ)^j
      have exps : E + 1 = 2^(k+1) := by
        unfold E
        suffices ∀ r : ℕ, (∑ j ∈ range r, (2:ℕ)^j) + 1 = 2^r from this _
        intro r
        induction r with
        | zero => simp
        | succ r hr => rw [sum_range_succ, pow_succ]; omega
      calc
        primeAt (k+1) ≤ q := lower
        _ ≤ M + 1 := Nat.le_of_dvd (by omega) d
        _ ≤ (∏ j ∈ range (k+1), 2^(2^j)) + 1 := Nat.add_le_add_right
          (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j hj => ih j (mem_range.mp hj))) _
        _ = 2^E + 1 := by rw [← prod_pow_eq_pow_sum]
        _ ≤ 2^(2^(k+1)) := by
          rw [← exps, pow_succ]
          have : 0 < (2:ℕ)^E := by positivity
          omega

private lemma logBound (N : ℕ) (hn : 1 ≤ N) :
    Real.logb 2 N / 2 ≤ (primes N).card := by
  have h : (N : ℝ) ≤ ((2:ℝ)^2)^(primes N).card := by
    norm_num
    exact_mod_cast countBound N hn
  have l := Real.log_le_log (by exact_mod_cast (show 0 < N from hn) : (0:ℝ) < N) h
  rw [Real.log_pow, Real.log_pow] at l
  unfold Real.logb
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (Real.log_pos (by norm_num))]
  push_cast at l
  linarith

private lemma indexBound (k : ℕ) (hk : 1 ≤ k) : primeAt (k-1) ≤ 4^k := by
  have pr := primeIndex (k-1)
  have size : (primes (primeAt (k-1))).card = k := by
    unfold primes
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, ite_eq_left pr,
      Nat.count_nth_of_infinite (p := Nat.Prime) infiniteSquares, Nat.sub_add_cancel hk]
  simpa only [size] using countBound _ pr.pos

/-- nt.primes.bounds.proof, including the base-two logarithmic consequence. -/
theorem bounds :
    (∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n.factorial + 1) ∧
    (∀ k : ℕ, 1 ≤ k → primeAt (k-1) ≤ 2^(2^(k-1))) ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ 4^(primes N).card ∧ Real.logb 2 N / 2 ≤ (primes N).card) ∧
    (∀ k : ℕ, 1 ≤ k → primeAt (k-1) ≤ 4^k) :=
  ⟨factorialBound, fun _ _ => doublePower _, fun N h => ⟨countBound N h,logBound N h⟩, indexBound⟩

private lemma tailSmall (C : ℝ)
    (bound : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, 1 / (p:ℝ) ≤ C) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ∀ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p) → Disjoint S T → ∑ p ∈ T, 1 / (p:ℝ) < 1/2 := by
  let R : Set ℝ := {x | ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ∑ p ∈ S, 1 / (p:ℝ) = x}
  have ne : R.Nonempty := ⟨0,∅,by simp⟩
  have b : BddAbove R := by
    refine ⟨C,?_⟩
    rintro _ ⟨S,pr,rfl⟩
    exact bound S pr
  obtain ⟨_,⟨S,pr,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne
    (show sSup R - 1/2 < sSup R by linarith)
  refine ⟨S,pr,?_⟩
  intro T ht dis
  have u : ∑ p ∈ S ∪ T, 1 / (p:ℝ) ≤ sSup R := by
    refine le_csSup b ⟨S ∪ T,?_,rfl⟩
    intro p hp
    exact (mem_union.mp hp).elim (pr p) (ht p)
  rw [sum_union dis] at u
  linarith

private def multiples (N p : ℕ) := (Ioc 0 N).filter (p ∣ ·)

private lemma largeClass (N : ℕ) (hn : 0 < N) (T : Finset ℕ)
    (tail : ∑ p ∈ T, 1 / (p:ℝ) < 1/2) :
    ((T.biUnion (multiples N)).card : ℝ) < (N:ℝ)/2 := by
  have size (p : ℕ) : (multiples N p).card = N / p := by
    rw [← Nat.card_multiples']
    congr 1
    ext n
    simp [multiples, Nat.pos_iff_ne_zero]
    omega
  calc
    _ ≤ ((∑ p ∈ T, (multiples N p).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := T) (t := multiples N))
    _ ≤ ∑ p ∈ T, (N:ℝ)/p := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun p _ => by rw [size]; exact Nat.cast_div_le
    _ = N * ∑ p ∈ T, 1 / (p:ℝ) := by simp only [mul_sum, ← mul_div_assoc, mul_one]
    _ < _ := by simpa only [← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left tail
                    (show (0:ℝ) < N by exact_mod_cast hn)

/-- nt.primes.reciprocals.proof-small-prime-factors -/
theorem reciprocals (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ C < ∑ p ∈ S, 1 / (p:ℝ) := by
  by_contra! bound
  obtain ⟨S,_,tail⟩ := tailSmall C bound
  let k := S.card
  let N := 4^(k+1)
  have hn : 0 < N := by unfold N; positivity
  let T := primes N \ S
  let A := T.biUnion (multiples N)
  let B := Ioc 0 N \ A
  have smallA : (A.card : ℝ) < (N:ℝ)/2 := largeClass N hn T (tail T
    (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
    (disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h))
  have smallB : B.card ≤ 2^k * N.sqrt := by
    apply countSmall N S B sdiff_subset
    intro n h p pr d
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨pos,le⟩ := mem_Ioc.mp mem
    by_contra outside
    have pt : p ∈ T := mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_of_dvd pos d).trans le)),pr⟩,outside⟩
    exact out (mem_biUnion.mpr ⟨p,pt,mem_filter.mpr ⟨mem,d⟩⟩)
  have power : N = 2^(k+1) * 2^(k+1) := by rw [← mul_pow]; rfl
  have half : 2 * B.card ≤ N := by
    have root : N.sqrt = 2^(k+1) := by rw [power, Nat.sqrt_eq]
    rw [root] at smallB
    refine (Nat.mul_le_mul_left 2 smallB).trans_eq ?_
    rw [power,pow_succ]
    ring
  have sub : A ⊆ Ioc 0 N := by
    intro n h
    obtain ⟨_,_,m⟩ := mem_biUnion.mp h
    exact (mem_filter.mp m).1
  have total : B.card + A.card = N := by
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_sdiff_add_card_eq_card sub
  have big : N ≤ 2 * A.card := by omega
  linarith [show (N:ℝ) ≤ 2 * A.card by exact_mod_cast big]

end Arche.Lessons.Primes.Counting
