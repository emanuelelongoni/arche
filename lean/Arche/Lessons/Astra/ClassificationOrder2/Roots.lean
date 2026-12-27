import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder2.Roots

open Nat Finset

private lemma pos {m t : ℕ} (hm : 3 ≤ m) (hs : t^2 ≡ 1 [MOD m]) : 1 ≤ t := by
  by_contra! h
  have h0 : t = 0 := by omega
  simp [h0, ModEq, Nat.mod_eq_of_lt (show 1 < m by omega)] at hs

private lemma difference {t d : ℕ} (ht : 1 ≤ t) (ha : d ∣ t-1) (hb : d ∣ t+1) :
    d ∣ 2 := by
  simpa only [show t + 1 - (t - 1) = 2 by omega] using Nat.dvd_sub hb ha

theorem split {m t : ℕ} (hm : 3 ≤ m) (ho : Odd m) (_ht : t < m) (hs : t^2 ≡ 1 [MOD m]) :
    Nat.Coprime (Nat.gcd (t-1) m) (Nat.gcd (t+1) m) ∧ Nat.gcd (t-1) m * Nat.gcd (t+1) m = m := by
  have ht := pos hm hs
  have no : ∀ d, d ∣ m → d ∣ t-1 → d ∣ t+1 → d = 1 :=
    fun _ hd ha hb => eq_one_of_dvd_coprimes (coprime_two_left.mpr ho) (difference ht ha hb) hd
  have hc : Nat.Coprime (Nat.gcd (t-1) m) (Nat.gcd (t+1) m) :=
    no _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  refine ⟨hc, Nat.dvd_antisymm (hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right ..)
    (Nat.gcd_dvd_right ..)) ?_⟩
  have hmul : m ∣ (t-1)*(t+1) := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, ← sq, add_comm t 1, Nat.add_sub_add_right]
    exact (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ t^2)).mp hs.symm
  rw [dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h : p ∣ t-1
  · by_cases hz : k = 0
    · simp [hz]
    have h' : ¬ p ∣ t+1 := fun hh => hp.ne_one (no p ((dvd_pow_self p hz).trans hk) h hh)
    exact dvd_mul_of_dvd_left (Nat.dvd_gcd (((hp.coprime_iff_not_dvd.mpr h').pow_left k
      ).dvd_of_dvd_mul_right (hk.trans hmul)) hk) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_gcd (((hp.coprime_iff_not_dvd.mpr h).pow_left k
      ).dvd_of_dvd_mul_left (hk.trans hmul)) hk) _

private lemma bij {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) :
    Set.BijOn (fun t : ℕ => (Nat.gcd (t-1) m, Nat.gcd (t+1) m))
      {t | t < m ∧ t^2 ≡ 1 [MOD m]} {p : ℕ × ℕ | p.1.Coprime p.2 ∧ p.1 * p.2 = m} := by
  refine ⟨fun _ ht => split hm ho ht.1 ht.2, ?_, ?_⟩
  · intro t ht u hu he
    obtain ⟨hc, hprod⟩ := split hm ho ht.1 ht.2
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    apply Nat.ModEq.eq_of_lt_of_lt _ ht.1 hu.1
    rw [← hprod, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    constructor
    · apply Nat.ModEq.trans (b := 1)
      · exact ((Nat.modEq_iff_dvd' (pos hm ht.2)).mpr (Nat.gcd_dvd_left ..)).symm
      · rw [ha]
        exact (Nat.modEq_iff_dvd' (pos hm hu.2)).mpr (Nat.gcd_dvd_left ..)
    · apply Nat.ModEq.add_right_cancel' 1
      apply Nat.ModEq.trans (b := 0) (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left ..))
      rw [hb]
      exact (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left ..)).symm
  · rintro ⟨a,b⟩ ⟨(hc : a.Coprime b), (hp : a*b = m)⟩
    have ha : a ≠ 0 := left_ne_zero_of_mul (hp ▸ (by omega : m ≠ 0))
    have hb : b ≠ 0 := right_ne_zero_of_mul (hp ▸ (by omega : m ≠ 0))
    let t := (Nat.chineseRemainder hc 1 (b-1)).val
    have ht : t < m := hp ▸ Nat.chineseRemainder_lt_mul hc 1 (b-1) ha hb
    have h1 : t ≡ 1 [MOD a] := (Nat.chineseRemainder hc 1 (b-1)).property.1
    have h2 : t + 1 ≡ 0 [MOD b] := by
      have h := (Nat.chineseRemainder hc 1 (b-1)).property.2.add_right 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
      exact h.trans Nat.modulus_modEq_zero
    have hs : t^2 ≡ 1 [MOD m] := by
      rw [← hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
      refine ⟨by simpa using h1.pow 2, ?_⟩
      apply Nat.ModEq.add_right_cancel' t
      rw [show t^2 + t = (t+1)*t by ring, add_comm 1 t]
      exact (h2.mul_right t).trans (by simpa only [zero_mul] using h2.symm)
    refine ⟨t, ⟨ht, hs⟩, ?_⟩
    have hprod := (split hm ho ht hs).2
    have hA := le_of_dvd (show 0 < Nat.gcd (t-1) m from Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd ((Nat.modEq_iff_dvd' (pos hm hs)).mp h1.symm) (hp ▸ dvd_mul_right a b))
    have hB := le_of_dvd (show 0 < Nat.gcd (t+1) m from Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp h2) (hp ▸ dvd_mul_left b a))
    have ha0 := Nat.pos_of_ne_zero ha
    have hb0 := Nat.pos_of_ne_zero hb
    exact Prod.ext (by dsimp; nlinarith) (by dsimp; nlinarith)

private def pack (m : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p ^ m.factorization p

private lemma primes {m : ℕ} {s : Finset ℕ} (hs : s ⊆ m.primeFactors) :
    (pack m s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [pack]
  | @insert p s hn ih =>
    have h := hs (mem_insert_self p s)
    have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
    have hp := prime_of_mem_primeFactors h
    have hpos : pack m s ≠ 0 := by
      apply ne_of_gt
      exact Finset.prod_pos fun q hq => pow_pos
        (Nat.pos_of_mem_primeFactors (hs (mem_insert_of_mem hq))) _
    rw [show pack m (insert p s) = p ^ m.factorization p * pack m s from prod_insert hn,
      primeFactors_mul (pow_ne_zero _ hp.ne_zero) hpos, primeFactors_prime_pow he hp,
      ih (fun _ hq => hs (mem_insert_of_mem hq)), singleton_union]

private lemma recover {m a b : ℕ} (hm : m ≠ 0) (hc : a.Coprime b) (hp : a*b = m) :
    pack m a.primeFactors = a := by
  subst m
  unfold pack
  refine Eq.trans (Finset.prod_congr rfl ?_) (Nat.prod_primeFactors_pow_factorization
    (left_ne_zero_of_mul hm)).symm
  intro p h
  rw [Nat.factorization_eq_of_coprime_left hc (mem_primeFactors_iff_mem_primeFactorsList.mp h)]

private lemma count {m : ℕ} (hm : m ≠ 0) :
    Nat.card {p : ℕ × ℕ // p.1.Coprime p.2 ∧ p.1 * p.2 = m} = 2 ^ m.primeFactors.card := by
  have h : Set.BijOn (fun p : ℕ × ℕ => p.1.primeFactors)
      {p : ℕ × ℕ | p.1.Coprime p.2 ∧ p.1 * p.2 = m}
      (↑m.primeFactors.powerset : Set (Finset ℕ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨_, (hp : a*b = m)⟩
      exact mem_powerset.mpr (primeFactors_mono (hp ▸ dvd_mul_right a b) hm)
    · rintro ⟨a,b⟩ ⟨(hc : a.Coprime b), (hp : a*b = m)⟩
        ⟨x,y⟩ ⟨(hd : x.Coprime y), (hq : x*y = m)⟩ (he : a.primeFactors = x.primeFactors)
      have ha : a = x := (recover hm hc hp).symm.trans ((congrArg (pack m) he).trans
        (recover hm hd hq))
      subst x
      have hab : a*b ≠ 0 := hp ▸ hm
      exact Prod.ext rfl (mul_left_cancel₀ (left_ne_zero_of_mul hab) (hp.trans hq.symm))
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hp : pack m s * pack m (m.primeFactors \ s) = m := by
        unfold pack
        rw [mul_comm, prod_sdiff hsub, ← Nat.prod_primeFactors_pow_factorization hm]
      have hn : pack m s * pack m (m.primeFactors \ s) ≠ 0 := by rw [hp]; exact hm
      refine ⟨(pack m s, pack m (m.primeFactors \ s)), ⟨?_, hp⟩, primes hsub⟩
      apply (Nat.disjoint_primeFactors (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)).mp
      rw [primes hsub, primes (Finset.sdiff_subset : m.primeFactors \ s ⊆ m.primeFactors)]
      exact disjoint_sdiff_self_right
  exact (Nat.card_congr (h.equiv _)).trans (by
    change Nat.card ↥m.primeFactors.powerset = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset])

theorem solutions {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) :
    Set.BijOn (fun t : ℕ => (Nat.gcd (t-1) m, Nat.gcd (t+1) m))
      {t | t < m ∧ t^2 ≡ 1 [MOD m]} {p : ℕ × ℕ | p.1.Coprime p.2 ∧ p.1 * p.2 = m} ∧
    Nat.card {t : ℕ // t < m ∧ t^2 ≡ 1 [MOD m]} = 2 ^ m.primeFactors.card :=
  ⟨bij hm ho, (Nat.card_congr ((bij hm ho).equiv _)).trans (count (by omega : m ≠ 0))⟩

end Arche.Lessons.Astra.ClassificationOrder2.Roots
