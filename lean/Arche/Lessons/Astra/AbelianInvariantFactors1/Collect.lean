import Arche.Lessons.CertFour.AbFinite.InvariantFactors

set_option autoImplicit false

namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Collect

open Arche.Lessons.CertFour.AbFinite InvariantFactors Shared Finset

variable {r s : ℕ}

/-- The number of p-parts whose exponents reach layer k + 1. -/
def layers (d : Fin r → ℕ) (p k : ℕ) : ℕ :=
  #{i | k < (d i).factorization p}

private theorem nz {d : Fin r → ℕ} (hd : ∀ i, 1 < d i) (i : Fin r) : d i ≠ 0 :=
  (lt_trans Nat.zero_lt_one (hd i)).ne'

/-- The p-valuation of the order of the subgroup killed by p^k. -/
theorem truncated (d : Fin r → ℕ) (hd : ∀ i, 1 < d i) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Nat.card (killed (∀ i, C (d i)) (p ^ k))).factorization p =
      ∑ i, min ((d i).factorization p) k := by
  rw [card_killed_pi d (nz hd), Nat.factorization_prod_apply]
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.factorization_gcd (nz hd i) (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
      Finsupp.inf_apply, Finsupp.single_eq_same]
  · exact fun i _ => (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (nz hd i))).ne'

private theorem diff (d : Fin r → ℕ) (p k : ℕ) :
    (∑ i, min ((d i).factorization p) (k+1)) =
      (∑ i, min ((d i).factorization p) k) + layers d p k := by
  have t : layers d p k = ∑ i, if k < (d i).factorization p then 1 else 0 := by
    simp [layers, sum_boole]
  rw [t, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

/-- Layer sizes depend only on the group, even for unordered cyclic decompositions. -/
theorem layers_eq (d : Fin r → ℕ) (e : Fin s → ℕ)
    (hd : ∀ i, 1 < d i) (he : ∀ i, 1 < e i)
    (iso : (∀ i, C (d i)) ≃* ∀ j, C (e j)) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    layers d p k = layers e p k := by
  have eq (l : ℕ) : (∑ i, min ((d i).factorization p) l) =
      ∑ i, min ((e i).factorization p) l := by
    rw [← truncated d hd hp, ← truncated e he hp]
    have h : Nat.card (killed (∀ i, C (d i)) (p^l)) =
        Nat.card (killed (∀ j, C (e j)) (p^l)) := by
      refine Nat.card_congr (iso.toEquiv.subtypeEquiv fun x => ?_)
      change x ∈ killed _ (p^l) ↔ iso x ∈ killed _ (p^l)
      rw [mem_killed, mem_killed, ← map_pow, ← iso.injective.eq_iff (a := x ^ (p^l)), map_one]
    rw [h]
  have h := eq (k+1)
  rw [diff, diff, eq k] at h
  exact Nat.add_left_cancel h

theorem maxLength (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) :
    (∀ p, layers d p 0 ≤ r) ∧ ∃ p : ℕ, p.Prime ∧ layers d p 0 = r := by
  constructor
  · intro p
    simpa [layers] using card_filter_le (univ : Finset (Fin r))
      (fun i => 0 < (d i).factorization p)
  cases r with
  | zero => exact ⟨2, Nat.prime_two, by simp [layers]⟩
  | succ r =>
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (hd 0).ne'
    refine ⟨p,hp,?_⟩
    have hall (i : Fin (r+1)) : 0 < (d i).factorization p :=
      hp.factorization_pos_of_dvd (nz hd i) (dvd_trans h (dd 0 i (Fin.zero_le i)))
    simp [layers, hall]

private theorem sorted (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) (p : ℕ) :
    Monotone fun i => (d i).factorization p :=
  fun i j h => (Nat.factorization_le_iff_dvd (nz hd i) (nz hd j)).mpr (dd i j h) p

/-- Read the j-th largest exponent off the layer sizes, including zero padding. -/
theorem rank (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) (p k : ℕ) (j : Fin r) :
    k < (d j.rev).factorization p ↔ j.val < layers d p k := by
  have mono := sorted d hd dd p
  unfold layers
  constructor
  · intro h
    have sub : Ici j.rev ⊆ (univ.filter fun i => k < (d i).factorization p) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, h.trans_le (mono (mem_Ici.mp hi))⟩
    have hc := card_le_card sub
    rw [Fin.card_Ici, Fin.val_rev] at hc
    omega
  · contrapose!
    intro h
    have sub : (univ.filter fun i => k < (d i).factorization p) ⊆ Ioi j.rev := by
      intro i hi
      apply mem_Ioi.mpr
      exact lt_of_not_ge fun h' => (mem_filter.mp hi).2.not_ge ((mono h').trans h)
    have hc := card_le_card sub
    rw [Fin.card_Ioi, Fin.val_rev] at hc
    omega

theorem unique (d : Fin r → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) (he : ∀ i, 1 < e i)
    (de : ∀ i j, i ≤ j → e i ∣ e j)
    (iso : (∀ i, C (d i)) ≃* ∀ j, C (e j)) :
    (⟨r,d⟩ : Σ r, Fin r → ℕ) = ⟨s,e⟩ := by
  obtain ⟨bd,p,hp,hpr⟩ := maxLength d hd dd
  obtain ⟨be,q,hq,hqs⟩ := maxLength e he de
  have hrs : r = s := by
    rw [layers_eq d e hd he iso hp] at hpr
    rw [← layers_eq d e hd he iso hq] at hqs
    exact le_antisymm (hpr.ge.trans (be p)) (hqs.ge.trans (bd q))
  subst s
  suffices d = e by rw [this]
  funext i
  apply Nat.eq_of_factorization_eq' (nz hd i) (nz he i)
  ext a
  by_cases ha : a.Prime
  · have h (k : ℕ) : k < (d i).factorization a ↔ k < (e i).factorization a := by
      have h := rank d hd dd a k i.rev
      rw [layers_eq d e hd he iso ha, ← rank e he de, Fin.rev_rev] at h
      exact h
    exact le_antisymm (le_of_not_gt fun h' => (lt_irrefl _ ((h _).mp h')))
      (le_of_not_gt fun h' => (lt_irrefl _ ((h _).mpr h')))
  · rw [Nat.factorization_eq_zero_of_not_prime _ ha, Nat.factorization_eq_zero_of_not_prime _ ha]

/-- The nonzero prime powers in the columns really give an elementary decomposition. -/
theorem elementary (d : Fin r → ℕ) (hd : ∀ i, 1 < d i) :
    Nonempty ((∀ i, C (d i)) ≃*
      ∀ i, ∀ p : (d i).primeFactors, C (p.val ^ (d i).factorization p.val)) := by
  classical
  have one (i : Fin r) : Nonempty (C (d i) ≃*
      ∀ p : (d i).primeFactors, C (p.val ^ (d i).factorization p.val)) := by
    obtain ⟨eqv⟩ := crt (fun p : (d i).primeFactors => p.val ^ (d i).factorization p.val)
      (fun p q h => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property) (fun h' => h (Subtype.ext h')))
    rw [← Nat.prod_primeFactors_coe_pow_factorization (nz hd i)] at eqv
    exact ⟨eqv.symm⟩
  exact ⟨MulEquiv.piCongrRight fun i => (one i).some⟩

/-- Decreasing rows indexed from zero. The first layer counts each row's
positive entries, and all later entries are zero. The product at each column
is over its support, omitting only factors equal to one. -/
theorem formulas (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) :
    (∀ p, layers d p 0 ≤ r) ∧ (∃ p : ℕ, p.Prime ∧ layers d p 0 = r) ∧
    (∀ p : ℕ, Antitone fun j : Fin r => (d j.rev).factorization p) ∧
    (∀ (p : ℕ) (j : Fin r), 0 < (d j.rev).factorization p ↔ j.val < layers d p 0) ∧
    (∀ j : Fin r, d j.rev = ∏ p : (d j.rev).primeFactors, p.val ^ (d j.rev).factorization p.val) ∧
    Nonempty ((∀ i, C (d i)) ≃*
      ∀ i, ∀ p : (d i).primeFactors, C (p.val ^ (d i).factorization p.val)) :=
  ⟨(maxLength d hd dd).1, (maxLength d hd dd).2,
    fun p _ _ h => sorted d hd dd p (Fin.rev_le_rev.mpr h),
    fun p => rank d hd dd p 0,
    fun j => Nat.prod_primeFactors_coe_pow_factorization (nz hd j.rev),
    elementary d hd⟩

/-- For *any* elementary list q_i^a_i of the same group, counting entries
with base p and exponent above k gives exactly the layer sizes used above. -/
theorem fromElementary (d : Fin r → ℕ) (hd : ∀ i, 1 < d i)
    (dd : ∀ i j, i ≤ j → d i ∣ d j) (q a : Fin s → ℕ)
    (hq : ∀ i, (q i).Prime) (ha : ∀ i, 0 < a i)
    (iso : (∀ i, C (d i)) ≃* ∀ i, C (q i ^ a i)) :
    let sizes := fun (p k : ℕ) => #{i | q i = p ∧ k < a i}
    (∀ p, sizes p 0 ≤ r) ∧ (∃ p : ℕ, p.Prime ∧ sizes p 0 = r) ∧
    ∀ p k (j : Fin r), k < (d j.rev).factorization p ↔ j.val < sizes p k := by
  intro sizes
  have he (i : Fin s) : 1 < q i ^ a i := one_lt_pow₀ (hq i).one_lt (ha i).ne'
  have eq (p k : ℕ) : layers d p k = sizes p k := by
    by_cases hp : p.Prime
    · rw [layers_eq d (fun i => q i ^ a i) hd he iso hp]
      unfold layers sizes
      congr 1
      ext i
      simp only [mem_filter, (hq i).factorization_pow]
      by_cases h : q i = p
      · simp [h]
      · simp [h]
    · have h (i : Fin s) : q i ≠ p := fun e => hp (e ▸ hq i)
      simp [layers, sizes, h, Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨le,p,hp,hpr⟩ := maxLength d hd dd
  exact ⟨fun p => (eq p 0).ge.trans (le p), ⟨p,hp,(eq p 0).symm.trans hpr⟩,
    fun p k j => by rw [← eq, rank d hd dd]⟩

end Arche.Lessons.Astra.AbelianInvariantFactors1.Collect
