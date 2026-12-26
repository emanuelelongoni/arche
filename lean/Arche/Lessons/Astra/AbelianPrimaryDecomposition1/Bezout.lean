import Mathlib

namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

noncomputable section

def q (n p : ℕ) := n / p ^ n.factorization p

theorem gcd_one (n : ℕ) (hn : 1 < n) :
    n.primeFactors.gcd (fun p => (q n p : ℤ)) = 1 := by
  let d := n.primeFactors.gcd (fun p => (q n p : ℤ))
  have hd (p : ℕ) (hp : p ∈ n.primeFactors) : d.natAbs ∣ q n p := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (show d ∣ (q n p : ℤ) from Finset.gcd_dvd hp)
  have he : d.natAbs = 1 := by
    by_contra h
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r,hr,rn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have pn := pd.trans ((hd r (Nat.mem_primeFactors.mpr ⟨hr,rn,by omega⟩)).trans
      (Nat.ordCompl_dvd n r))
    exact Nat.not_dvd_ordCompl hp (by omega : n ≠ 0)
      (pd.trans (hd p (Nat.mem_primeFactors.mpr ⟨hp,pn,by omega⟩)))
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact Int.isUnit_iff_natAbs_eq.mpr he

theorem coefficients (n : ℕ) (hn : 1 < n) :
    ∃ c : ℕ → ℤ, ∑ p ∈ n.primeFactors, c p * ((n / p ^ n.factorization p : ℕ) : ℤ) = 1 := by
  obtain ⟨c,h⟩ := Finset.gcd_eq_sum_mul n.primeFactors (fun p => (q n p : ℤ))
  exact ⟨c,by simpa only [mul_comm,q] using h.symm.trans (gcd_one n hn)⟩

open CommGroup

variable {G : Type*} [CommGroup G]

def Pieces (s : Finset ℕ) (f : ℕ → G) (a : G) : Prop :=
  (∀ p ∈ s, p.Prime ∧ f p ∈ primaryComponent G p) ∧
  (∀ p ∉ s, f p = 1) ∧ ∏ p ∈ s, f p = a

lemma power_mem {n : ℕ} (a : G) (ha : a^n = 1) (p : ℕ) :
    a ^ q n p ∈ primaryComponent G p := by
  apply mem_primaryComponent.mpr
  refine ⟨n.factorization p,?_⟩
  rw [← pow_mul,mul_comm]
  exact (congrArg (a ^ ·) (Nat.ordProj_mul_ordCompl_eq_self n p)).trans ha

def split (n : ℕ) (c : ℕ → ℤ) (a : G) (p : ℕ) : G :=
  if p ∈ n.primeFactors then a ^ (c p * (q n p : ℤ)) else 1

lemma decompose {n : ℕ} {c : ℕ → ℤ}
    (hc : ∑ p ∈ n.primeFactors, c p * (q n p : ℤ) = 1) (a : G) (ha : a^n = 1) :
    Pieces n.primeFactors (split n c a) a := by
  refine ⟨fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,?_⟩,
    fun p hp => by simp [split,hp],?_⟩
  · rw [split,if_pos hp,mul_comm,zpow_mul,zpow_natCast]
    exact (primaryComponent G p).zpow_mem (power_mem a ha p) _
  · have aux (s : Finset ℕ) : (∏ p ∈ s, a ^ (c p * (q n p : ℤ))) =
        a ^ (∑ p ∈ s, c p * (q n p : ℤ)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih => rw [Finset.prod_insert hp,Finset.sum_insert hp,ih,zpow_add]
    refine (Finset.prod_congr rfl (fun p hp => if_pos hp)).trans ?_
    rw [aux,hc,zpow_one]

lemma exists_pieces {n : ℕ} (hn : 0 < n) (a : G) (ha : a^n = 1) :
    ∃ f, Pieces n.primeFactors f a := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    simp at ha
    exact ⟨fun _ => 1,by simp [Pieces,ha]⟩
  · obtain ⟨c,hc⟩ := coefficients n hl
    exact ⟨_,decompose hc a ha⟩

lemma separate (s : Finset ℕ) (f : ℕ → G)
    (hf : ∀ p ∈ s, p.Prime ∧ f p ∈ primaryComponent G p)
    (h : ∏ p ∈ s, f p = 1) (p : ℕ) (hp : p ∈ s) : f p = 1 := by
  have ord (r : ℕ) (hr : r ∈ s) : ∃ k : ℕ, orderOf (f r) = r^k := by
    have : Fact r.Prime := ⟨(hf r hr).1⟩
    exact mem_primaryComponent_iff_orderOf.mp (hf r hr).2
  let m := ∏ r ∈ s.erase p, orderOf (f r)
  have cop : Nat.Coprime (orderOf (f p)) m := by
    obtain ⟨k,hk⟩ := ord p hp
    rw [hk]
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨ne,rs⟩ := Finset.mem_erase.mp hr
    obtain ⟨j,hj⟩ := ord r rs
    rw [hj]
    exact ((Nat.coprime_primes (hf p hp).1 (hf r rs).1).mpr ne.symm).pow_right _
  have pow : f p ^ m = 1 := by
    have eq := congrArg (· ^ m) h
    rw [← Finset.prod_pow,one_pow,Finset.prod_eq_single_of_mem p hp] at eq
    · exact eq
    · intro r hr ne
      exact pow_eq_one_of_dvd_orderOf (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne,hr⟩))
  exact orderOf_eq_one_iff.mp (by simpa [Nat.gcd_eq_left (orderOf_dvd_of_pow_eq_one pow)] using cop.gcd_eq_one)

#check pow_eq_one_of_dvd_orderOf
#check orderOf_eq_one_iff
#check Nat.gcd_eq_left
#check Finset.prod_attach
#check Finset.prod_subtype
#check IsOfFinOrder.orderOf_pos
#check Nat.Prime.factorization
#check Nat.card_pos
#check pow_card_eq_one'
end
end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout
