import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresDistributiveEightCases1.Windows
abbrev Pair := Σ _ : ℕ, ℕ

def windows (n : ℕ) : Finset Pair :=
  n.primeFactors.sigma fun p => Finset.Icc 1 (n.factorization p)

lemma reconstruction {n : ℕ} (hn : 0 < n) :
    (∏ w ∈ windows n, w.1) = n := by
  unfold windows
  rw [Finset.prod_sigma]
  simpa [Finset.prod_const, Nat.card_Icc] using
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm

lemma membership {n p k : ℕ} (hn : 0 < n) :
    (⟨p,k⟩ : Pair) ∈ windows n ↔ p.Prime ∧ 1 ≤ k ∧ p^k ∣ n := by
  rw [windows, Finset.mem_sigma, Finset.mem_Icc]
  constructor
  · rintro ⟨h,hk,hd⟩
    have hp := Nat.prime_of_mem_primeFactors h
    exact ⟨hp,hk,(hp.pow_dvd_iff_le_factorization hn.ne').mpr hd⟩
  · rintro ⟨hp,hk,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_pow_self p (by omega : k ≠ 0)) hd,hn.ne'⟩,
      hk,(hp.pow_dvd_iff_le_factorization hn.ne').mp hd⟩

lemma either {p k a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    p^k ∣ Nat.lcm a b ↔ p^k ∣ a ∨ p^k ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos ha hb).ne',
    hp.pow_dvd_iff_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hb.ne',
    Nat.factorization_lcm ha.ne' hb.ne']
  exact le_sup_iff

theorem certificate (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ S : Finset Pair, (∀ p k : ℕ, (⟨p,k⟩ : Pair) ∈ S ↔ p.Prime ∧ 1 ≤ k ∧
      ((p^k ∣ a ∧ p^k ∣ b) ∨ (p^k ∣ b ∧ p^k ∣ c) ∨ (p^k ∣ c ∧ p^k ∣ a))) ∧
    (∏ w ∈ S, w.1) = Nat.lcm (Nat.lcm (Nat.gcd a b) (Nat.gcd b c)) (Nat.gcd c a) ∧
    (∏ w ∈ S, w.1) = Nat.gcd (Nat.gcd (Nat.lcm a b) (Nat.lcm b c)) (Nat.lcm c a) := by
  have ab := Nat.gcd_pos_of_pos_left b ha
  have bc := Nat.gcd_pos_of_pos_left c hb
  have ca := Nat.gcd_pos_of_pos_left a hc
  have hl := Nat.lcm_pos (Nat.lcm_pos ab bc) ca
  have hr := Nat.gcd_pos_of_pos_left (Nat.lcm c a)
    (Nat.gcd_pos_of_pos_left (Nat.lcm b c) (Nat.lcm_pos ha hb))
  refine ⟨_, ?_, reconstruction hl, ?_⟩
  · intro p k
    rw [membership hl]
    refine and_congr_right fun hp => ?_
    rw [either hp (Nat.lcm_pos ab bc) ca, either hp ab bc,
      Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, or_assoc]
  · suffices h : windows (Nat.lcm (Nat.lcm (Nat.gcd a b) (Nat.gcd b c)) (Nat.gcd c a)) =
        windows (Nat.gcd (Nat.gcd (Nat.lcm a b) (Nat.lcm b c)) (Nat.lcm c a)) by
      rw [h, reconstruction hr]
    ext ⟨p,k⟩
    rw [membership hl, membership hr]
    refine and_congr_right fun hp => ?_
    simp only [either hp (Nat.lcm_pos ab bc) ca, either hp ab bc, Nat.dvd_gcd_iff,
      either hp ha hb, either hp hb hc, either hp hc ha]
    tauto
end Arche.Lessons.Astra.ClaimsDevAlgStructuresDistributiveEightCases1.Windows
