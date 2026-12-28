import Mathlib

namespace Arche.Lessons.Astra.ClaimsDiophantine1.Harmony

def Smooth (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p = 2 ∨ p = 3

private lemma prime_power {n p q : ℕ} (hn : 0 < n)
    (hd : ∀ d : ℕ, d.Prime → d ∣ n → d = p ∨ d = q) (h : ¬q ∣ n) :
    ∃ a : ℕ, n = p^a :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' fun {d} hp hm =>
    (hd d hp hm).resolve_right fun e => h (e ▸ hm)⟩

private lemma three_mod (a : ℕ) :
    3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with e|e <;> rw [e] <;> decide

private lemma down (a b : ℕ) (h : 2^b = 3^a + 1) : 3^a = 1 ∨ 3^a = 3 := by
  have hb : b < 3 := by
    by_contra! he
    have hd : 8 ∣ 2^b := pow_dvd_pow 2 he
    have := three_mod a
    omega
  have : 0 < 3^a := by positivity
  have : 2^b = 1 ∨ 2^b = 2 ∨ 2^b = 4 := by interval_cases b <;> decide
  omega

private lemma up (a b : ℕ) (h : 3^a = 2^b + 1) : 2^b = 2 ∨ 2^b = 8 := by
  by_cases hb : b < 2
  · have := three_mod a
    interval_cases b <;> norm_num at h ⊢; omega
  have hd : 4 ∣ 2^b := pow_dvd_pow 2 (by omega : 2 ≤ b)
  obtain ⟨c,hc⟩ : Even a := by
    by_contra ne
    obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp ne
    rw [pow_succ, mul_comm 2 k, pow_mul] at h
    have := three_mod k
    rw [pow_two] at h
    have eq : 3^k * 3^k % 8 = 1 := by
      rw [Nat.mul_mod]
      rcases this with e|e <;> rw [e]
    omega
  rw [hc, pow_add] at h
  have hp : 0 < 3^c := by positivity
  have he : (3^c - 1)*(3^c + 1) = 2^b := by
    rw [Nat.sub_mul, one_mul, Nat.sub_eq_iff_eq_add (by nlinarith)]
    nlinarith
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^c - 1 ∣ 2^b from ⟨_, he.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show 3^c + 1 ∣ 2^b from ⟨_, by rw [← he, mul_comm]⟩)
  have hij : i < j := by
    by_contra! le
    have : 2^j ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) le
    omega
  have ii : i < 2 := by
    by_contra! hge
    have : 4 ∣ 2^i := pow_dvd_pow 2 hge
    have : 4 ∣ 2^j := pow_dvd_pow 2 (hge.trans hij.le)
    omega
  interval_cases i <;> norm_num at hi
  · have h3 : 3^c = 2 := by omega
    rw [h3] at h
    omega
  · have h3 : 3^c = 3 := by omega
    rw [h3] at h
    omega

private lemma only_one {n : ℕ} (hn : 0 < n) (hs : Smooth n) (h₂ : ¬2 ∣ n)
    (h₃ : ¬3 ∣ n) : n = 1 := by
  obtain ⟨a,rfl⟩ := prime_power hn hs h₃
  cases a with
  | zero => rfl
  | succ a => exact (h₂ (dvd_pow_self _ (Nat.succ_ne_zero _))).elim

private lemma examples {x : ℕ} (h : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 8 ∨ x = 9) :
    Smooth x := by
  intro p hp hd
  have h' := hp.two_le
  have hu : p ≤ 9 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  interval_cases p <;> norm_num at hp <;> omega

theorem certificate (x y : ℕ) :
    (0 < x ∧ y = x+1 ∧ Smooth x ∧ Smooth y) ↔
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 4) ∨ (x = 8 ∧ y = 9) := by
  constructor
  swap
  · intro h
    exact ⟨by omega, by omega, examples (by omega), examples (by omega)⟩
  rintro ⟨hx, rfl, sx, sy⟩
  have hy : 0 < x+1 := by omega
  by_cases he : 2 ∣ x
  · have hn : ¬2 ∣ x+1 := by omega
    by_cases h : 3 ∣ x+1
    · obtain ⟨b,hb⟩ := prime_power hx sx (by omega)
      obtain ⟨a,ha⟩ := prime_power hy (fun p hp hd => (sy p hp hd).symm) hn
      have := up a b (by omega)
      omega
    · have := only_one hy sy hn h
      omega
  · by_cases h : 3 ∣ x
    · obtain ⟨a,ha⟩ := prime_power hx (fun p hp hd => (sx p hp hd).symm) he
      obtain ⟨b,hb⟩ := prime_power hy sy (by omega)
      have := down a b (by omega)
      omega
    · have := only_one hx sx he h
      omega

end Arche.Lessons.Astra.ClaimsDiophantine1.Harmony
